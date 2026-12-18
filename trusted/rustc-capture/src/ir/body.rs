// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use serde::Serialize;

use super::{
    rvalues::{
        AliasingMode, BinOp, CastKind, Operand, Place, PlaceElem, Rvalue, Statement, UnOp,
        check_binary_types, check_cast_types_for_mode, check_unary_types,
        refuse_overflow_pair_pointee,
    },
    terminators::{
        AbiKind, AssertKind, CallVia, CoreCallOp, Terminator, UnwindAction, VTableDesc,
        check_move_definitely_disjoint, check_move_disjoint, check_switch_targets,
    },
    types::{
        AdtTagEncoding, IntTy, IntWidth, KeyedEnum, Mutability, StructTy, TbLocalFacts, Ty,
        check_place_mention, check_use_retag, niche_field_untagged, validate_constant,
    },
};

fn is_transparent_1_wrapper(wrapper: &Ty, inner: &Ty) -> bool {
    let Ty::Struct(sty) = wrapper else {
        return false;
    };
    let Some((inner_sz, inner_align)) = inner.v2_layout() else {
        return false;
    };
    sty.fields().len() == 1
        && sty.fields()[0] == *inner
        && sty.layout().field_offsets == [0]
        && sty.layout().size == inner_sz
        && sty.layout().align_log2 == inner_align
}

fn is_transparent_2_wrapper(wrapper: &Ty, inner: &Ty) -> bool {
    let Ty::Struct(sty) = wrapper else {
        return false;
    };
    let Some((inner_sz, inner_align)) = inner.v2_layout() else {
        return false;
    };
    sty.fields().len() == 1
        && is_transparent_1_wrapper(&sty.fields()[0], inner)
        && sty.layout().field_offsets == [0]
        && sty.layout().size == inner_sz
        && sty.layout().align_log2 == inner_align
}

fn is_false(value: &bool) -> bool {
    !*value
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Block {
    pub statements: Vec<Statement>,
    pub terminator: Terminator,
    #[serde(default, skip_serializing_if = "is_false")]
    pub cleanup: bool,
}

impl Block {
    pub(super) fn ast_nodes(&self) -> usize {
        1 + self.statements.iter().map(Statement::ast_nodes).sum::<usize>()
            + self.terminator.ast_nodes()
    }
}

pub(super) fn place_mentions_local_v2(place: &Place, lid: u32) -> bool {
    place.local == lid
        || place.projection.iter().any(|elem| match elem {
            PlaceElem::Index { local } => *local == lid,
            PlaceElem::Deref
            | PlaceElem::Field { .. }
            | PlaceElem::ConstantIndex { .. }
            | PlaceElem::Subslice { .. }
            | PlaceElem::Downcast { .. } => false,
        })
}

pub(super) fn operand_mentions_local_v2(op: &Operand, lid: u32) -> bool {
    match op {
        Operand::Copy { local } | Operand::Move { local } => *local == lid,
        Operand::CopyPlace { place } | Operand::MovePlace { place } => {
            place_mentions_local_v2(place, lid)
        }
        Operand::Constant { .. } => false,
    }
}

pub(super) fn rvalue_mentions_local_v2(rv: &Rvalue, lid: u32) -> bool {
    match rv {
        Rvalue::Use { operand, .. }
        | Rvalue::UseRetag { operand }
        | Rvalue::Unary { operand, .. }
        | Rvalue::Cast { operand, .. }
        | Rvalue::Repeat { operand, .. }
        | Rvalue::AggregateRangeTo { end: operand, .. }
        | Rvalue::AggregateRangeFrom { start: operand, .. } => {
            operand_mentions_local_v2(operand, lid)
        }
        Rvalue::Binary { left, right, .. }
        | Rvalue::AggregateRange { start: left, end: right, .. } => {
            operand_mentions_local_v2(left, lid) || operand_mentions_local_v2(right, lid)
        }
        Rvalue::AggregateOption { payload, .. } => {
            payload.as_deref().is_some_and(|op| operand_mentions_local_v2(op, lid))
        }
        Rvalue::AggregateOrdering { .. } => false,
        Rvalue::Discriminant { place }
        | Rvalue::Ref { place, .. }
        | Rvalue::AddressOf { place, .. }
        | Rvalue::FakeAddressOf { place } => place_mentions_local_v2(place, lid),
        Rvalue::AggregateTuple { fields: ops }
        | Rvalue::AggregateArray { elems: ops, .. }
        | Rvalue::AggregateStruct { fields: ops, .. }
        | Rvalue::AggregateAdtEnum { fields: ops, .. } => {
            ops.iter().any(|op| operand_mentions_local_v2(op, lid))
        }
        Rvalue::AggregateUnion { val, .. } => operand_mentions_local_v2(val, lid),
        Rvalue::AggregateRawPtr { data_ptr, meta, .. } => {
            operand_mentions_local_v2(data_ptr, lid) || operand_mentions_local_v2(meta, lid)
        }
        Rvalue::ReifyFnPtr { operand, .. } => operand_mentions_local_v2(operand, lid),
    }
}

pub(super) fn terminator_mentions_local_v2(term: &Terminator, lid: u32) -> bool {
    match term {
        Terminator::Goto { .. }
        | Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Unsupported => false,
        Terminator::SwitchInt { operand, .. } => operand_mentions_local_v2(operand, lid),
        Terminator::Assert { cond, .. } => operand_mentions_local_v2(cond, lid),
        Terminator::CoreCall { args, dst, .. } | Terminator::OsSync { args, dst, .. } => {
            args.iter().any(|op| operand_mentions_local_v2(op, lid))
                || place_mentions_local_v2(dst, lid)
        }
        Terminator::Call { args, dst, .. }
        | Terminator::SysrootCall { args, dst, .. }
        | Terminator::CallNe { args, dst, .. }
        | Terminator::CallVia { args, dst, .. }
        | Terminator::VtableCall { args, dst, .. } => {
            args.iter().any(|op| operand_mentions_local_v2(op, lid)) || *dst == lid
        }
        Terminator::CallIndirect { func, args, dst, .. } => {
            operand_mentions_local_v2(func, lid)
                || args.iter().any(|op| operand_mentions_local_v2(op, lid))
                || *dst == lid
        }
        Terminator::Drop { place, .. } => place_mentions_local_v2(place, lid),
    }
}

pub(super) fn fake_address_of_types_match_v2(local_tys: &[Ty], dst_id: u32, src: &Place) -> bool {
    if src.local == dst_id || src.projection.as_slice() != [PlaceElem::Deref] {
        return false;
    }
    let (Some(base_ty), Some(dst_ty)) =
        (local_tys.get(src.local as usize), local_tys.get(dst_id as usize))
    else {
        return false;
    };
    let (Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. }) = base_ty else {
        return false;
    };
    !pointee.has_overflow_pair_v2()
        && *dst_ty == Ty::RawPtr { mutability: Mutability::Shared, pointee: pointee.clone() }
}

/// Mirror `Trusted.MirSemantics.isFakePtrMetadataLocalV2`: `lid > arg_count`,
/// `local_tys[lid]` is a top-level `*const` raw pointer, at least one
/// unprojected `FakeAddressOf` writes to `lid`, and every statement/terminator
/// in `blocks` uses `lid` strictly as an unprojected `FakeAddressOf (*base)`
/// destination (`base != lid`) or an unprojected `UnOp::PtrMetadata` operand.
pub(super) fn is_fake_ptr_metadata_local_v2(
    arg_count: usize,
    local_tys: &[Ty],
    blocks: &[Block],
    lid: usize,
) -> bool {
    if lid <= arg_count {
        return false;
    }
    let Ok(lid_u32) = u32::try_from(lid) else {
        return false;
    };
    if !matches!(local_tys.get(lid), Some(Ty::RawPtr { mutability: Mutability::Shared, .. })) {
        return false;
    }
    let mut saw_fake_assign = false;
    for bb in blocks {
        for stmt in &bb.statements {
            match stmt {
                Statement::Assign { local, value } => {
                    if *local == lid_u32 {
                        let Rvalue::FakeAddressOf { place } = value else {
                            return false;
                        };
                        if !fake_address_of_types_match_v2(local_tys, lid_u32, place) {
                            return false;
                        }
                        saw_fake_assign = true;
                    } else if rvalue_mentions_local_v2(value, lid_u32) {
                        let ok = match value {
                            Rvalue::Unary { op: UnOp::PtrMetadata, operand } => match operand {
                                Operand::Copy { local } | Operand::Move { local } => {
                                    *local == lid_u32
                                }
                                Operand::CopyPlace { place } | Operand::MovePlace { place } => {
                                    place.local == lid_u32 && place.projection.is_empty()
                                }
                                Operand::Constant { .. } => false,
                            },
                            _ => false,
                        };
                        if !ok {
                            return false;
                        }
                    }
                }
                Statement::AssignPlace { place, value } => {
                    if place_mentions_local_v2(place, lid_u32) {
                        return false;
                    }
                    if rvalue_mentions_local_v2(value, lid_u32) {
                        let ok = match value {
                            Rvalue::Unary { op: UnOp::PtrMetadata, operand } => match operand {
                                Operand::Copy { local } | Operand::Move { local } => {
                                    *local == lid_u32
                                }
                                Operand::CopyPlace { place } | Operand::MovePlace { place } => {
                                    place.local == lid_u32 && place.projection.is_empty()
                                }
                                Operand::Constant { .. } => false,
                            },
                            _ => false,
                        };
                        if !ok {
                            return false;
                        }
                    }
                }
                Statement::StorageLive { .. } | Statement::StorageDead { .. } | Statement::Nop => {}
                // Intentionally stricter (fail-closed) than Lean/eval, which
                // lower `PlaceMention` to `.nop` (`lean.rs`): rustc does not
                // emit `PlaceMention` on synthetic `FakeForPtrMetadata` temps.
                Statement::PlaceMention { local } => {
                    if *local == lid_u32 {
                        return false;
                    }
                }
                // A projected `PlaceMention` evaluates its place, as in Lean's
                // `stmtRespectsFakePtrMetadataLocalV2`.
                Statement::PlaceMentionPlace { place } => {
                    if place_mentions_local_v2(place, lid_u32) {
                        return false;
                    }
                }
                Statement::IntrinsicAssume { cond } => {
                    if operand_mentions_local_v2(cond, lid_u32) {
                        return false;
                    }
                }
                Statement::IntrinsicCopyNonoverlapping {
                    src, dst, count, ..
                } => {
                    if operand_mentions_local_v2(src, lid_u32)
                        || operand_mentions_local_v2(dst, lid_u32)
                        || operand_mentions_local_v2(count, lid_u32)
                    {
                        return false;
                    }
                }
                Statement::SetDiscriminant { place, .. } => {
                    if place_mentions_local_v2(place, lid_u32) {
                        return false;
                    }
                }
            }
        }
        if terminator_mentions_local_v2(&bb.terminator, lid_u32) {
            return false;
        }
    }
    saw_fake_assign
}

pub(super) fn collect_fake_ptr_metadata_locals_v2(
    arg_count: usize,
    local_tys: &[Ty],
    blocks: &[Block],
) -> BTreeSet<usize> {
    (0..local_tys.len())
        .filter(|&idx| is_fake_ptr_metadata_local_v2(arg_count, local_tys, blocks, idx))
        .collect()
}

/// The type capture gives local `_idx` of a body with `arg_count` arguments,
/// whose `rustc` type translates to `translated`. A dead local, one that is
/// neither the return place nor an argument and that no statement,
/// terminator, or debuginfo entry mentions (not even a storage marker or a
/// `PlaceMention`), is never read, written, borrowed, allocated, or dropped,
/// so its type is unobservable. Such a local whose type is outside the
/// Profile v2 local fragment, or does not translate, gets `()` instead of
/// failing the body; `rustc` leaves such locals behind when it removes the
/// fake borrows of a match guard. Every other local keeps its translation,
/// so this depends only on the body.
pub(crate) fn dead_local_ty(
    idx: usize,
    arg_count: usize,
    mentioned: bool,
    translated: Result<Ty, String>,
) -> Result<Ty, String> {
    if idx <= arg_count || mentioned {
        return translated;
    }
    match translated {
        Ok(t) if t.is_sized() && t.is_supported_v2_local() => Ok(t),
        _ => Ok(Ty::Unit),
    }
}

/// Validates that every local in a MIR body is `Sized` and belongs to the
/// Profile v2 local type fragment
/// (`Trusted.MirSemantics.isSupportedV2LocalTy`), prior to aliasing-mix checks
/// (which run after single-purpose `BoxAsRef` deref-temporary promotion in
/// `extract`).
pub(crate) fn validate_local_ty_fragment(local_tys: &[Ty]) -> Result<(), String> {
    for (idx, lty) in local_tys.iter().enumerate() {
        if !lty.is_sized() {
            return Err(format!("unsized local _{idx} of type {lty:?} is unsupported"));
        }
        if !lty.is_supported_v2_local() {
            return Err(format!(
                "local _{idx} of type {lty:?} is outside the Profile v2 type fragment"
            ));
        }
    }
    Ok(())
}

pub(crate) fn validate_local_tb_fragment(local_tys: &[Ty]) -> Result<(), String> {
    for (idx, lty) in local_tys.iter().enumerate() {
        if !lty.is_sized() {
            return Err(format!("unsized local _{idx} of type {lty:?} is unsupported"));
        }
        if !lty.is_supported_tb_local() {
            return Err(format!(
                "local _{idx} of type {lty:?} is outside the Profile v3 Tree Borrows type fragment"
            ));
        }
    }
    Ok(())
}

/// Validates that every local in a MIR body belongs to the Profile v2 local
/// type fragment and does not mix reference and raw-pointer locals
/// (`Trusted.MirSemantics.bodyMixesRefsAndRawPtrsV2`), exempting
/// `fake_meta_locals` from the mixing check.
pub(crate) fn validate_local_tys_for_mode(
    local_tys: &[Ty],
    fake_meta_locals: &BTreeSet<usize>,
    mode: AliasingMode,
) -> Result<(), String> {
    match mode {
        AliasingMode::NoAliasingV2 => {
            validate_local_tys_with_exemptions(local_tys, fake_meta_locals)
        }
        AliasingMode::ConcurrentV2 => validate_local_ty_fragment(local_tys),
        AliasingMode::TreeBorrowsV3 => {
            validate_local_tb_fragment(local_tys)?;
            let has_non_fake_raw_ptr = local_tys
                .iter()
                .enumerate()
                .any(|(idx, ty)| ty.has_raw_ptr_tb() && !fake_meta_locals.contains(&idx));
            if local_tys.iter().any(Ty::has_heap_handle_tb) && has_non_fake_raw_ptr {
                return Err(
                    "body mixes Vec/Box heap-handle and raw-pointer locals, which Profile v3 \
                     Tree Borrows refuses to preserve heap-handle layout encapsulation"
                        .to_string(),
                );
            }
            Ok(())
        }
    }
}

pub(crate) fn validate_local_tys_with_exemptions(
    local_tys: &[Ty],
    fake_meta_locals: &BTreeSet<usize>,
) -> Result<(), String> {
    validate_local_ty_fragment(local_tys)?;
    // Mirrors `Trusted.MirSemantics.bodyMixesRefsAndRawPtrsV2`: Profile v2 has
    // no aliasing model, so it admits no body that could derive references
    // from raw pointers or access referenced memory through them; metadata-only
    // `FakeForPtrMetadata` temporaries (`isFakePtrMetadataLocalV2`) never incur
    // a retag and are read solely by `UnOp::PtrMetadata`.
    let has_non_fake_raw_ptr = local_tys
        .iter()
        .enumerate()
        .any(|(idx, ty)| ty.has_raw_ptr_v2() && !fake_meta_locals.contains(&idx));
    if local_tys.iter().any(Ty::has_ref_v2) && has_non_fake_raw_ptr {
        return Err("body mixes reference and raw-pointer locals, which Profile v2 \
             refuses because it does not model Rust's pointer aliasing rules"
            .to_string());
    }
    Ok(())
}

/// Checks `Trusted.Concurrency.rawPtrsConfinedToUnsafeCellV2`: raw pointers in
/// a concurrent body may come from `UnsafeCell::get` / `Atomic::as_ptr`, but
/// never from `BinOp::Offset`, `CastKind::IntToPtr`, size-widening
/// `CastKind::PtrToPtr`, `Rvalue::AddressOf` on a ref-bearing local, or
/// `CoreCallOp::PtrAdd`.
pub(crate) fn check_raw_ptrs_confined_to_unsafe_cell(
    local_tys: &[Ty],
    blocks: &[Block],
) -> Result<(), String> {
    let check_op_ty = |op: &Operand| -> Option<Ty> {
        match op {
            Operand::Copy { local } | Operand::Move { local } => {
                local_tys.get(*local as usize).cloned()
            }
            Operand::CopyPlace { place } | Operand::MovePlace { place } => {
                let mut cur = local_tys.get(place.local as usize)?.clone();
                for elem in &place.projection {
                    cur = match elem {
                        PlaceElem::Deref => match cur {
                            Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. } => *pointee,
                            _ => return None,
                        },
                        PlaceElem::Field { ty, .. } => ty.clone(),
                        PlaceElem::ConstantIndex { .. } | PlaceElem::Index { .. } => match cur {
                            Ty::Array { elem, .. } | Ty::Slice { elem } => *elem,
                            _ => return None,
                        },
                        PlaceElem::Subslice { .. } => match cur {
                            Ty::Array { elem, .. } | Ty::Slice { elem } => Ty::Slice { elem },
                            _ => return None,
                        },
                        PlaceElem::Downcast { .. } => cur,
                    };
                }
                Some(cur)
            }
            Operand::Constant { ty, .. } => Some(ty.clone()),
        }
    };
    for block in blocks {
        for stmt in &block.statements {
            if let Statement::Assign { value, .. } = stmt {
                match value {
                    Rvalue::Binary { op: BinOp::Offset, .. } => {
                        return Err("concurrent raw pointers prohibit BinOp::Offset".into());
                    }
                    Rvalue::Cast { cast_kind: CastKind::IntToPtr, .. } => {
                        return Err("concurrent raw pointers prohibit IntToPtr casts".into());
                    }
                    Rvalue::Cast { cast_kind: CastKind::PtrToPtr, operand, ty } => {
                        let Some(Ty::RawPtr { pointee: src_pt, .. }) = check_op_ty(operand) else {
                            return Err(
                                "concurrent PtrToPtr cast requires raw-pointer operand".into(),
                            );
                        };
                        let Ty::RawPtr { pointee: dst_pt, .. } = ty else {
                            return Err(
                                "concurrent PtrToPtr cast requires raw-pointer target".into(),
                            );
                        };
                        let (Some((src_sz, _)), Some((dst_sz, _))) =
                            (src_pt.v2_layout(), dst_pt.v2_layout())
                        else {
                            return Err("concurrent PtrToPtr cast requires sized pointees".into());
                        };
                        if dst_sz > src_sz {
                            return Err("concurrent PtrToPtr cast cannot widen pointee size".into());
                        }
                    }
                    Rvalue::AddressOf { place, .. } => {
                        let Some(root_ty) = local_tys.get(place.local as usize) else {
                            return Err("AddressOf base local out of bounds".into());
                        };
                        if root_ty.has_ref_v2() {
                            return Err(
                                "concurrent raw pointers prohibit AddressOf of reference-bearing \
                                 local"
                                    .into(),
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
        if matches!(
            &block.terminator,
            Terminator::CoreCall { op: CoreCallOp::PtrAdd { .. }, .. }
        ) {
            return Err("concurrent raw pointers prohibit CoreCallOp::PtrAdd".into());
        }
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn validate_local_tys(local_tys: &[Ty]) -> Result<(), String> {
    validate_local_tys_with_exemptions(local_tys, &BTreeSet::new())
}

/// Validated MIR function body enforcing
/// `Trusted.MirSemantics.BodyStaticAdmitted`, constant/retag/storage
/// invariants, static rvalue/terminator typing, and in-bounds local/block
/// references by construction.
///
/// Most checks in [`Body::try_new`] (static `BodyStaticAdmitted` conditions,
/// constant/index/storage bounds, and operand/destination typing for
/// `Rvalue` and `Terminator::SwitchInt`) mirror `BodyStaticAdmitted` and
/// `WellFormed` in `Trusted.MirSemantics` for fail-fast defense in depth; full
/// runtime safety (such as division-by-zero and initialized-local checks) is
/// enforced by `WellFormed`. By contrast, [`check_use_retag`] is the sole
/// soundness guard for erasing `WithRetag::Yes` in `lean.rs`, because
/// `Trusted.MirAst.Rvalue.use` carries no retag field (load-bearing for
/// reference-bearing types such as [`Ty::Ref`], whose retagging `Use`
/// rvalues are captured as [`Rvalue::UseRetag`] instead).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Body {
    pub(super) arg_count: usize,
    pub(super) is_unsafe: bool,
    pub(super) local_tys: Vec<Ty>,
    pub(super) blocks: Vec<Block>,
    /// Source contract key, attached to the same body produced for its DefId.
    /// Inventory indices remain navigation metadata; this value enters the
    /// theorem subject and selects the reviewed unsafe caller requirements.
    pub(super) identity: String,
    /// Whether this body is an external stub (`isExternal := true`,
    /// `basicBlocks := []`) whose signature is captured without translating
    /// its body. Omitted from `capture.json` when `false` so existing Schema
    /// v5 captures keep their exact serialized bytes.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub(super) is_external: bool,
    /// Calling convention of this body (`Trusted.MirAst.Body.abi`). Omitted
    /// from `capture.json` when `AbiKind::Rust` so existing Schema v5 captures
    /// keep their exact serialized bytes; emitted explicitly in `Captured.lean`
    /// on every body.
    #[serde(default, skip_serializing_if = "AbiKind::is_rust")]
    pub(super) abi: AbiKind,
    /// Program-wide vtable descriptors attached when `vtables` is non-empty
    /// (`Trusted.MirAst.Body.vtables`). Omitted from `capture.json` when empty
    /// so non-`dyn` captures keep exact manifest bytes.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(super) vtables: Vec<VTableDesc>,
    /// Intra-crate static `ty::FnDef` callee identities extracted from MIR
    /// assign-rvalue operands and call/branch/assert terminators for Tarjan SCC
    /// `.olean` sharding. Omitted from `capture.json` and projected into
    /// `capture_shards.json`.
    #[serde(skip)]
    pub(super) callees: BTreeSet<String>,
    /// Aliasing validation mode under which this body was validated. Omitted
    /// from `capture.json` and checked by `Program::try_new_with_aliasing_mode`
    /// so `TreeBorrowsV3`-validated bodies cannot be stamped into a
    /// `NoAliasingV2` (`mirProfileVersion = 2`) program.
    #[serde(skip)]
    pub(super) aliasing_mode: AliasingMode,
    /// Per-local Tree Borrows type facts (`TbProgramMeta` / `MiriTypeFacts`),
    /// populated only under `AliasingMode::TreeBorrowsV3` for `!Freeze`
    /// (`UnsafeCell` / `Cell`) reference/Box locals. Omitted from
    /// `capture.json` when empty so Profile v1/v2 captures stay byte-identical.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(super) tb_local_facts: Vec<(usize, TbLocalFacts)>,
    /// Per-struct-field Tree Borrows facts keyed by `(struct_id, field_idx)`,
    /// populated only under `AliasingMode::TreeBorrowsV3` for structs carrying
    /// a direct reference or `Box` field to a `!Freeze` pointee (such as
    /// `core::cell::BorrowRef`). Omitted from `capture.json` when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(super) tb_struct_field_facts: Vec<((u32, usize), TbLocalFacts)>,
}

impl Body {
    /// Validate and construct a signature-only external stub body
    /// (`is_external = true`, `blocks = []`), mirroring
    /// `Trusted.MirSemantics.StubBodyStaticAdmittedV2`.
    #[cfg(test)]
    pub fn try_new_external_stub(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_and_mode(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            AbiKind::Rust,
            AliasingMode::NoAliasingV2,
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AbiKind`] under default Profile v2 aliasing.
    #[allow(dead_code)]
    pub fn try_new_external_stub_with_abi(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        abi: AbiKind,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            abi,
            AliasingMode::NoAliasingV2,
            Vec::new(),
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AliasingMode`] and `AbiKind::Rust`.
    #[cfg(test)]
    pub fn try_new_external_stub_with_mode(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        mode: AliasingMode,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            AbiKind::Rust,
            mode,
            Vec::new(),
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AbiKind`] and [`AliasingMode`].
    #[allow(dead_code)]
    pub fn try_new_external_stub_with_abi_and_mode(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        abi: AbiKind,
        mode: AliasingMode,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            abi,
            mode,
            Vec::new(),
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AbiKind`] and vtable table under default Profile v2
    /// aliasing.
    #[allow(dead_code)]
    pub fn try_new_external_stub_with_abi_and_vtables(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        abi: AbiKind,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        Self::try_new_external_stub_with_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            identity,
            abi,
            AliasingMode::NoAliasingV2,
            vtables,
        )
    }

    /// Validate and construct a signature-only external stub body with an
    /// explicit admitted [`AbiKind`], [`AliasingMode`], and vtable table.
    pub fn try_new_external_stub_with_abi_mode_and_vtables(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        identity: String,
        abi: AbiKind,
        mode: AliasingMode,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        if matches!(abi, AbiKind::C { unwind: true } | AbiKind::System { unwind: true }) {
            return Err("unwinding foreign stub ABIs are unsupported".into());
        }
        if identity.is_empty() {
            return Err("captured function identity must not be empty".into());
        }
        if local_tys.len() != arg_count + 1 {
            return Err(format!(
                "external stub has {} locals for argument count {arg_count} (expected {})",
                local_tys.len(),
                arg_count + 1
            ));
        }
        validate_local_tys_for_mode(&local_tys, &BTreeSet::new(), mode)?;
        if let Some((idx, ty)) = local_tys.iter().enumerate().find(|(_, ty)| ty.has_nested_ref_v2())
        {
            return Err(format!(
                "signature local _{idx} of type {ty:?} contains a nested `&&T` reference, \
                 which Profile v2 admits only as an intra-body local"
            ));
        }
        Ok(Self {
            arg_count,
            is_unsafe,
            local_tys,
            blocks: Vec::new(),
            identity,
            is_external: true,
            abi,
            vtables,
            callees: BTreeSet::new(),
            aliasing_mode: mode,
            tb_local_facts: Vec::new(),
            tb_struct_field_facts: Vec::new(),
        })
    }
    #[cfg(test)]
    pub fn try_new(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_and_abi(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            BTreeSet::new(),
            AbiKind::Rust,
        )
    }

    #[cfg(test)]
    pub fn try_new_with_callees(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_and_abi(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            callees,
            AbiKind::Rust,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_callees_and_abi(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
        abi: AbiKind,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            callees,
            abi,
            AliasingMode::NoAliasingV2,
            Vec::new(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_mode(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
        abi: AbiKind,
        mode: AliasingMode,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            callees,
            abi,
            mode,
            Vec::new(),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_callees_abi_and_vtables(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
        abi: AbiKind,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        Self::try_new_with_callees_abi_mode_and_vtables(
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            callees,
            abi,
            AliasingMode::NoAliasingV2,
            vtables,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn try_new_with_callees_abi_mode_and_vtables(
        arg_count: usize,
        is_unsafe: bool,
        local_tys: Vec<Ty>,
        blocks: Vec<Block>,
        identity: String,
        callees: BTreeSet<String>,
        abi: AbiKind,
        mode: AliasingMode,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        if identity.is_empty() {
            return Err("captured function identity must not be empty".into());
        }
        if blocks.is_empty() {
            return Err("MIR body contains no basic blocks".into());
        }
        if arg_count >= local_tys.len() {
            return Err(format!(
                "argument count {arg_count} out of bounds for {} locals",
                local_tys.len()
            ));
        }
        let fake_meta_locals = collect_fake_ptr_metadata_locals_v2(arg_count, &local_tys, &blocks);
        validate_local_tys_for_mode(&local_tys, &fake_meta_locals, mode)?;
        if mode == AliasingMode::ConcurrentV2 {
            check_raw_ptrs_confined_to_unsafe_cell(&local_tys, &blocks)?;
        }
        // Locals that may be moved into stack memory (`promoteLocalToMemory` in
        // `Step.lean`), covering all four callers:
        // 1. `Rvalue::Ref` / `Rvalue::AddressOf` on a non-deref place.
        // 2. `moveLocalPlaceV2` (`Operand::MovePlace` on a field chain of a
        //    non-tuple, non-overflow-pair local with a Profile v2 layout).
        // 3. `dropLocalPlaceV2` (`Terminator::Drop` on a non-deref projection
        //    of a local other than a tuple field chain).
        // Because a promoted local remains `.indirect` for the rest of the
        // body, immediate-only `Option`/payload-enum downcast moves
        // (`allowDowncastMove`) and unmodeled in-memory `Option` payload
        // downcasts (`Option<bool>`, `Option<()>`, `Option<Vec<ZST>>`) stay
        // refused on any local in `promoted_locals`.
        let mut promoted_locals = BTreeSet::new();
        let record_move_operand = |op: &Operand, promoted: &mut BTreeSet<u32>| {
            if let Operand::MovePlace { place } = op
                && matches!(place.projection.first(), Some(PlaceElem::Field { .. }))
                && local_tys.get(place.local as usize).is_some_and(|t| {
                    !matches!(t, Ty::Tuple { .. })
                        && !t.has_overflow_pair_v2()
                        && t.v2_layout().is_some()
                })
            {
                promoted.insert(place.local);
            }
        };
        let record_rvalue = |value: &Rvalue, promoted: &mut BTreeSet<u32>| match value {
            Rvalue::Ref { place, .. } | Rvalue::AddressOf { place, .. } => {
                if !matches!(place.projection.first(), Some(PlaceElem::Deref)) {
                    promoted.insert(place.local);
                }
            }
            Rvalue::Use { operand, .. }
            | Rvalue::UseRetag { operand }
            | Rvalue::Unary { operand, .. }
            | Rvalue::Cast { operand, .. }
            | Rvalue::Repeat { operand, .. }
            | Rvalue::AggregateRangeTo { end: operand, .. }
            | Rvalue::AggregateRangeFrom { start: operand, .. } => {
                record_move_operand(operand, promoted);
            }
            Rvalue::Binary { left, right, .. }
            | Rvalue::AggregateRange { start: left, end: right, .. } => {
                record_move_operand(left, promoted);
                record_move_operand(right, promoted);
            }
            Rvalue::AggregateTuple { fields }
            | Rvalue::AggregateArray { elems: fields, .. }
            | Rvalue::AggregateStruct { fields, .. }
            | Rvalue::AggregateAdtEnum { fields, .. } => {
                for op in fields {
                    record_move_operand(op, promoted);
                }
            }
            Rvalue::AggregateUnion { val, .. } => record_move_operand(val, promoted),
            Rvalue::AggregateRawPtr { data_ptr, meta, .. } => {
                record_move_operand(data_ptr, promoted);
                record_move_operand(meta, promoted);
            }
            Rvalue::ReifyFnPtr { operand, .. } => record_move_operand(operand, promoted),
            Rvalue::AggregateOption { payload, .. } => {
                if let Some(op) = payload {
                    record_move_operand(op, promoted);
                }
            }
            Rvalue::Discriminant { .. }
            | Rvalue::FakeAddressOf { .. }
            | Rvalue::AggregateOrdering { .. } => {}
        };
        for block in &blocks {
            for stmt in &block.statements {
                if let Statement::Assign { value, .. } | Statement::AssignPlace { value, .. } = stmt
                {
                    record_rvalue(value, &mut promoted_locals);
                }
            }
            match &block.terminator {
                Terminator::SwitchInt { operand, .. }
                | Terminator::Assert { cond: operand, .. } => {
                    record_move_operand(operand, &mut promoted_locals);
                }
                Terminator::CoreCall { args, .. }
                | Terminator::OsSync { args, .. }
                | Terminator::Call { args, .. }
                | Terminator::SysrootCall { args, .. }
                | Terminator::CallNe { args, .. }
                | Terminator::CallVia { args, .. }
                | Terminator::VtableCall { args, .. } => {
                    for op in args {
                        record_move_operand(op, &mut promoted_locals);
                    }
                }
                Terminator::CallIndirect { func, args, .. } => {
                    record_move_operand(func, &mut promoted_locals);
                    for op in args {
                        record_move_operand(op, &mut promoted_locals);
                    }
                }
                Terminator::Drop { place, .. } => {
                    if !place.projection.is_empty()
                        && !matches!(place.projection.first(), Some(PlaceElem::Deref))
                        && !(matches!(place.projection.first(), Some(PlaceElem::Field { .. }))
                            && matches!(
                                local_tys.get(place.local as usize),
                                Some(Ty::Tuple { .. })
                            ))
                    {
                        promoted_locals.insert(place.local);
                    }
                }
                Terminator::Goto { .. }
                | Terminator::Ret
                | Terminator::Unreachable
                | Terminator::UnwindResume
                | Terminator::Unsupported => {}
            }
        }
        fn is_top_level_mut_shared_ref_param(ty: &Ty) -> bool {
            matches!(
                ty,
                Ty::Ref { mutability: Mutability::Mut, pointee }
                    if pointee.is_shared_ref_struct_or_enum()
            )
        }
        fn place_proj_target_has_ref(mut cur: Ty, projs: &[PlaceElem]) -> bool {
            for elem in projs {
                match elem {
                    PlaceElem::Field { ty, .. } => cur = ty.clone(),
                    PlaceElem::Downcast { variant_idx } => match cur {
                        Ty::AdtEnum(aty) => match aty.variants().get(*variant_idx) {
                            Some(vty) => cur = vty.clone(),
                            None => return true,
                        },
                        Ty::Option { elem } if *variant_idx == 1 => cur = *elem,
                        _ => return true,
                    },
                    PlaceElem::Index { .. } | PlaceElem::ConstantIndex { .. } => match cur {
                        Ty::Array { elem, .. } | Ty::Slice { elem } => cur = *elem,
                        _ => return true,
                    },
                    PlaceElem::Subslice { .. } => match cur {
                        Ty::Array { elem, .. } | Ty::Slice { elem } => cur = Ty::Slice { elem },
                        _ => return true,
                    },
                    PlaceElem::Deref => return true,
                }
            }
            cur.has_ref_v2()
        }
        fn place_deref_mutates_shared_ref(local_tys: &[Ty], place: &Place) -> bool {
            match (local_tys.get(place.local as usize), place.projection.split_first()) {
                (
                    Some(Ty::Ref { mutability: Mutability::Mut, pointee }),
                    Some((PlaceElem::Deref, rest)),
                ) if pointee.is_shared_ref_struct_or_enum() => {
                    place_proj_target_has_ref((**pointee).clone(), rest)
                }
                _ => false,
            }
        }
        fn operand_is_mut_shared_ref(local_tys: &[Ty], op: &Operand) -> bool {
            match op {
                Operand::Copy { local } | Operand::Move { local } => {
                    local_tys.get(*local as usize).is_some_and(is_top_level_mut_shared_ref_param)
                }
                Operand::CopyPlace { place } | Operand::MovePlace { place } => {
                    if place.projection.is_empty() {
                        local_tys
                            .get(place.local as usize)
                            .is_some_and(is_top_level_mut_shared_ref_param)
                    } else {
                        matches!(
                            place.projection.last(),
                            Some(PlaceElem::Field { ty, .. })
                                if is_top_level_mut_shared_ref_param(ty)
                        )
                    }
                }
                Operand::Constant { ty, .. } => is_top_level_mut_shared_ref_param(ty),
            }
        }
        fn stmt_rv_mutates_shared_ref(local_tys: &[Ty], dst: &Place, rv: &Rvalue) -> bool {
            match rv {
                Rvalue::Ref { mutability: Mutability::Mut, place } => {
                    if place.projection.as_slice() == [PlaceElem::Deref]
                        && local_tys
                            .get(place.local as usize)
                            .is_some_and(is_top_level_mut_shared_ref_param)
                    {
                        !(dst.projection.is_empty()
                            && local_tys
                                .get(dst.local as usize)
                                .is_some_and(is_top_level_mut_shared_ref_param))
                    } else {
                        place_deref_mutates_shared_ref(local_tys, place)
                    }
                }
                Rvalue::AddressOf { place, .. } => {
                    matches!(place.projection.first(), Some(PlaceElem::Deref))
                        && local_tys
                            .get(place.local as usize)
                            .is_some_and(is_top_level_mut_shared_ref_param)
                }
                _ => false,
            }
        }
        fn body_mutates_shared_ref_field(local_tys: &[Ty], blocks: &[Block]) -> bool {
            for blk in blocks {
                for stmt in &blk.statements {
                    match stmt {
                        Statement::Assign { local, value } => {
                            let dst = Place { local: *local, projection: Vec::new() };
                            if stmt_rv_mutates_shared_ref(local_tys, &dst, value) {
                                return true;
                            }
                        }
                        Statement::AssignPlace { place, value } => {
                            if place_deref_mutates_shared_ref(local_tys, place)
                                || stmt_rv_mutates_shared_ref(local_tys, place, value)
                            {
                                return true;
                            }
                        }
                        Statement::SetDiscriminant { place, .. } => {
                            if place_deref_mutates_shared_ref(local_tys, place) {
                                return true;
                            }
                        }
                        Statement::IntrinsicCopyNonoverlapping { .. } => return true,
                        Statement::StorageLive { .. }
                        | Statement::StorageDead { .. }
                        | Statement::PlaceMention { .. }
                        | Statement::PlaceMentionPlace { .. }
                        | Statement::IntrinsicAssume { .. }
                        | Statement::Nop => {}
                    }
                }
                match &blk.terminator {
                    Terminator::Call { .. }
                    | Terminator::SysrootCall { .. }
                    | Terminator::CallNe { .. }
                    | Terminator::CallVia { .. } => {}
                    Terminator::CoreCall { op, args, dst, .. } => {
                        if place_deref_mutates_shared_ref(local_tys, dst)
                            || (!matches!(op, CoreCallOp::SliceIterNext { .. })
                                && args.iter().any(|a| operand_is_mut_shared_ref(local_tys, a)))
                        {
                            return true;
                        }
                    }
                    Terminator::VtableCall { args, .. }
                    | Terminator::CallIndirect { args, .. } => {
                        if args.iter().any(|a| operand_is_mut_shared_ref(local_tys, a)) {
                            return true;
                        }
                    }
                    Terminator::Drop { place, .. } => {
                        if place_deref_mutates_shared_ref(local_tys, place) {
                            return true;
                        }
                    }
                    Terminator::Goto { .. }
                    | Terminator::Ret
                    | Terminator::Unreachable
                    | Terminator::SwitchInt { .. }
                    | Terminator::Assert { .. }
                    | Terminator::UnwindResume
                    | Terminator::OsSync { .. }
                    | Terminator::Unsupported => {}
                }
            }
            false
        }
        if local_tys[0].has_nested_ref_v2() {
            return Err(format!(
                "signature local _0 of type {:?} contains a nested reference, \
                 which Profile v2 admits only as an intra-body local",
                local_tys[0]
            ));
        }
        let mut any_top_level_mut_shared_ref_param = false;
        for (idx, ty) in local_tys[1..=arg_count].iter().enumerate() {
            let local_idx = idx + 1;
            if ty.has_nested_ref_v2() {
                if is_top_level_mut_shared_ref_param(ty) {
                    any_top_level_mut_shared_ref_param = true;
                } else {
                    return Err(format!(
                        "signature local _{local_idx} of type {ty:?} contains a nested `&&T` \
                         reference, which Profile v2 admits only as an intra-body local"
                    ));
                }
            }
        }
        if any_top_level_mut_shared_ref_param && body_mutates_shared_ref_field(&local_tys, &blocks)
        {
            return Err(
                "body mutates or mutably borrows a reference-bearing field through a `&mut` \
                 shared-ref struct/enum parameter"
                    .into(),
            );
        }
        fn check_local<'a>(local_tys: &'a [Ty], local: u32, role: &str) -> Result<&'a Ty, String> {
            local_tys
                .get(local as usize)
                .ok_or_else(|| format!("{role} local {local} out of bounds"))
        }
        fn check_place(
            local_tys: &[Ty],
            place: &Place,
            role: &str,
            allow_unsized_deref: bool,
            require_mut_deref: bool,
            in_memory_local: bool,
        ) -> Result<Ty, String> {
            let base = check_local(local_tys, place.local, role)?;
            let mut cur = base.clone();
            let mut saw_deref = false;
            let mut saw_slice_deref = false;
            let mut downcast_variant: Option<usize> = None;
            for (step, elem) in place.projection.iter().enumerate() {
                match elem {
                    PlaceElem::Deref => {
                        if saw_deref || step != 0 || downcast_variant.is_some() {
                            return Err(
                                "nested or post-field deref projections are unsupported".into()
                            );
                        }
                        saw_deref = true;
                        match &cur {
                            Ty::Ref { mutability, pointee }
                            | Ty::RawPtr { mutability, pointee } => {
                                if require_mut_deref && *mutability != Mutability::Mut {
                                    return Err(
                                        "cannot write through shared pointer/reference".into()
                                    );
                                }
                                // An unsized slice pointee is admitted only
                                // as the base of optional `Subslice`
                                // projections followed by an `Index`
                                // projection (yielding a sized element place),
                                // or when `allow_unsized_deref` permits
                                // borrowing/reborrowing the slice itself.
                                let after_subslice = place.projection[step + 1..]
                                    .iter()
                                    .find(|e| !matches!(e, PlaceElem::Subslice { .. }));
                                let indexed =
                                    matches!(after_subslice, Some(PlaceElem::Index { .. }));
                                if !allow_unsized_deref && !indexed && !pointee.is_sized() {
                                    return Err(format!(
                                        "unsized deref of {pointee:?} is unsupported here"
                                    ));
                                }
                                saw_slice_deref = !pointee.is_sized();
                                cur = (**pointee).clone();
                            }
                            _ => {
                                return Err(format!("cannot deref non-pointer local type {cur:?}"));
                            }
                        }
                    }
                    PlaceElem::Downcast { variant_idx } => {
                        // A downcast reads an `Option` or payload enum variant
                        // (`Trusted.MirSemantics.projectValFieldV2` /
                        // `projectMemoryPlaceV2`), which Profile v2 models for
                        // reads and supported borrows but never for writes
                        // (`resolvePlaceDestV2` has no `.downcast` arm).
                        if role == "assignment"
                            || (saw_deref && require_mut_deref)
                            || downcast_variant.is_some()
                        {
                            return Err("nested downcast projections, or a write through a \
                                        downcast, are unsupported"
                                .into());
                        }
                        // A payload enum variant's fields are read through
                        // `Trusted.MirSemantics.projectValFieldV2` or
                        // `projectMemoryPlaceV2`. Writing one, or borrowing it
                        // mutably, could store bytes at the tag of a niche
                        // enum without `adtFinishEncodeV2`'s check, so both
                        // are refused, except a mutable borrow of a field of
                        // a `Direct` enum, whose every variant's fields lie
                        // outside the tag, or of a field of a niche enum's
                        // untagged variant through which no valid store can
                        // change the variant ([`niche_field_untagged`])
                        // (`Trusted.MirSemantics.projsDowncastMutUnsafeV2`).
                        // A recursive payload enum's variants are those of
                        // its one-step unfolding
                        // (`Trusted.MirSemantics.adtVariantsV2`).
                        if let Some(aty) = cur.as_adt_enum() {
                            let direct_ref_mut = role == "ref_mut"
                                && matches!(aty.layout.encoding, AdtTagEncoding::Direct);
                            let niche_ref_mut = role == "ref_mut"
                                && match place.projection.get(step + 1) {
                                    Some(PlaceElem::Field { index, ty }) => {
                                        niche_field_untagged(&aty, *variant_idx, *index, ty)
                                    }
                                    _ => false,
                                };
                            if require_mut_deref
                                || role == "assignment"
                                || (role == "ref_mut" && !direct_ref_mut && !niche_ref_mut)
                            {
                                return Err(format!(
                                    "a write or mutable borrow through a downcast of {cur:?} is \
                                     unsupported"
                                ));
                            }
                            if aty.variant(*variant_idx).is_none() {
                                return Err(format!(
                                    "downcast variant {variant_idx} out of range on {cur:?}"
                                ));
                            }
                            if saw_slice_deref {
                                return Err(format!(
                                    "in-memory downcast of {cur:?} is unsupported"
                                ));
                            }
                            cur = Ty::AdtEnum(Box::new(aty));
                            downcast_variant = Some(*variant_idx);
                            continue;
                        }
                        if !matches!(cur, Ty::Option { .. }) || *variant_idx != 1 {
                            return Err(format!(
                                "unsupported downcast variant {variant_idx} on {cur:?}"
                            ));
                        }
                        // In memory, the payload of `Option<bool>`,
                        // `Option<()>`, and `Option<Vec<ZST>>` has no modeled
                        // offset (`Trusted.MirSemantics.optionSomeOffsetV2`),
                        // and a slice element place is resolved without
                        // downcasts (`Trusted.MirSemantics.sliceElemAddrV2`).
                        let in_memory =
                            saw_deref || in_memory_local || role == "ref" || role == "ref_mut";
                        let unmodeled_payload = matches!(&cur, Ty::Option { elem } if match &**elem {
                            Ty::Bool | Ty::Unit => true,
                            Ty::Vec { elem } => elem.v2_layout().is_none_or(|(size, _)| size == 0),
                            _ => false,
                        });
                        if in_memory && (unmodeled_payload || saw_slice_deref) {
                            return Err(format!("in-memory downcast of {cur:?} is unsupported"));
                        }
                        downcast_variant = Some(*variant_idx);
                    }
                    PlaceElem::Field { index, ty } => {
                        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                        if let Some(variant) = downcast_variant.take() {
                            if let Ty::AdtEnum(aty) = &cur {
                                let expected = aty
                                    .variant(variant)
                                    .and_then(|sty| sty.fields().get(*index).cloned());
                                let Some(expected) = expected else {
                                    return Err(format!(
                                        "unsupported downcast field {index} for variant {variant}"
                                    ));
                                };
                                if expected != *ty {
                                    return Err(format!(
                                        "variant field type {ty:?} disagrees with {expected:?}"
                                    ));
                                }
                                cur = expected;
                                continue;
                            }
                            if variant != 1 || *index != 0 {
                                return Err(format!(
                                    "unsupported downcast field {index} for variant {variant}"
                                ));
                            }
                            let Ty::Option { elem: inner } = &cur else {
                                return Err("downcast field requires Option".into());
                            };
                            if *ty != **inner {
                                return Err(format!(
                                    "Option downcast field type {ty:?} disagrees with {inner:?}"
                                ));
                            }
                            cur = (**inner).clone();
                            continue;
                        }
                        let expected_field = match &cur {
                            Ty::Tuple { fields } => fields.get(*index).cloned(),
                            Ty::Struct(sty) => sty.fields().get(*index).cloned(),
                            Ty::Union(uty) => uty.fields().get(*index).cloned(),
                            // `Trusted.MirSemantics.stepProjectedTyV2`: a
                            // recursive struct's fields are those of its
                            // one-step unfolding.
                            Ty::RecAdt { .. } => match cur.unfold_rec() {
                                Some(Ty::Struct(sty)) => sty.fields().get(*index).cloned(),
                                _ => None,
                            },
                            Ty::OverflowPair(ity) if *index == 0 => Some(Ty::Int(*ity)),
                            Ty::OverflowPair(_) if *index == 1 => Some(Ty::Bool),
                            Ty::RangeTo { elem: e } | Ty::RangeFrom { elem: e }
                                if *index == 0 && **e == usize_ty =>
                            {
                                Some(usize_ty)
                            }
                            Ty::Range { elem: e }
                                if (*index == 0 || *index == 1) && **e == usize_ty =>
                            {
                                Some(usize_ty)
                            }
                            _ => None,
                        };
                        let Some(expected) = expected_field else {
                            return Err(format!("unsupported field {index} projection on {cur:?}"));
                        };
                        if expected != *ty {
                            return Err(format!(
                                "field {index} projection type {ty:?} disagrees with {expected:?}"
                            ));
                        }
                        cur = expected;
                    }
                    PlaceElem::ConstantIndex { offset, min_length, from_end } => {
                        let Ty::Array { elem, len } = &cur else {
                            return Err(format!(
                                "ConstantIndex projection requires fixed-size array type, got {cur:?}"
                            ));
                        };
                        // Match `Trusted.MirSemantics.constantIndexOffset`:
                        // `from_end` is a 1-based offset from `len`
                        // (`1 <= offset <= len`), otherwise 0-based
                        // (`offset < len`), with `len >= min_length`.
                        let out_of_bounds = if *from_end {
                            *offset == 0 || *offset > *len
                        } else {
                            *offset >= *len
                        };
                        if *len < *min_length || out_of_bounds {
                            return Err(format!(
                                "ConstantIndex [{offset} of min {min_length}, from_end={from_end}] out of bounds for array length {len}"
                            ));
                        }
                        cur = (**elem).clone();
                    }
                    PlaceElem::Subslice { from, to, from_end } => {
                        if downcast_variant.is_some() {
                            return Err(
                                "downcast projection must be followed by field projection".into(),
                            );
                        }
                        match &cur {
                            Ty::Array { elem, len } => {
                                let sub_len = if *from_end {
                                    let Some(sum) = from.checked_add(*to) else {
                                        return Err(format!(
                                            "Subslice [{from}..-{to}] overflows usize for array length {len}"
                                        ));
                                    };
                                    if sum > *len {
                                        return Err(format!(
                                            "Subslice [{from}..-{to}] out of bounds for array length {len}"
                                        ));
                                    }
                                    *len - sum
                                } else {
                                    if *from > *to || *to > *len {
                                        return Err(format!(
                                            "Subslice [{from}..{to}] out of bounds for array length {len}"
                                        ));
                                    }
                                    *to - *from
                                };
                                cur = Ty::Array {
                                    elem: elem.clone(),
                                    len: sub_len,
                                };
                            }
                            Ty::Slice { .. } => {
                                if !saw_deref {
                                    return Err(
                                        "Subslice projection on an unsized slice requires a deref"
                                            .into(),
                                    );
                                }
                                if *from_end {
                                    if from.checked_add(*to).is_none() {
                                        return Err(format!(
                                            "Subslice [{from}..-{to}] overflows usize"
                                        ));
                                    }
                                } else if *from > *to {
                                    return Err(format!(
                                        "Subslice [{from}..{to}] has from > to"
                                    ));
                                }
                            }
                            _ => {
                                return Err(format!(
                                    "Subslice projection requires an array or dereferenced slice, got {cur:?}"
                                ));
                            }
                        }
                    }
                    PlaceElem::Index { local } => {
                        if downcast_variant.is_some() {
                            return Err(
                                "downcast projection must be followed by field projection".into()
                            );
                        }
                        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                        let index_ty = check_local(local_tys, *local, "index")?;
                        if *index_ty != usize_ty {
                            return Err(format!(
                                "Index projection local {local} has type {index_ty:?}, not usize"
                            ));
                        }
                        let (Ty::Array { elem, .. } | Ty::Slice { elem }) = &cur else {
                            return Err(format!(
                                "Index projection requires an array or dereferenced slice, got {cur:?}"
                            ));
                        };
                        if matches!(cur, Ty::Slice { .. }) && !saw_deref {
                            return Err(
                                "Index projection on an unsized slice requires a deref".into()
                            );
                        }
                        cur = (**elem).clone();
                    }
                }
            }
            if downcast_variant.is_some() {
                return Err("downcast projection must be followed by field projection".into());
            }
            Ok(cur)
        }
        let check_operand = |local_tys: &[Ty], op: &Operand| -> Result<Ty, String> {
            match op {
                Operand::Copy { local } | Operand::Move { local } => {
                    Ok(check_local(local_tys, *local, "operand")?.clone())
                }
                Operand::CopyPlace { place } => check_place(
                    local_tys,
                    place,
                    "operand",
                    false,
                    false,
                    promoted_locals.contains(&place.local),
                ),
                // `Trusted.MirSemantics.readPlaceV2` models a move out of one
                // field of a tuple local (`move (_t.1)`, which rustc emits for
                // overflow checks) by deinitializing just that field, and a
                // move out of `(x as Some).0` on an immediate `Option` local
                // (`allowDowncastMove`) by deinitializing the whole local. A
                // projected move through a dereference (`move (*p)`) or out of
                // an in-memory `Option` local stays `.unsupported`:
                // moving out of `*p` may deinitialize caller memory, which
                // MIR leaves unspecified, and moving out of an `.indirect`
                // `Option` would leave a live copy in memory. Refuse those
                // here so capture fails instead of emitting an obligation no
                // execution can discharge.
                Operand::MovePlace { place }
                    if matches!(place.projection.as_slice(), [PlaceElem::Field { .. }])
                        && matches!(
                            local_tys.get(place.local as usize),
                            Some(Ty::Tuple { .. } | Ty::OverflowPair(_))
                        ) =>
                {
                    check_place(local_tys, place, "operand", false, false, false)
                }
                // A move out of a nested variant field chain of a tuple local
                // (`move ((_t.1 as Some).0)`) projects the leaf from the
                // tuple's value (`moveTuplePathV2`): a tuple has no layout for
                // `moveLocalPlaceV2` to move it in, and a non-downcast nested
                // tuple move fails closed because `partialTuple` tracks only
                // top-level field initialization.
                Operand::MovePlace { place }
                    if place.projection.len() >= 2
                        && matches!(place.projection.first(), Some(PlaceElem::Field { .. }))
                        && place.projection.iter().all(|e| {
                            matches!(e, PlaceElem::Field { .. } | PlaceElem::Downcast { .. })
                        })
                        && place.projection[1..]
                            .iter()
                            .any(|e| matches!(e, PlaceElem::Downcast { .. }))
                        && matches!(
                            local_tys.get(place.local as usize),
                            Some(Ty::Tuple { .. })
                        ) =>
                {
                    check_place(local_tys, place, "operand", false, false, false)
                }
                // A move out of `(x as Some).0` on an immediate `Option` local
                // or `(x as V).0` on a single-field variant of an immediate
                // payload-enum local (including heap-owning and recursive
                // enums) is modeled by recording `.movedEnumDiscr`
                // (`allowDowncastMove`), while multi-field variants and
                // address-taken locals stay refused here.
                Operand::MovePlace { place }
                    if local_tys.get(place.local as usize).is_some_and(|t| {
                        match (t, place.projection.as_slice()) {
                            (
                                Ty::Option { .. },
                                [
                                    PlaceElem::Downcast { variant_idx: 1 },
                                    PlaceElem::Field { index: 0, .. },
                                ],
                            ) => true,
                            (
                                Ty::AdtEnum(aty),
                                [
                                    PlaceElem::Downcast { variant_idx },
                                    PlaceElem::Field { index: 0, .. },
                                ],
                            ) => aty.variant(*variant_idx).is_some_and(|v| v.fields().len() == 1),
                            (
                                Ty::RecAdt { defn, .. },
                                [
                                    PlaceElem::Downcast { variant_idx },
                                    PlaceElem::Field { index: 0, .. },
                                ],
                            ) => matches!(
                                &**defn,
                                Ty::AdtEnum(aty)
                                    if aty
                                        .variant(*variant_idx)
                                        .is_some_and(|v| v.fields().len() == 1)
                            ),
                            _ => false,
                        }
                    }) && !promoted_locals.contains(&place.local) =>
                {
                    check_place(local_tys, place, "operand", false, false, false)
                }
                // A move out of any other field chain of a local
                // (`move (_s.f)`, `move ((_s.f).g)`, `move ((_s.f as V).i)`)
                // runs in the local's stack allocation (`moveLocalPlaceV2`),
                // which needs a layout, and deinitializes the moved field
                // there unless it is reached through a variant.
                Operand::MovePlace { place }
                    if matches!(place.projection.first(), Some(PlaceElem::Field { .. }))
                        && place.projection.iter().all(|e| {
                            matches!(e, PlaceElem::Field { .. } | PlaceElem::Downcast { .. })
                        })
                        && local_tys
                            .get(place.local as usize)
                            .is_some_and(|t| t.v2_layout().is_some()) =>
                {
                    check_place(local_tys, place, "operand", false, false, true)
                }
                Operand::MovePlace { .. } => {
                    Err("projected move operands other than a field chain of a local \
                     with a layout (`move (*p)`, indices) are unsupported: \
                     Profile v2 models partial deinitialization by a move only for locals"
                        .into())
                }
                Operand::Constant { ty, lit } => {
                    validate_constant(ty, lit)?;
                    Ok(ty.clone())
                }
            }
        };
        let check_rvalue = |local_tys: &[Ty], dst_ty: &Ty, value: &Rvalue| -> Result<(), String> {
            let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
            match value {
                Rvalue::Use { operand, with_retag } => {
                    check_use_retag(dst_ty, *with_retag)?;
                    let op_ty = check_operand(local_tys, operand)?;
                    if &op_ty != dst_ty {
                        return Err(
                            "use rvalue operand type disagrees with destination local".into()
                        );
                    }
                }
                Rvalue::UseRetag { operand } => {
                    if dst_ty.is_retag_noop() {
                        return Err("UseRetag requires a reference-bearing destination type".into());
                    }
                    let op_ty = check_operand(local_tys, operand)?;
                    if &op_ty != dst_ty {
                        return Err(
                            "retag use operand type disagrees with destination local".into()
                        );
                    }
                }
                Rvalue::Binary { op, left, right } => {
                    let l_ty = check_operand(local_tys, left)?;
                    let r_ty = check_operand(local_tys, right)?;
                    check_binary_types(*op, &l_ty, &r_ty, dst_ty)?;
                }
                Rvalue::Unary { op, operand } => {
                    let op_ty = check_operand(local_tys, operand)?;
                    check_unary_types(*op, &op_ty, dst_ty)?;
                }
                Rvalue::Cast { cast_kind, operand, ty } => {
                    let src_ty = check_operand(local_tys, operand)?;
                    check_cast_types_for_mode(*cast_kind, &src_ty, ty, dst_ty, mode)?;
                }
                Rvalue::Discriminant { place } => {
                    let src_ty = check_place(
                        local_tys,
                        place,
                        "discriminant",
                        false,
                        false,
                        promoted_locals.contains(&place.local),
                    )?;
                    let expected_discr = match &src_ty {
                        Ty::Enum(ety) => ety.discr(),
                        Ty::Ordering => IntTy { width: IntWidth::I8, signed: true },
                        Ty::Option { .. } => IntTy { width: IntWidth::Isize, signed: true },
                        // `Trusted.MirSemantics.evalAdtDiscriminantOfVal`, on a
                        // payload enum or a recursive one.
                        Ty::AdtEnum(aty) => aty.layout().discr(),
                        Ty::RecAdt { defn, .. } if matches!(&**defn, Ty::AdtEnum(_)) => {
                            let Ty::AdtEnum(aty) = &**defn else { unreachable!() };
                            aty.layout().discr()
                        }
                        _ => {
                            return Err(
                                "discriminant rvalue requires an enum, Ordering, or Option place"
                                    .into(),
                            );
                        }
                    };
                    if *dst_ty != Ty::Int(expected_discr) {
                        return Err(
                            "discriminant rvalue destination type disagrees with enum discriminant"
                                .into(),
                        );
                    }
                }
                Rvalue::Ref { mutability, place } => {
                    let base = check_local(local_tys, place.local, "ref")?;
                    // `check_place` admits a deref only as the first
                    // projection, so a borrow through a deref reborrows the
                    // base local.
                    if matches!(place.projection.first(), Some(PlaceElem::Deref)) {
                        // `&(*p)` for a raw pointer `p` would derive a
                        // reference from a raw pointer, which needs the
                        // aliasing model that Profile v2 lacks. Such a body
                        // mixes reference and non-fake raw-pointer locals and
                        // is already refused by
                        // `validate_local_tys_with_exemptions`; refuse it here
                        // too rather than keep an unreachable rule.
                        if mode == AliasingMode::NoAliasingV2 && matches!(base, Ty::RawPtr { .. }) {
                            return Err("Rvalue::Ref through a raw pointer is unsupported: \
                                 Profile v2 does not derive references from raw pointers"
                                .into());
                        }
                        if *mutability == Mutability::Mut
                            && matches!(base, Ty::Ref { mutability: Mutability::Shared, .. })
                        {
                            return Err("cannot reborrow &mut from shared & reference".into());
                        }
                    } else if base.has_overflow_pair_v2() {
                        return Err(
                            "Rvalue::Ref on a non-addressable local containing an overflow pair \
                             `(T, bool)` is unsupported"
                                .into(),
                        );
                    }
                    let role = if *mutability == Mutability::Mut { "ref_mut" } else { "ref" };
                    let pointee = check_place(local_tys, place, role, true, false, true)?;
                    refuse_overflow_pair_pointee(&pointee, "Rvalue::Ref")?;
                    let expected = Ty::Ref { mutability: *mutability, pointee: Box::new(pointee) };
                    if *dst_ty != expected {
                        return Err(format!(
                            "Rvalue::Ref type {expected:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                }
                Rvalue::AddressOf { mutability, place } => {
                    if place.projection.iter().any(|e| matches!(e, PlaceElem::Downcast { .. })) {
                        return Err("unsupported projection in Rvalue::AddressOf".into());
                    }
                    let base = check_local(local_tys, place.local, "addressOf")?;
                    // `check_place` admits a deref only as the first
                    // projection, so a borrow through a deref reborrows the
                    // base local.
                    if matches!(place.projection.first(), Some(PlaceElem::Deref)) {
                        // `&raw (*r)` for a reference `r` is how runtime MIR
                        // converts a reference to a raw pointer. Such a body
                        // mixes reference and non-fake raw-pointer locals and
                        // is already refused by
                        // `validate_local_tys_with_exemptions`; refuse it here
                        // too rather than keep an unreachable rule.
                        if mode != AliasingMode::TreeBorrowsV3 && matches!(base, Ty::Ref { .. }) {
                            return Err("Rvalue::AddressOf through a reference is unsupported: \
                                 Profile v2 does not derive raw pointers from references"
                                .into());
                        }
                        // `&raw mut *p` through a `*const T` is a borrow-check
                        // error, so this is unreachable. Refusing it keeps a
                        // `*const T` from yielding a `*mut T`, matching the
                        // `PtrToPtr` refusal in [`check_cast_types`].
                        if *mutability == Mutability::Mut
                            && matches!(base, Ty::RawPtr { mutability: Mutability::Shared, .. })
                        {
                            return Err(
                                "cannot take `&raw mut` through a `*const` raw pointer".into()
                            );
                        }
                    } else if base.has_raw_ptr_v2()
                        || base.has_ref_v2()
                        || base.has_overflow_pair_v2()
                    {
                        // Mirrors `Trusted.MirSemantics.{evalAddressOfRvalueV2, placeAddrV2}`:
                        // under CTFE `OFFSET_IS_ADDR = false`, promoting a
                        // pointer-, reference-, heap-handle-, or overflow-pair-bearing
                        // local into a stack allocation is unsupported.
                        return Err(
                            "Rvalue::AddressOf on a local containing pointers, references, \
                             heap handles, or overflow pairs is unsupported in Profile v2"
                                .into(),
                        );
                    }
                    let pointee = check_place(local_tys, place, "addressOf", true, false, true)?;
                    refuse_overflow_pair_pointee(&pointee, "Rvalue::AddressOf")?;
                    let expected =
                        Ty::RawPtr { mutability: *mutability, pointee: Box::new(pointee) };
                    if *dst_ty != expected {
                        return Err(format!(
                            "Rvalue::AddressOf type {expected:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                }
                Rvalue::FakeAddressOf { place } => {
                    if place.projection.as_slice() != [PlaceElem::Deref] {
                        return Err(
                            "Rvalue::FakeAddressOf requires a single Deref projection".into()
                        );
                    }
                    let base = check_local(local_tys, place.local, "fakeAddressOf")?;
                    if !matches!(base, Ty::Ref { .. } | Ty::RawPtr { .. }) {
                        return Err(
                            "Rvalue::FakeAddressOf base local must be a reference or raw pointer"
                                .into(),
                        );
                    }
                    let pointee =
                        check_place(local_tys, place, "fakeAddressOf", true, false, true)?;
                    refuse_overflow_pair_pointee(&pointee, "Rvalue::FakeAddressOf")?;
                    let expected =
                        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(pointee) };
                    if *dst_ty != expected {
                        return Err(format!(
                            "Rvalue::FakeAddressOf type {expected:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                }
                Rvalue::AggregateTuple { fields } => {
                    let overflow_fields;
                    let dst_fields: &[Ty] = match dst_ty {
                        Ty::Unit => &[],
                        Ty::Tuple { fields } => fields.as_slice(),
                        Ty::OverflowPair(ity) => {
                            overflow_fields = [Ty::Int(*ity), Ty::Bool];
                            &overflow_fields
                        }
                        _ => {
                            return Err(format!(
                                "AggregateTuple requires Tuple or Unit destination type, got {dst_ty:?}"
                            ));
                        }
                    };
                    if fields.len() != dst_fields.len() {
                        return Err("AggregateTuple arity disagrees with destination tuple".into());
                    }
                    for (field_op, expected_ty) in fields.iter().zip(dst_fields.iter()) {
                        let got = check_operand(local_tys, field_op)?;
                        if &got != expected_ty {
                            return Err(format!(
                                "AggregateTuple field type {got:?} disagrees with {expected_ty:?}"
                            ));
                        }
                    }
                }
                Rvalue::AggregateArray { elem_ty, elems } => {
                    let Ty::Array { elem: dst_elem, len: dst_len } = dst_ty else {
                        return Err(format!(
                            "AggregateArray requires Array destination type, got {dst_ty:?}"
                        ));
                    };
                    if elem_ty != &**dst_elem || elems.len() != *dst_len || !elem_ty.is_sized() {
                        return Err("AggregateArray element type or length disagrees with destination array".into());
                    }
                    for op in elems {
                        let got = check_operand(local_tys, op)?;
                        if &got != elem_ty {
                            return Err(format!(
                                "AggregateArray element operand type {got:?} disagrees with {elem_ty:?}"
                            ));
                        }
                    }
                }
                Rvalue::AggregateStruct { ty, fields } => {
                    // A recursive struct's fields are those of its one-step
                    // unfolding (`Trusted.MirSemantics.evalRvalueV2`), whose
                    // back edges are the closed `RecAdt`.
                    let unfolded = ty.unfold_rec();
                    let sty = match (ty, &unfolded) {
                        (Ty::Struct(sty), _) | (Ty::RecAdt { .. }, Some(Ty::Struct(sty))) => sty,
                        _ => {
                            return Err(format!(
                                "AggregateStruct requires a struct type, got {ty:?}"
                            ));
                        }
                    };
                    if ty != dst_ty {
                        return Err(format!(
                            "AggregateStruct type {ty:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    if fields.len() != sty.fields().len() {
                        return Err(
                            "AggregateStruct arity disagrees with the struct field count".into()
                        );
                    }
                    for (field_op, expected_ty) in fields.iter().zip(sty.fields()) {
                        let got = check_operand(local_tys, field_op)?;
                        if &got != expected_ty {
                            return Err(format!(
                                "AggregateStruct field type {got:?} disagrees with {expected_ty:?}"
                            ));
                        }
                    }
                }
                Rvalue::AggregateUnion { union_ty, field_idx, val } => {
                    let Ty::Union(uty) = union_ty else {
                        return Err(format!(
                            "AggregateUnion requires a union type, got {union_ty:?}"
                        ));
                    };
                    if union_ty != dst_ty {
                        return Err(format!(
                            "AggregateUnion type {union_ty:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    if !union_ty.is_supported_v2_data() {
                        return Err(format!(
                            "AggregateUnion requires a Profile v2 data union, got {union_ty:?}"
                        ));
                    }
                    let Some(expected_ty) = uty.fields().get(*field_idx) else {
                        return Err(format!(
                            "AggregateUnion field index {field_idx} out of bounds for {} fields",
                            uty.fields().len()
                        ));
                    };
                    let got = check_operand(local_tys, val)?;
                    if &got != expected_ty {
                        return Err(format!(
                            "AggregateUnion field type {got:?} disagrees with {expected_ty:?}"
                        ));
                    }
                }
                Rvalue::AggregateRawPtr { pointee_ty, mutability, data_ptr, meta } => {
                    let expected_dst = Ty::RawPtr {
                        mutability: *mutability,
                        pointee: Box::new(pointee_ty.clone()),
                    };
                    if dst_ty != &expected_dst {
                        return Err(format!(
                            "AggregateRawPtr type {expected_dst:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    if pointee_ty.has_overflow_pair_v2() {
                        return Err(format!(
                            "AggregateRawPtr pointee {pointee_ty:?} is unsupported"
                        ));
                    }
                    let data_ty = check_operand(local_tys, data_ptr)?;
                    match data_ty {
                        Ty::RawPtr { mutability: data_mut, pointee: data_pt }
                            if data_pt.is_sized() =>
                        {
                            if data_mut == Mutability::Shared && *mutability == Mutability::Mut {
                                return Err(
                                    "AggregateRawPtr cannot fabricate *mut from *const".into()
                                );
                            }
                        }
                        other => {
                            return Err(format!(
                                "AggregateRawPtr data operand must be a thin raw pointer, got {other:?}"
                            ));
                        }
                    }
                    let meta_ty = check_operand(local_tys, meta)?;
                    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                    match pointee_ty {
                        Ty::Slice { elem } => {
                            if !elem.is_sized() || meta_ty != usize_ty {
                                return Err(format!(
                                    "AggregateRawPtr slice metadata must be usize for sized elem, got {meta_ty:?}"
                                ));
                            }
                        }
                        Ty::Str => {
                            if meta_ty != usize_ty {
                                return Err(format!(
                                    "AggregateRawPtr str metadata must be usize, got {meta_ty:?}"
                                ));
                            }
                        }
                        other if other.is_sized() => {
                            if meta_ty != Ty::Unit {
                                return Err(format!(
                                    "AggregateRawPtr thin metadata must be (), got {meta_ty:?}"
                                ));
                            }
                        }
                        other => {
                            return Err(format!(
                                "AggregateRawPtr unsized pointee {other:?} is unsupported"
                            ));
                        }
                    }
                }
                Rvalue::ReifyFnPtr { callee: _, operand, ty } => {
                    if !matches!(ty, Ty::FnPtr { .. }) {
                        return Err(format!(
                            "ReifyFnPtr target type must be FnPtr, got {ty:?}"
                        ));
                    }
                    if dst_ty != ty {
                        return Err(format!(
                            "ReifyFnPtr target type {ty:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    let src_ty = check_operand(local_tys, operand)?;
                    if !matches!(src_ty, Ty::FnDef { .. }) {
                        return Err(format!(
                            "ReifyFnPtr operand must be FnDef, got {src_ty:?}"
                        ));
                    }
                }
                Rvalue::Repeat { operand, elem_ty, count } => {
                    let Ty::Array { elem: dst_elem, len: dst_len } = dst_ty else {
                        return Err(format!(
                            "Repeat requires Array destination type, got {dst_ty:?}"
                        ));
                    };
                    if elem_ty != &**dst_elem || *count != *dst_len || !elem_ty.is_sized() {
                        return Err(
                            "Repeat element type or length disagrees with destination array".into(),
                        );
                    }
                    let got = check_operand(local_tys, operand)?;
                    if &got != elem_ty {
                        return Err(format!(
                            "Repeat operand type {got:?} disagrees with {elem_ty:?}"
                        ));
                    }
                }
                Rvalue::AggregateRangeTo { elem_ty, end } => {
                    if *elem_ty != usize_ty
                        || *dst_ty != (Ty::RangeTo { elem: Box::new(usize_ty.clone()) })
                    {
                        return Err("AggregateRangeTo requires RangeTo<usize>".into());
                    }
                    let got = check_operand(local_tys, end)?;
                    if got != usize_ty {
                        return Err("AggregateRangeTo end operand must be usize".into());
                    }
                }
                Rvalue::AggregateRangeFrom { elem_ty, start } => {
                    if *elem_ty != usize_ty
                        || *dst_ty != (Ty::RangeFrom { elem: Box::new(usize_ty.clone()) })
                    {
                        return Err("AggregateRangeFrom requires RangeFrom<usize>".into());
                    }
                    let got = check_operand(local_tys, start)?;
                    if got != usize_ty {
                        return Err("AggregateRangeFrom start operand must be usize".into());
                    }
                }
                Rvalue::AggregateRange { elem_ty, start, end } => {
                    if *elem_ty != usize_ty
                        || *dst_ty != (Ty::Range { elem: Box::new(usize_ty.clone()) })
                    {
                        return Err("AggregateRange requires Range<usize>".into());
                    }
                    let got_start = check_operand(local_tys, start)?;
                    let got_end = check_operand(local_tys, end)?;
                    if got_start != usize_ty || got_end != usize_ty {
                        return Err("AggregateRange bounds must be usize".into());
                    }
                }
                Rvalue::AggregateOption { variant_idx, inner_ty, payload } => {
                    if *dst_ty != (Ty::Option { elem: Box::new(inner_ty.clone()) }) {
                        return Err("AggregateOption requires Option<inner_ty> destination".into());
                    }
                    match (variant_idx, payload) {
                        (0, None) => {}
                        (1, Some(op)) => {
                            let got = check_operand(local_tys, op)?;
                            if got != *inner_ty {
                                return Err("AggregateOption Some payload type mismatch".into());
                            }
                        }
                        _ => return Err("invalid AggregateOption variant/payload".into()),
                    }
                }
                Rvalue::AggregateAdtEnum { ty, variant_idx, fields } => {
                    // A fieldless enum's variant is payload-free
                    // (`Trusted.MirSemantics.evalFieldlessEnumAggregateV2`).
                    if let Ty::Enum(ety) = ty {
                        if ty != dst_ty {
                            return Err(format!(
                                "AggregateAdtEnum type {ty:?} disagrees with destination {dst_ty:?}"
                            ));
                        }
                        if *variant_idx >= ety.discriminants().len() {
                            return Err(format!(
                                "AggregateAdtEnum variant {variant_idx} is out of range"
                            ));
                        }
                        if !fields.is_empty() {
                            return Err("AggregateAdtEnum of a fieldless enum has fields".into());
                        }
                        return Ok(());
                    }
                    // A recursive payload enum's variants are those of its
                    // unfolding (`Trusted.MirSemantics.adtVariantsV2`).
                    let Some(aty) = ty.as_adt_enum() else {
                        return Err(format!("AggregateAdtEnum requires an enum, got {ty:?}"));
                    };
                    if ty != dst_ty {
                        return Err(format!(
                            "AggregateAdtEnum type {ty:?} disagrees with destination {dst_ty:?}"
                        ));
                    }
                    let Some(sty) = aty.variant(*variant_idx) else {
                        return Err(format!(
                            "AggregateAdtEnum variant {variant_idx} is out of range"
                        ));
                    };
                    if fields.len() != sty.fields().len() {
                        return Err("AggregateAdtEnum arity disagrees with the variant".into());
                    }
                    for (field_op, expected_ty) in fields.iter().zip(sty.fields()) {
                        let got = check_operand(local_tys, field_op)?;
                        if &got != expected_ty {
                            return Err(format!(
                                "AggregateAdtEnum field type {got:?} disagrees with {expected_ty:?}"
                            ));
                        }
                    }
                }
                Rvalue::AggregateOrdering { tag_bits } => {
                    if *dst_ty != Ty::Ordering {
                        return Err(format!(
                            "AggregateOrdering requires Ordering destination, got {dst_ty:?}"
                        ));
                    }
                    if !matches!(*tag_bits, 0 | 1 | 0xff) {
                        return Err(format!("invalid AggregateOrdering tag bits {tag_bits:#x}"));
                    }
                }
            }
            Ok(())
        };
        let num_blocks = blocks.len();
        if blocks[0].cleanup {
            return Err("entry basic block bb0 must not be a cleanup block".into());
        }
        let check_block = |target: u32| -> Result<(), String> {
            if (target as usize) >= num_blocks {
                return Err(format!(
                    "target basic block {target} out of bounds for {num_blocks} blocks"
                ));
            }
            Ok(())
        };
        let check_normal_edge = |src_cleanup: bool, target: u32| -> Result<(), String> {
            check_block(target)?;
            if blocks[target as usize].cleanup != src_cleanup {
                return Err(format!(
                    "normal control-flow edge crosses cleanup boundary to bb{target}"
                ));
            }
            Ok(())
        };
        let check_unwind = |unwind: UnwindAction| -> Result<(), String> {
            if let UnwindAction::Cleanup { block: tgt } = unwind {
                check_block(tgt)?;
                if !blocks[tgt as usize].cleanup {
                    return Err(format!(
                        "UnwindAction::Cleanup target bb{tgt} is not a cleanup block"
                    ));
                }
            }
            Ok(())
        };
        for block in &blocks {
            for stmt in &block.statements {
                match stmt {
                    Statement::Assign { local, value } => {
                        let dst_ty = check_local(&local_tys, *local, "assignment")?.clone();
                        check_rvalue(&local_tys, &dst_ty, value)?;
                        if matches!(value, Rvalue::FakeAddressOf { .. })
                            && !fake_meta_locals.contains(&(*local as usize))
                        {
                            return Err(format!(
                                "Rvalue::FakeAddressOf destination _{local} must be a non-argument \
                                 *const temporary read exclusively by UnOp::PtrMetadata"
                            ));
                        }
                    }
                    Statement::AssignPlace { place, value } => {
                        if matches!(value, Rvalue::FakeAddressOf { .. }) {
                            return Err(
                                "Rvalue::FakeAddressOf destination must be an unprojected local"
                                    .into(),
                            );
                        }
                        let require_mut_deref =
                            matches!(place.projection.first(), Some(PlaceElem::Deref));
                        let dst_ty = check_place(
                            &local_tys,
                            place,
                            "assignment",
                            false,
                            require_mut_deref,
                            true,
                        )?;
                        check_rvalue(&local_tys, &dst_ty, value)?;
                    }
                    Statement::StorageLive { local } => {
                        check_local(&local_tys, *local, "storage annotation")?;
                    }
                    Statement::StorageDead { local } => {
                        // `rustc_const_eval`'s `storage_dead` asserts
                        // `local != mir::RETURN_PLACE` ("Cannot make return
                        // place dead"), and `Trusted.MirSemantics` faults with
                        // `.unsupported` on `StorageDead(0)` in
                        // `evalStatement`.
                        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/stack.rs#L582-L590
                        if *local == 0 {
                            return Err("StorageDead on return place _0 is unsupported".into());
                        }
                        check_local(&local_tys, *local, "storage annotation")?;
                    }
                    Statement::PlaceMention { local } => {
                        let local_ty = check_local(&local_tys, *local, "place mention")?;
                        check_place_mention(local_ty)?;
                    }
                    // `Trusted.MirSemantics.evalStatementV2` reads the place
                    // without moving, so admit exactly the places a copy
                    // operand may read. An unprojected mention is
                    // `Statement::PlaceMention` instead.
                    Statement::PlaceMentionPlace { place } => {
                        if place.projection.is_empty() {
                            return Err("PlaceMentionPlace requires a projected place".into());
                        }
                        check_place(
                            &local_tys,
                            place,
                            "operand",
                            false,
                            false,
                            promoted_locals.contains(&place.local),
                        )?;
                    }
                    Statement::IntrinsicAssume { cond } => {
                        let cond_ty = check_operand(&local_tys, cond)?;
                        if cond_ty != Ty::Bool {
                            return Err(format!(
                                "IntrinsicAssume condition must be bool, got {cond_ty:?}"
                            ));
                        }
                    }
                    Statement::IntrinsicCopyNonoverlapping {
                        elem,
                        src,
                        dst,
                        count,
                    } => {
                        let src_ty = check_operand(&local_tys, src)?;
                        let dst_ty = check_operand(&local_tys, dst)?;
                        let count_ty = check_operand(&local_tys, count)?;
                        let usize_ty = Ty::Int(IntTy {
                            width: IntWidth::Isize,
                            signed: false,
                        });
                        match (&src_ty, &dst_ty) {
                            (
                                Ty::RawPtr {
                                    mutability: Mutability::Shared,
                                    pointee: s_pt,
                                },
                                Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: d_pt,
                                },
                            ) if **s_pt == *elem
                                && **d_pt == *elem
                                && elem.is_sized()
                                && elem.is_supported_v2_pointee()
                                && count_ty == usize_ty => {}
                            _ => {
                                return Err(format!(
                                    "invalid IntrinsicCopyNonoverlapping operand types: \
                                     elem={elem:?}, src={src_ty:?}, dst={dst_ty:?}, \
                                     count={count_ty:?}"
                                ));
                            }
                        }
                    }
                    Statement::SetDiscriminant { place, variant_idx } => {
                        let dst_ty = if place.projection.is_empty() {
                            check_local(&local_tys, place.local, "SetDiscriminant")?.clone()
                        } else {
                            let require_mut_deref =
                                matches!(place.projection.first(), Some(PlaceElem::Deref));
                            check_place(
                                &local_tys,
                                place,
                                "assignment",
                                false,
                                require_mut_deref,
                                true,
                            )?
                        };
                        match &dst_ty {
                            Ty::Enum(ety) => {
                                if *variant_idx >= ety.discriminants().len() {
                                    return Err(format!(
                                        "SetDiscriminant variant index {variant_idx} out of \
                                         bounds for enum with {} variants",
                                        ety.discriminants().len()
                                    ));
                                }
                            }
                            Ty::Ordering => {
                                if *variant_idx >= 3 {
                                    return Err(format!(
                                        "SetDiscriminant variant index {variant_idx} out of \
                                         bounds for Ordering"
                                    ));
                                }
                            }
                            Ty::Option { elem } => {
                                if *variant_idx >= 2 {
                                    return Err(format!(
                                        "SetDiscriminant variant index {variant_idx} out of \
                                         bounds for Option"
                                    ));
                                }
                                match elem.as_ref() {
                                    Ty::Ref { .. } => {
                                        if !place.projection.is_empty() {
                                            return Err(format!(
                                                "SetDiscriminant on projected non-addressable \
                                                 Option<&T> place is unsupported: {place:?}"
                                            ));
                                        }
                                    }
                                    Ty::Vec { elem: vec_elem } => {
                                        if vec_elem.v2_layout().is_none_or(|(sz, _)| sz == 0) {
                                            return Err(format!(
                                                "SetDiscriminant on Option<Vec<ZST>> is \
                                                 unsupported: {dst_ty:?}"
                                            ));
                                        }
                                    }
                                    _ => {
                                        if dst_ty.v2_layout().is_none() {
                                            return Err(format!(
                                                "SetDiscriminant on Option without Profile v2 \
                                                 layout is unsupported: {dst_ty:?}"
                                            ));
                                        }
                                    }
                                }
                            }
                            Ty::AdtEnum(aty) => {
                                if dst_ty.has_overflow_pair_v2() {
                                    return Err(format!(
                                        "SetDiscriminant on non-addressable overflow-pair enum is \
                                         unsupported: {dst_ty:?}"
                                    ));
                                }
                                if *variant_idx >= aty.variants().len() {
                                    return Err(format!(
                                        "SetDiscriminant variant index {variant_idx} out of \
                                         bounds for payload enum with {} variants",
                                        aty.variants().len()
                                    ));
                                }
                            }
                            Ty::RecAdt { defn, .. } => match defn.as_ref() {
                                Ty::AdtEnum(aty) => {
                                    if *variant_idx >= aty.variants().len() {
                                        return Err(format!(
                                            "SetDiscriminant variant index {variant_idx} out of \
                                             bounds for recursive payload enum with {} variants",
                                            aty.variants().len()
                                        ));
                                    }
                                }
                                _ => {
                                    return Err(format!(
                                        "SetDiscriminant on non-enum recursive ADT is \
                                         unsupported: {dst_ty:?}"
                                    ));
                                }
                            },
                            _ => {
                                return Err(format!(
                                    "SetDiscriminant on non-enum type is unsupported: {dst_ty:?}"
                                ));
                            }
                        }
                    }
                    Statement::Nop => {}
                }
            }
            match &block.terminator {
                Terminator::Goto { block: tgt } => check_normal_edge(block.cleanup, *tgt)?,
                Terminator::SwitchInt { operand, targets, otherwise } => {
                    let discr_ty = check_operand(&local_tys, operand)?;
                    check_switch_targets(&discr_ty, targets)?;
                    for &(_, target) in targets {
                        check_normal_edge(block.cleanup, target)?;
                    }
                    check_normal_edge(block.cleanup, *otherwise)?;
                }
                Terminator::Assert { cond, target, unwind, .. } => {
                    let cond_ty = check_operand(&local_tys, cond)?;
                    if cond_ty != Ty::Bool {
                        return Err(format!("Assert condition must be bool, got {cond_ty:?}"));
                    }
                    check_normal_edge(block.cleanup, *target)?;
                    check_unwind(*unwind)?;
                }
                Terminator::CoreCall { op, args, dst, target, unwind } => {
                    if !dst.projection.is_empty() {
                        return Err("CoreCall destination must be an unprojected local".into());
                    }
                    let dst_ty =
                        check_local(&local_tys, dst.local, "core call destination")?.clone();
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
                    let isize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
                    // `get_unchecked(&self, index: I) -> &I::Output` takes and
                    // returns shared integer slices; a `&mut [Int]` receiver
                    // reaches the call through a shared reborrow.
                    match (op, arg_tys.as_slice()) {
                        (CoreCallOp::SliceLen, [Ty::Ref { mutability, pointee }])
                            if matches!(
                                &**pointee,
                                Ty::Slice { elem: e }
                                    if e.is_sized_no_ref()
                                        || e.is_owned_data()
                                        || (*mutability == Mutability::Shared
                                            && e.is_shared_ref_struct_or_enum())
                            ) && dst_ty == usize_ty => {}
                        (CoreCallOp::SliceLen, [Ty::RawPtr { pointee, .. }])
                            if matches!(
                                &**pointee,
                                Ty::Slice { elem: e } if e.is_supported_v2_pointee()
                            ) && dst_ty == usize_ty => {}
                        (
                            CoreCallOp::SliceAsPtr { elem },
                            [Ty::Ref {
                                mutability: Mutability::Shared,
                                pointee,
                            }],
                        ) if elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Shared,
                                    pointee: Box::new(elem.clone()),
                                } => {}
                        (
                            CoreCallOp::SliceAsMutPtr { elem },
                            [Ty::Ref {
                                mutability: Mutability::Mut,
                                pointee,
                            }],
                        ) if elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(elem.clone()),
                                } => {}
                        (
                            CoreCallOp::SliceFromRawParts { elem },
                            [Ty::RawPtr {
                                mutability: Mutability::Shared,
                                pointee,
                            }, len_ty],
                        ) if elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && **pointee == *elem
                            && *len_ty == usize_ty
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: Box::new(Ty::Slice {
                                        elem: Box::new(elem.clone()),
                                    }),
                                } => {}
                        (
                            CoreCallOp::SliceFromRawPartsMut { elem },
                            [Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee,
                            }, len_ty],
                        ) if elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && **pointee == *elem
                            && *len_ty == usize_ty
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(Ty::Slice {
                                        elem: Box::new(elem.clone()),
                                    }),
                                } => {}
                        (
                            CoreCallOp::SliceGetUncheckedRangeTo,
                            [Ty::Ref { mutability: in_mut, pointee }, Ty::RangeTo { elem: idx_ty }],
                        ) if **idx_ty == usize_ty
                            && matches!(&**pointee, Ty::Slice { elem: e } if matches!(&**e, Ty::Int(_)))
                            && *in_mut == Mutability::Shared
                            && matches!(&dst_ty, Ty::Ref { mutability: Mutability::Shared, pointee: dst_pt } if dst_pt == pointee) =>
                            {}
                        (
                            CoreCallOp::SliceGetUncheckedRangeFrom,
                            [
                                Ty::Ref { mutability: in_mut, pointee },
                                Ty::RangeFrom { elem: idx_ty },
                            ],
                        ) if **idx_ty == usize_ty
                            && matches!(&**pointee, Ty::Slice { elem: e } if matches!(&**e, Ty::Int(_)))
                            && *in_mut == Mutability::Shared
                            && matches!(&dst_ty, Ty::Ref { mutability: Mutability::Shared, pointee: dst_pt } if dst_pt == pointee) =>
                            {}
                        (
                            CoreCallOp::SliceGetUncheckedRange,
                            [Ty::Ref { mutability: in_mut, pointee }, Ty::Range { elem: idx_ty }],
                        ) if **idx_ty == usize_ty
                            && matches!(&**pointee, Ty::Slice { elem: e } if matches!(&**e, Ty::Int(_)))
                            && *in_mut == Mutability::Shared
                            && matches!(&dst_ty, Ty::Ref { mutability: Mutability::Shared, pointee: dst_pt } if dst_pt == pointee) =>
                            {}
                        (
                            CoreCallOp::SliceGetUncheckedIndex,
                            [Ty::Ref { mutability: in_mut, pointee }, idx_ty],
                        ) if *idx_ty == usize_ty
                            && matches!(&**pointee, Ty::Slice { elem: e } if e.is_sized_no_ref())
                            && *in_mut == Mutability::Shared
                            && matches!(
                                &**pointee,
                                Ty::Slice { elem: e }
                                    if dst_ty
                                        == Ty::Ref {
                                            mutability: Mutability::Shared,
                                            pointee: e.clone(),
                                        }
                            ) => {}
                        (
                            CoreCallOp::SliceGet { elem },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, idx_ty],
                        ) if *idx_ty == usize_ty
                            && (elem.is_sized_no_ref()
                                || elem.is_owned_data()
                                || elem.is_shared_ref_struct_or_enum())
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && dst_ty
                                == Ty::Option {
                                    elem: Box::new(Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: Box::new(elem.clone()),
                                    }),
                                } => {}
                        (CoreCallOp::SliceIterNew { elem }, [arg_ty])
                            if (elem.is_sized_no_ref()
                                || elem.is_owned_data()
                                || elem.is_shared_ref_struct_or_enum())
                                && {
                                    let slice_ref = Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: Box::new(Ty::Slice {
                                            elem: Box::new(elem.clone()),
                                        }),
                                    };
                                    matches!(
                                        &dst_ty,
                                        Ty::Struct(sty) if sty.is_transparent_wrapper_of(&slice_ref)
                                    ) && (*arg_ty == slice_ref || *arg_ty == dst_ty)
                                } => {}
                        (
                            CoreCallOp::SliceIterNext { elem },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if (elem.is_sized_no_ref()
                            || elem.is_owned_data()
                            || elem.is_shared_ref_struct_or_enum())
                            && {
                                let slice_ref = Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: Box::new(Ty::Slice {
                                        elem: Box::new(elem.clone()),
                                    }),
                                };
                                matches!(
                                    &**pointee,
                                    Ty::Struct(sty) if sty.is_transparent_wrapper_of(&slice_ref)
                                )
                            }
                            && dst_ty
                                == Ty::Option {
                                    elem: Box::new(Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: Box::new(elem.clone()),
                                    }),
                                } => {}
                        (
                            CoreCallOp::PtrAdd { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && pointee.is_sized()
                            && *count_ty == usize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrOffset { mutability, pointee }
                            | CoreCallOp::PtrWrappingOffset { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && pointee.is_sized()
                            && *count_ty == isize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrSub { mutability, pointee }
                            | CoreCallOp::PtrWrappingAdd { mutability, pointee }
                            | CoreCallOp::PtrWrappingSub { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && pointee.is_sized()
                            && *count_ty == usize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrByteOffset { mutability, pointee }
                            | CoreCallOp::PtrWrappingByteOffset { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && (pointee.is_sized()
                                || matches!(pointee, Ty::Slice { .. } | Ty::Str))
                            && *count_ty == isize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrByteAdd { mutability, pointee }
                            | CoreCallOp::PtrByteSub { mutability, pointee }
                            | CoreCallOp::PtrWrappingByteAdd { mutability, pointee }
                            | CoreCallOp::PtrWrappingByteSub { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, count_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && (pointee.is_sized()
                                || matches!(pointee, Ty::Slice { .. } | Ty::Str))
                            && *count_ty == usize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrIsNull { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && (pointee.is_supported_v2_pointee()
                                || matches!(
                                    pointee,
                                    Ty::Slice { elem } if elem.is_sized_no_ref()
                                ))
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::PtrNull { mutability, pointee },
                            [],
                        ) if pointee.is_sized()
                            && pointee.is_supported_v2_pointee()
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (
                            CoreCallOp::PtrSliceFromRawParts { mutability, elem },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }, len_ty],
                        ) if arg_mut == mutability
                            && **arg_pt == *elem
                            && elem.is_sized_no_ref()
                            && *len_ty == usize_ty
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: *mutability,
                                    pointee: Box::new(Ty::Slice {
                                        elem: Box::new(elem.clone()),
                                    }),
                                } => {}
                        (
                            CoreCallOp::PtrIsAligned { mutability, pointee },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }],
                        ) if arg_mut == mutability
                            && **arg_pt == *pointee
                            && pointee.is_sized()
                            && pointee.is_supported_v2_pointee()
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::PtrReadUnaligned { mutability, ty },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }],
                        ) if arg_mut == mutability
                            && **arg_pt == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == *ty => {}
                        (
                            CoreCallOp::PtrWriteUnaligned { ty },
                            [Ty::RawPtr { mutability: Mutability::Mut, pointee: arg_pt }, val_ty],
                        ) if **arg_pt == *ty
                            && *val_ty == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrCopyNonoverlapping { src_mutability, elem },
                            [
                                Ty::RawPtr { mutability: s_mut, pointee: s_pt },
                                Ty::RawPtr { mutability: Mutability::Mut, pointee: d_pt },
                                count_ty,
                            ],
                        ) if s_mut == src_mutability
                            && **s_pt == *elem
                            && **d_pt == *elem
                            && elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && *count_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrCopyFromNonoverlapping { elem },
                            [
                                Ty::RawPtr { mutability: Mutability::Mut, pointee: d_pt },
                                Ty::RawPtr { mutability: Mutability::Shared, pointee: s_pt },
                                count_ty,
                            ],
                        ) if **d_pt == *elem
                            && **s_pt == *elem
                            && elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && *count_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrRead { mutability, ty },
                            [Ty::RawPtr {
                                mutability: arg_mut,
                                pointee: arg_pt,
                            }],
                        ) if arg_mut == mutability
                            && **arg_pt == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == *ty => {}
                        (
                            CoreCallOp::PtrWrite { ty },
                            [Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: arg_pt,
                            }, val_ty],
                        ) if **arg_pt == *ty
                            && *val_ty == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrCopy {
                                src_mutability,
                                elem,
                            },
                            [Ty::RawPtr {
                                mutability: s_mut,
                                pointee: s_pt,
                            }, Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: d_pt,
                            }, count_ty],
                        ) if s_mut == src_mutability
                            && **s_pt == *elem
                            && **d_pt == *elem
                            && elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && *count_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrCopyFrom { elem },
                            [Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: d_pt,
                            }, Ty::RawPtr {
                                mutability: Mutability::Shared,
                                pointee: s_pt,
                            }, count_ty],
                        ) if **d_pt == *elem
                            && **s_pt == *elem
                            && elem.is_sized()
                            && elem.is_supported_v2_pointee()
                            && *count_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::PtrSwap { ty },
                            [Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: x_pt,
                            }, Ty::RawPtr {
                                mutability: Mutability::Mut,
                                pointee: y_pt,
                            }],
                        ) if **x_pt == *ty
                            && **y_pt == *ty
                            && ty.is_sized()
                            && ty.is_supported_v2_pointee()
                            && dst_ty == Ty::Unit => {}
                        // `NonNull::new_unchecked(ptr: *mut T) -> NonNull<T>`
                        // on the `*mut T` model of `NonNull<T>`, for the
                        // pointees `ptrIsNull` admits.
                        (
                            CoreCallOp::NonNullNewUnchecked { pointee },
                            [Ty::RawPtr { mutability: Mutability::Mut, pointee: arg_pt }],
                        ) if **arg_pt == *pointee
                            && (pointee.is_supported_v2_pointee()
                                || matches!(
                                    pointee,
                                    Ty::Slice { elem } if elem.is_sized_no_ref()
                                )
                                || matches!(pointee, Ty::Str))
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(pointee.clone()),
                                } => {}
                        (CoreCallOp::UsizeUncheckedSub, [l_ty, r_ty])
                            if *l_ty == usize_ty && *r_ty == usize_ty && dst_ty == usize_ty => {}
                        (
                            CoreCallOp::IntToLeBytes { int_ty }
                            | CoreCallOp::IntToBeBytes { int_ty }
                            | CoreCallOp::IntToNeBytes { int_ty },
                            [arg_ty],
                        ) if *arg_ty == Ty::Int(*int_ty)
                            && dst_ty
                                == Ty::Array {
                                    elem: Box::new(Ty::Int(IntTy {
                                        width: IntWidth::I8,
                                        signed: false,
                                    })),
                                    len: (int_ty.width.bits() / 8) as usize,
                                } => {}
                        (
                            CoreCallOp::IntFromLeBytes { int_ty }
                            | CoreCallOp::IntFromBeBytes { int_ty }
                            | CoreCallOp::IntFromNeBytes { int_ty },
                            [arg_ty],
                        ) if *arg_ty
                            == Ty::Array {
                                elem: Box::new(Ty::Int(IntTy {
                                    width: IntWidth::I8,
                                    signed: false,
                                })),
                                len: (int_ty.width.bits() / 8) as usize,
                            }
                            && dst_ty == Ty::Int(*int_ty) => {}
                        (
                            CoreCallOp::ArrayEq { elem, len },
                            [Ty::Ref { pointee: pt1, .. }, Ty::Ref { pointee: pt2, .. }],
                        ) if elem.is_array_eq_elem_supported()
                            && **pt1 == (Ty::Array { elem: Box::new(elem.clone()), len: *len })
                            && **pt2 == (Ty::Array { elem: Box::new(elem.clone()), len: *len })
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::StructuralArrayEq { elem, len },
                            [Ty::Ref { pointee: pt1, .. }, Ty::Ref { pointee: pt2, .. }],
                        ) if elem.is_structural_array_eq_elem()
                            && **pt1 == (Ty::Array { elem: Box::new(elem.clone()), len: *len })
                            && **pt2 == (Ty::Array { elem: Box::new(elem.clone()), len: *len })
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::SliceIndexRange { mutability, elem },
                            [Ty::Ref { mutability: in_mut, pointee }, Ty::Range { elem: idx_ty }],
                        ) if **idx_ty == usize_ty
                            && elem.is_sized_no_ref()
                            && (matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                                || matches!(
                                    &**pointee,
                                    Ty::Array { elem: e, .. }
                                        if **e == *elem
                                            && pointee.is_supported_v2_pointee()
                                            && pointee
                                                .v2_layout()
                                                .is_some_and(|(sz, _)| sz <= isize::MAX as usize)
                                ))
                            && *in_mut == *mutability
                            && dst_ty
                                == Ty::Ref {
                                    mutability: *mutability,
                                    pointee: Box::new(Ty::Slice { elem: Box::new(elem.clone()) }),
                                } => {}
                        (
                            CoreCallOp::SliceIndexRangeFrom { mutability, elem },
                            [
                                Ty::Ref { mutability: in_mut, pointee },
                                Ty::RangeFrom { elem: idx_ty },
                            ],
                        ) if **idx_ty == usize_ty
                            && elem.is_sized_no_ref()
                            && (matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                                || matches!(
                                    &**pointee,
                                    Ty::Array { elem: e, .. }
                                        if **e == *elem
                                            && pointee.is_supported_v2_pointee()
                                            && pointee
                                                .v2_layout()
                                                .is_some_and(|(sz, _)| sz <= isize::MAX as usize)
                                ))
                            && *in_mut == *mutability
                            && dst_ty
                                == Ty::Ref {
                                    mutability: *mutability,
                                    pointee: Box::new(Ty::Slice { elem: Box::new(elem.clone()) }),
                                } => {}
                        (CoreCallOp::SliceIsEmpty { elem }, [Ty::Ref { mutability, pointee }])
                            if (elem.is_sized_no_ref()
                                || elem.is_owned_data()
                                || (elem.is_shared_ref_struct_or_enum()
                                    && *mutability == Mutability::Shared))
                                && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                                && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::SliceSplitAt { mutability, elem },
                            [Ty::Ref { mutability: in_mut, pointee }, mid_ty],
                        ) if *mid_ty == usize_ty
                            && elem.is_sized_no_ref()
                            && matches!(&**pointee, Ty::Slice { elem: e } if **e == *elem)
                            && *in_mut == *mutability
                            && dst_ty
                                == Ty::Tuple {
                                    fields: vec![
                                        Ty::Ref {
                                            mutability: *mutability,
                                            pointee: Box::new(Ty::Slice {
                                                elem: Box::new(elem.clone()),
                                            }),
                                        },
                                        Ty::Ref {
                                            mutability: *mutability,
                                            pointee: Box::new(Ty::Slice {
                                                elem: Box::new(elem.clone()),
                                            }),
                                        },
                                    ],
                                } => {}
                        (
                            CoreCallOp::NumIsMultipleOf(ity)
                            | CoreCallOp::NumNextMultipleOf(ity)
                            | CoreCallOp::NumDivCeil(ity),
                            [l_ty, r_ty],
                        ) if !ity.signed
                            && *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(*ity)
                            && dst_ty
                                == if matches!(op, CoreCallOp::NumIsMultipleOf(_)) {
                                    Ty::Bool
                                } else {
                                    Ty::Int(*ity)
                                } => {}
                        (
                            CoreCallOp::NumCheckedAdd(ity)
                            | CoreCallOp::NumCheckedMul(ity)
                            | CoreCallOp::NumCheckedSub(ity),
                            [l_ty, r_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(*ity)
                            && dst_ty == Ty::Option { elem: Box::new(Ty::Int(*ity)) } => {}
                        (CoreCallOp::NumCheckedShl(ity), [l_ty, r_ty])
                            if *l_ty == Ty::Int(*ity)
                                && *r_ty
                                    == Ty::Int(IntTy { width: IntWidth::I32, signed: false })
                                && dst_ty == Ty::Option { elem: Box::new(Ty::Int(*ity)) } => {}
                        (
                            CoreCallOp::NumSaturatingAdd(ity)
                            | CoreCallOp::NumSaturatingSub(ity)
                            | CoreCallOp::NumSaturatingMul(ity),
                            [l_ty, r_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(*ity)
                            && dst_ty == Ty::Int(*ity) => {}
                        (
                            CoreCallOp::NumWrappingShl(ity)
                            | CoreCallOp::NumWrappingShr(ity)
                            | CoreCallOp::NumRotateLeft(ity)
                            | CoreCallOp::NumRotateRight(ity),
                            [l_ty, r_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(IntTy { width: IntWidth::I32, signed: false })
                            && dst_ty == Ty::Int(*ity) => {}
                        (
                            CoreCallOp::NumLeadingZeros(ity)
                            | CoreCallOp::NumCountOnes(ity)
                            | CoreCallOp::NumTrailingZeros(ity)
                            | CoreCallOp::NumCountZeros(ity),
                            [l_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && dst_ty == Ty::Int(IntTy { width: IntWidth::I32, signed: false }) => {
                        }
                        (
                            CoreCallOp::NumSwapBytes(ity)
                            | CoreCallOp::NumReverseBits(ity)
                            | CoreCallOp::NumToLe(ity)
                            | CoreCallOp::NumFromLe(ity)
                            | CoreCallOp::NumToBe(ity)
                            | CoreCallOp::NumFromBe(ity),
                            [l_ty],
                        ) if *l_ty == Ty::Int(*ity) && dst_ty == Ty::Int(*ity) => {}
                        (CoreCallOp::NumNextPowerOfTwo(ity), [l_ty])
                            if !ity.signed && *l_ty == Ty::Int(*ity) && dst_ty == Ty::Int(*ity) => {
                        }
                        (CoreCallOp::NumIsPowerOfTwo(ity), [l_ty])
                            if !ity.signed && *l_ty == Ty::Int(*ity) && dst_ty == Ty::Bool => {}
                        (CoreCallOp::NonZeroGet(ity), [nz_ty])
                            if *nz_ty == Ty::NonZero(*ity) && dst_ty == Ty::Int(*ity) => {}
                        (CoreCallOp::NonZeroNew(ity), [v_ty])
                            if *v_ty == Ty::Int(*ity)
                                && dst_ty.adt_option_payload() == Some(&Ty::NonZero(*ity)) => {}
                        (CoreCallOp::NonZeroNewUnchecked(ity), [v_ty])
                            if *v_ty == Ty::Int(*ity) && dst_ty == Ty::NonZero(*ity) => {}
                        (
                            CoreCallOp::NumOverflowingAdd(ity)
                            | CoreCallOp::NumOverflowingSub(ity)
                            | CoreCallOp::NumOverflowingMul(ity),
                            [l_ty, r_ty],
                        ) if *l_ty == Ty::Int(*ity)
                            && *r_ty == Ty::Int(*ity)
                            && dst_ty == Ty::OverflowPair(*ity) => {}
                        (CoreCallOp::CmpMin(ity) | CoreCallOp::CmpMax(ity), [l_ty, r_ty])
                            if (*l_ty == Ty::Int(*ity)
                                && *r_ty == Ty::Int(*ity)
                                && dst_ty == Ty::Int(*ity))
                                || (matches!(l_ty, Ty::Struct(sty) if sty.fields() == [Ty::Int(*ity)])
                                    && l_ty == r_ty
                                    && dst_ty == *l_ty) => {}
                        (CoreCallOp::CmpClamp(ity), [v_ty, lo_ty, hi_ty])
                            if *v_ty == Ty::Int(*ity)
                                && *lo_ty == Ty::Int(*ity)
                                && *hi_ty == Ty::Int(*ity)
                                && dst_ty == Ty::Int(*ity) => {}
                        // `mem::replace` of plain sized data or of owned
                        // data, such as a payload enum or an `Option` that
                        // owns `Vec`/`Box` buffers
                        // (`Trusted.MirSemantics.execMemReplace`); its
                        // operands are checked below.
                        (
                            CoreCallOp::MemReplace { ty },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, src_ty],
                        ) if (ty.is_sized_no_ref() || ty.is_owned_data())
                            && **pointee == *ty
                            && *src_ty == *ty
                            && dst_ty == *ty => {}
                        // `mem::swap` of plain sized data or of owned data
                        // (`Trusted.MirSemantics.execMemSwap`); its operands
                        // are checked below.
                        (
                            CoreCallOp::MemSwap { ty },
                            [
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: pt1,
                                },
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: pt2,
                                },
                            ],
                        ) if (ty.is_sized_no_ref() || ty.is_owned_data())
                            && **pt1 == *ty
                            && **pt2 == *ty
                            && dst_ty == Ty::Unit => {}
                        (CoreCallOp::MemSizeOf { ty }, [])
                            if ty.is_sized()
                                && ty.is_supported_v2_local()
                                && ty.v2_layout().is_some()
                                && dst_ty == usize_ty => {}
                        (CoreCallOp::MemZeroed { ty }, [])
                            if ty.is_sized()
                                && ty.is_supported_v2_local()
                                && !ty.has_heap_handle_v2()
                                && !matches!(ty, Ty::OverflowPair(_))
                                && ty.v2_layout().is_some()
                                && dst_ty == *ty => {}
                        (
                            CoreCallOp::MemSizeOfVal { pointee }
                            | CoreCallOp::MemAlignOfVal { pointee },
                            [Ty::Ref { mutability: Mutability::Shared, pointee: arg_pt }],
                        ) if **arg_pt == *pointee
                            && dst_ty == usize_ty
                            && (matches!(pointee, Ty::DynTrait { .. } | Ty::Str)
                                || matches!(
                                    pointee,
                                    Ty::Slice { elem }
                                        if elem.v2_layout().is_some()
                                            && (elem.is_sized_no_ref() || elem.is_owned_data())
                                )
                                || (pointee.is_sized()
                                    && (pointee.is_supported_v2_pointee()
                                        || pointee.is_owned_data())
                                    && pointee.v2_layout().is_some())) => {}
                        (
                            CoreCallOp::StrAsBytes,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if **pointee == Ty::Str
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: Box::new(Ty::Slice {
                                        elem: Box::new(Ty::Int(IntTy {
                                            width: IntWidth::I8,
                                            signed: false,
                                        })),
                                    }),
                                } => {}
                        (
                            CoreCallOp::FmtWriteStr,
                            [
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: fmt_pt,
                                },
                                Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: str_pt,
                                },
                            ],
                        ) if **fmt_pt == Ty::FmtFormatter
                            && **str_pt == Ty::Str
                            && dst_ty.adt_result_payloads().is_some_and(|(ok, err)| {
                                *ok == Ty::Unit
                                    && matches!(
                                        err,
                                        Ty::Struct(sty)
                                            if sty.fields().is_empty()
                                                && sty.layout().size() == 0
                                                && sty.layout().align_log2() == 0
                                    )
                            }) => {}
                        (CoreCallOp::FmtDebugCall, args_slice)
                            if !args_slice.is_empty()
                                && args_slice.iter().all(|a| {
                                    matches!(
                                        a,
                                        Ty::Ref {
                                            mutability: Mutability::Mut,
                                            pointee,
                                        } if **pointee == Ty::FmtFormatter
                                            || matches!(
                                                &**pointee,
                                                Ty::Struct(sty)
                                                    if sty.fields().is_empty()
                                                        && sty.layout().size() == 0
                                                        && sty.layout().align_log2() == 0
                                            )
                                    ) || matches!(
                                        a,
                                        Ty::Ref {
                                            mutability: Mutability::Shared,
                                            ..
                                        }
                                    )
                                })
                                && dst_ty.adt_result_payloads().is_some_and(|(ok, err)| {
                                    *ok == Ty::Unit
                                        && matches!(
                                            err,
                                            Ty::Struct(sty)
                                                if sty.fields().is_empty()
                                                    && sty.layout().size() == 0
                                                    && sty.layout().align_log2() == 0
                                        )
                                }) => {}
                        (CoreCallOp::FmtBuilderNew, args_slice)
                            if matches!(
                                args_slice.first(),
                                Some(Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee,
                                }) if **pointee == Ty::FmtFormatter
                            ) && args_slice[1..].iter().all(|a| {
                                matches!(
                                    a,
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee,
                                    } if **pointee == Ty::Str
                                )
                            }) && matches!(
                                &dst_ty,
                                Ty::Struct(sty)
                                    if sty.fields().is_empty()
                                        && sty.layout().size() == 0
                                        && sty.layout().align_log2() == 0
                            ) => {}
                        (CoreCallOp::FmtBuilderStep, args_slice)
                            if matches!(
                                args_slice.first(),
                                Some(Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee,
                                }) if matches!(
                                    &**pointee,
                                    Ty::Struct(sty)
                                        if sty.fields().is_empty()
                                            && sty.layout().size() == 0
                                            && sty.layout().align_log2() == 0
                                )
                            ) && args_slice[1..].iter().all(|a| {
                                matches!(
                                    a,
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        ..
                                    }
                                )
                            }) && args_slice.first() == Some(&dst_ty) => {}
                        (CoreCallOp::SimdSplat { ty }, [arg_ty])
                            if matches!(
                                ty,
                                Ty::Simd { elem, lanes, align_log2 }
                                    if super::simd_admitted(*elem, *lanes, *align_log2)
                                        && *arg_ty == elem.to_ty()
                            ) && dst_ty == *ty => {}
                        (
                            CoreCallOp::SimdFromArray { ty },
                            [Ty::Array { elem: arg_elem, len: arg_len }],
                        ) if matches!(
                            ty,
                            Ty::Simd { elem, lanes, align_log2 }
                                if super::simd_admitted(*elem, *lanes, *align_log2)
                                    && **arg_elem == elem.to_ty()
                                    && *arg_len == *lanes
                        ) && dst_ty == *ty => {}
                        (CoreCallOp::SimdToArray { ty }, [arg_ty])
                            if matches!(
                                ty,
                                Ty::Simd { elem, lanes, align_log2 }
                                    if super::simd_admitted(*elem, *lanes, *align_log2)
                                        && *arg_ty == *ty
                                        && dst_ty
                                            == Ty::Array {
                                                elem: Box::new(elem.to_ty()),
                                                len: *lanes,
                                            }
                            ) => {}
                        (
                            CoreCallOp::PtrCast { mutability },
                            [Ty::RawPtr { mutability: arg_mut, pointee: arg_pt }],
                        ) if arg_mut == mutability
                            && matches!(
                                &dst_ty,
                                Ty::RawPtr {
                                    mutability: dst_mut,
                                    pointee: dst_pt,
                                } if dst_mut == mutability
                                    && match (&**arg_pt, &**dst_pt) {
                                        (Ty::Slice { elem: e1 }, Ty::Slice { elem: e2 }) => {
                                            e1.is_sized() && e1 == e2
                                        }
                                        (Ty::Str, Ty::Str) => true,
                                        (Ty::Slice { elem }, d) => elem.is_sized() && d.is_sized(),
                                        (Ty::Str, d) => d.is_sized(),
                                        (s, d) => s.is_sized() && d.is_sized(),
                                    }
                            ) => {}
                        (
                            CoreCallOp::OptionIsSome { inner } | CoreCallOp::OptionIsNone { inner },
                            [Ty::Ref { pointee, .. }],
                        ) if inner.is_sized_no_ref()
                            && inner.is_option_payload_supported_v2()
                            && matches!(&**pointee, Ty::Option { elem } if **elem == *inner)
                            && dst_ty == Ty::Bool => {}
                        // An `Option<inner>` that is a payload enum
                        // (`Trusted.MirSemantics.adtOptionShapeV2`),
                        // excluding zero-sized `Option<!>` / `Option<Empty>`
                        // until `loadAdtRefVariantV2` accepts dangling ZSTs.
                        (
                            CoreCallOp::OptionIsSome { inner } | CoreCallOp::OptionIsNone { inner },
                            [Ty::Ref { pointee, .. }],
                        ) if pointee.adt_option_payload() == Some(inner)
                            && pointee.v2_layout().is_some_and(|(sz, _)| sz > 0)
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::OptionTake { inner },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if inner.is_sized_no_ref()
                            && inner.is_option_payload_supported_v2()
                            && matches!(&**pointee, Ty::Option { elem } if **elem == *inner)
                            && dst_ty == Ty::Option { elem: Box::new(inner.clone()) } => {}
                        (CoreCallOp::OptionUnwrap { inner }, [opt_ty])
                            if (*opt_ty == Ty::Option { elem: Box::new(inner.clone()) }
                                || (matches!(inner, Ty::NonZero(_))
                                    && opt_ty.adt_option_payload() == Some(inner)))
                                && dst_ty == *inner => {}
                        (CoreCallOp::OptionOkOr { ok, err }, [opt_ty, err_ty])
                            if (*opt_ty == Ty::Option { elem: Box::new(ok.clone()) }
                                || opt_ty.adt_option_payload() == Some(ok))
                                && err_ty == err
                                && dst_ty.adt_result_payloads() == Some((ok, err)) => {}
                        (CoreCallOp::OptionUnwrapOr { inner }, [opt_ty, def_ty])
                            if (*opt_ty == Ty::Option { elem: Box::new(inner.clone()) }
                                || opt_ty.adt_option_payload() == Some(inner))
                                && def_ty == inner
                                && dst_ty == *inner => {}
                        (CoreCallOp::IntFromInt { src, dst }, [arg_ty])
                            if *arg_ty == Ty::Int(*src) && dst_ty == Ty::Int(*dst) => {}
                        (CoreCallOp::IntFromBool { dst }, [arg_ty])
                            if *arg_ty == Ty::Bool && dst_ty == Ty::Int(*dst) => {}
                        (CoreCallOp::FloatAbs { width }, [arg_ty])
                            if *arg_ty == Ty::Float { width: *width }
                                && dst_ty == Ty::Float { width: *width } => {}
                        (CoreCallOp::FloatToBits { width }, [arg_ty])
                            if *arg_ty == Ty::Float { width: *width }
                                && dst_ty
                                    == Ty::Int(IntTy {
                                        width: width.bits_width(),
                                        signed: false,
                                    }) => {}
                        (CoreCallOp::FloatFromBits { width }, [arg_ty])
                            if *arg_ty
                                == Ty::Int(IntTy {
                                    width: width.bits_width(),
                                    signed: false,
                                })
                                && dst_ty == Ty::Float { width: *width } => {}
                        (
                            CoreCallOp::RefValPartialEq { ty, .. },
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt1 },
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt2 },
                            ],
                        ) if (ty.is_array_eq_elem_supported()
                            || ty.is_structural_array_eq_elem())
                            && matches!(
                                (&**pt1, &**pt2),
                                (
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: inner1,
                                    },
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: inner2,
                                    },
                                ) if **inner1 == *ty && **inner2 == *ty
                            )
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::RefSlicePartialEq { elem, .. },
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt1 },
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt2 },
                            ],
                        ) if elem.is_array_eq_elem_supported()
                            && matches!(
                                (&**pt1, &**pt2),
                                (
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: inner1,
                                    },
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: inner2,
                                    },
                                ) if matches!(&**inner1, Ty::Slice { elem: e } if **e == *elem)
                                    && matches!(&**inner2, Ty::Slice { elem: e } if **e == *elem)
                            )
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::OptionPartialEq { opt_ty, elem, .. },
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt1 },
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt2 },
                            ],
                        ) if matches!(opt_ty, Ty::AdtEnum(_))
                            && elem.is_array_eq_elem_supported()
                            && **pt1 == *opt_ty
                            && **pt2 == *opt_ty
                            && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::FloatMin { width }
                            | CoreCallOp::FloatMax { width }
                            | CoreCallOp::FloatCopysign { width },
                            [a, b],
                        ) if *a == Ty::Float { width: *width }
                            && *b == Ty::Float { width: *width }
                            && dst_ty == Ty::Float { width: *width } => {}
                        (CoreCallOp::FloatClamp { width }, [v, lo, hi])
                            if *v == Ty::Float { width: *width }
                                && *lo == Ty::Float { width: *width }
                                && *hi == Ty::Float { width: *width }
                                && dst_ty == Ty::Float { width: *width } => {}
                        (
                            CoreCallOp::FloatNextDown { width } | CoreCallOp::FloatNextUp { width },
                            [arg_ty],
                        ) if *arg_ty == Ty::Float { width: *width }
                            && dst_ty == Ty::Float { width: *width } => {}
                        (
                            CoreCallOp::PanicAbort,
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if **pointee == Ty::Str && dst_ty == Ty::Never => {}

                        // `?` (`Trusted.MirSemantics.adtResultShapeV2`,
                        // `adtResultResidualV2`, `adtOptionResidualV2`, and
                        // `adtControlFlowV2`): `branch` maps a `Result` or
                        // `Option` to `ControlFlow<residual, T>`, and
                        // `from_residual` maps the residual back, with the
                        // same error type on both sides.
                        (CoreCallOp::TryBranchResult { ok, err }, [src_ty])
                            if src_ty.adt_result_payloads() == Some((ok, err))
                                && dst_ty.adt_control_flow_payloads().is_some_and(|(c, b)| {
                                    c == ok && b.adt_result_payloads() == Some((&Ty::Never, err))
                                }) => {}
                        (CoreCallOp::TryBranchOption { inner }, [src_ty])
                            if (*src_ty == Ty::Option { elem: Box::new(inner.clone()) }
                                || src_ty.adt_option_payload() == Some(inner))
                                && dst_ty.adt_control_flow_payloads().is_some_and(|(c, b)| {
                                    c == inner && b.adt_option_payload() == Some(&Ty::Never)
                                }) => {}
                        (CoreCallOp::FromResidualResult { ok, err }, [src_ty])
                            if src_ty.adt_result_payloads() == Some((&Ty::Never, err))
                                && dst_ty.adt_result_payloads() == Some((ok, err)) => {}
                        (CoreCallOp::FromResidualOption { inner }, [src_ty])
                            if src_ty.adt_option_payload() == Some(&Ty::Never)
                                && (dst_ty == Ty::Option { elem: Box::new(inner.clone()) }
                                    || dst_ty.adt_option_payload() == Some(inner)) => {}
                        (CoreCallOp::DefaultVal { ty }, [])
                            if matches!(ty, Ty::Int(_) | Ty::Bool) && dst_ty == *ty => {}
                        (
                            CoreCallOp::RefIntPartialEq { int_ty, .. },
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt1 },
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt2 },
                            ],
                        ) if matches!(
                            (&**pt1, &**pt2),
                            (
                                Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: inner1,
                                },
                                Ty::Ref {
                                    mutability: Mutability::Shared,
                                    pointee: inner2,
                                },
                            ) if **inner1 == Ty::Int(*int_ty) && **inner2 == Ty::Int(*int_ty)
                        ) && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::RefIntOrdCmp { int_ty },
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt1 },
                                Ty::Ref { mutability: Mutability::Shared, pointee: pt2 },
                            ],
                        ) if **pt1 == Ty::Int(*int_ty)
                            && **pt2 == Ty::Int(*int_ty)
                            && dst_ty == Ty::Ordering => {}
                        (
                            CoreCallOp::UnitPartialEq { .. },
                            [Ty::Ref { pointee: pt1, .. }, Ty::Ref { pointee: pt2, .. }],
                        ) if **pt1 == Ty::Unit && **pt2 == Ty::Unit && dst_ty == Ty::Bool => {}
                        (
                            CoreCallOp::ScalarClone { ty },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if ty.is_array_eq_elem_supported()
                            && **pointee == *ty
                            && dst_ty == *ty => {}
                        (
                            CoreCallOp::RefClone { ty },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if matches!(
                            &**pointee,
                            Ty::Ref { mutability: Mutability::Shared, pointee: inner }
                                if **inner == *ty
                        ) && dst_ty == **pointee => {}
                        (CoreCallOp::UnsafeCellNew { inner }, [arg_ty])
                            if (mode == AliasingMode::TreeBorrowsV3
                                && *arg_ty == *inner
                                && is_transparent_1_wrapper(&dst_ty, inner))
                                || (mode == AliasingMode::ConcurrentV2
                                    && *arg_ty == *inner
                                    && dst_ty
                                        == Ty::UnsafeCell {
                                            inner: Box::new(inner.clone()),
                                        }) => {}
                        (
                            CoreCallOp::UnsafeCellGet { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if ((mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_1_wrapper(pointee, inner))
                            || (mode == AliasingMode::ConcurrentV2
                                && **pointee
                                    == Ty::UnsafeCell {
                                        inner: Box::new(inner.clone()),
                                    }))
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (
                            CoreCallOp::UnsafeCellRawGet { inner },
                            [Ty::RawPtr { mutability: Mutability::Shared, pointee }],
                        ) if ((mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_1_wrapper(pointee, inner))
                            || (mode == AliasingMode::ConcurrentV2
                                && **pointee
                                    == Ty::UnsafeCell {
                                        inner: Box::new(inner.clone()),
                                    }))
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (
                            CoreCallOp::UnsafeCellGetMut { inner },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if ((mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_1_wrapper(pointee, inner))
                            || (mode == AliasingMode::ConcurrentV2
                                && **pointee
                                    == Ty::UnsafeCell {
                                        inner: Box::new(inner.clone()),
                                    }))
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (CoreCallOp::UnsafeCellIntoInner { inner }, [arg_ty])
                            if ((mode == AliasingMode::TreeBorrowsV3
                                && is_transparent_1_wrapper(arg_ty, inner))
                                || (mode == AliasingMode::ConcurrentV2
                                    && *arg_ty
                                        == Ty::UnsafeCell {
                                            inner: Box::new(inner.clone()),
                                        }))
                                && dst_ty == *inner => {}
                        (CoreCallOp::AtomicNew { inner }, [arg_ty])
                            if mode == AliasingMode::ConcurrentV2
                                && inner.is_atomic_elem_v2()
                                && *arg_ty == *inner
                                && dst_ty
                                    == Ty::Atomic {
                                        inner: Box::new(inner.clone()),
                                    } => {}
                        (
                            CoreCallOp::AtomicLoad { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, ord_ty],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && ord_ty.is_atomic_ordering_enum()
                            && dst_ty == *inner => {}
                        (
                            CoreCallOp::AtomicStore { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty, ord_ty],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && *val_ty == *inner
                            && ord_ty.is_atomic_ordering_enum()
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::AtomicSwap { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty, ord_ty],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && *val_ty == *inner
                            && ord_ty.is_atomic_ordering_enum()
                            && dst_ty == *inner => {}
                        (
                            CoreCallOp::AtomicCompareExchange { inner }
                            | CoreCallOp::AtomicCompareExchangeWeak { inner },
                            [
                                Ty::Ref { mutability: Mutability::Shared, pointee },
                                cur_ty,
                                new_ty,
                                succ_ord,
                                fail_ord,
                            ],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && *cur_ty == *inner
                            && *new_ty == *inner
                            && succ_ord.is_atomic_ordering_enum()
                            && fail_ord.is_atomic_ordering_enum()
                            && dst_ty.adt_result_payloads() == Some((inner, inner)) => {}
                        (
                            CoreCallOp::AtomicFetchAdd { inner }
                            | CoreCallOp::AtomicFetchSub { inner }
                            | CoreCallOp::AtomicFetchAnd { inner }
                            | CoreCallOp::AtomicFetchOr { inner }
                            | CoreCallOp::AtomicFetchXor { inner }
                            | CoreCallOp::AtomicFetchMax { inner }
                            | CoreCallOp::AtomicFetchMin { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty, ord_ty],
                        ) if mode == AliasingMode::ConcurrentV2
                            && matches!(inner, Ty::Int(_))
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && *val_ty == *inner
                            && ord_ty.is_atomic_ordering_enum()
                            && dst_ty == *inner => {}
                        (
                            CoreCallOp::AtomicAsPtr { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (
                            CoreCallOp::AtomicGetMut { inner },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode == AliasingMode::ConcurrentV2
                            && inner.is_atomic_elem_v2()
                            && **pointee == Ty::Atomic { inner: Box::new(inner.clone()) }
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (CoreCallOp::AtomicIntoInner { inner }, [arg_ty])
                            if mode == AliasingMode::ConcurrentV2
                                && inner.is_atomic_elem_v2()
                                && *arg_ty == Ty::Atomic { inner: Box::new(inner.clone()) }
                                && dst_ty == *inner => {}
                        (CoreCallOp::AtomicFence | CoreCallOp::AtomicCompilerFence, [ord_ty])
                            if mode == AliasingMode::ConcurrentV2
                                && ord_ty.is_atomic_ordering_enum()
                                && dst_ty == Ty::Unit => {}
                        (CoreCallOp::SpinLoop, []) if dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::ResultIsOk { ok_ty, err_ty }
                            | CoreCallOp::ResultIsErr { ok_ty, err_ty },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if pointee.adt_result_payloads() == Some((ok_ty, err_ty))
                            && dst_ty == Ty::Bool => {}
                        (CoreCallOp::CellNew { inner }, [arg_ty])
                            if mode == AliasingMode::TreeBorrowsV3
                                && *arg_ty == *inner
                                && is_transparent_2_wrapper(&dst_ty, inner) => {}
                        (
                            CoreCallOp::CellAsPtr { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && dst_ty
                                == Ty::RawPtr {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (
                            CoreCallOp::CellGetMut { inner },
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && dst_ty
                                == Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: Box::new(inner.clone()),
                                } => {}
                        (CoreCallOp::CellIntoInner { inner }, [arg_ty])
                            if mode == AliasingMode::TreeBorrowsV3
                                && is_transparent_2_wrapper(arg_ty, inner)
                                && dst_ty == *inner => {}
                        (
                            CoreCallOp::CellGet { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && !inner.has_ref_v2()
                            && !inner.has_heap_handle_v2()
                            && dst_ty == *inner => {}
                        (
                            CoreCallOp::CellSet { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && *val_ty == *inner
                            && !inner.has_ref_v2()
                            && !inner.has_heap_handle_v2()
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::CellReplace { inner },
                            [Ty::Ref { mutability: Mutability::Shared, pointee }, val_ty],
                        ) if mode == AliasingMode::TreeBorrowsV3
                            && is_transparent_2_wrapper(pointee, inner)
                            && *val_ty == *inner
                            && !inner.has_ref_v2()
                            && !inner.has_heap_handle_v2()
                            && dst_ty == *inner => {}
                        (CoreCallOp::VecNew { elem }, [])
                            if elem.is_owned_data()
                                && dst_ty == Ty::Vec { elem: Box::new(elem.clone()) } => {}
                        (CoreCallOp::VecWithCapacity { elem }, [cap_ty])
                            if elem.is_owned_data()
                                && *cap_ty == usize_ty
                                && dst_ty == Ty::Vec { elem: Box::new(elem.clone()) } => {}
                        (CoreCallOp::VecLen, [Ty::Ref { pointee, .. }])
                            if matches!(&**pointee, Ty::Vec { .. }) && dst_ty == usize_ty => {}
                        (
                            CoreCallOp::VecPush,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, val_ty],
                        ) if matches!(&**pointee, Ty::Vec { elem } if **elem == *val_ty)
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::VecResize,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, len_ty, val_ty],
                        ) if matches!(&**pointee, Ty::Vec { elem } if **elem == *val_ty)
                            && *len_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (
                            CoreCallOp::VecExtendFromSlice,
                            [
                                Ty::Ref { mutability: Mutability::Mut, pointee },
                                Ty::Ref { pointee: slice_pt, .. },
                            ],
                        ) if matches!(
                            (&**pointee, &**slice_pt),
                            (Ty::Vec { elem: ve }, Ty::Slice { elem: se }) if ve == se
                        ) && dst_ty == Ty::Unit => {}
                        (CoreCallOp::VecIndex, [Ty::Ref { pointee, .. }, idx_ty])
                            if *idx_ty == usize_ty
                                && matches!(
                                    (&**pointee, &dst_ty),
                                    (
                                        Ty::Vec { elem },
                                        Ty::Ref {
                                            mutability: Mutability::Shared,
                                            pointee: dpt,
                                        }
                                    ) if elem == dpt
                                ) => {}
                        (
                            CoreCallOp::VecIndexMut,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, idx_ty],
                        ) if *idx_ty == usize_ty
                            && matches!(
                                (&**pointee, &dst_ty),
                                (
                                    Ty::Vec { elem },
                                    Ty::Ref {
                                        mutability: Mutability::Mut,
                                        pointee: dpt,
                                    }
                                ) if elem == dpt
                            ) => {}
                        (CoreCallOp::VecDeref, [Ty::Ref { pointee, .. }])
                            if matches!(
                                (&**pointee, &dst_ty),
                                (
                                    Ty::Vec { elem },
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: dpt,
                                    }
                                ) if matches!(&**dpt, Ty::Slice { elem: se } if se == elem)
                            ) => {}
                        (
                            CoreCallOp::VecDerefMut,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if matches!(
                            (&**pointee, &dst_ty),
                            (
                                Ty::Vec { elem },
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: dpt,
                                }
                            ) if matches!(&**dpt, Ty::Slice { elem: se } if se == elem)
                        ) => {}
                        (
                            CoreCallOp::VecReserve,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }, add_ty],
                        ) if matches!(&**pointee, Ty::Vec { .. })
                            && *add_ty == usize_ty
                            && dst_ty == Ty::Unit => {}
                        (CoreCallOp::BoxFromVec, [Ty::Vec { elem }])
                            if matches!(
                                &dst_ty,
                                Ty::Box { pointee }
                                    if matches!(&**pointee, Ty::Slice { elem: se } if se == elem)
                            ) => {}
                        (CoreCallOp::BoxDeref, [Ty::Ref { pointee, .. }])
                            if matches!(
                                (&**pointee, &dst_ty),
                                (
                                    Ty::Box { pointee: inner },
                                    Ty::Ref {
                                        mutability: Mutability::Shared,
                                        pointee: dpt,
                                    }
                                ) if inner == dpt
                            ) => {}
                        (
                            CoreCallOp::BoxDerefMut,
                            [Ty::Ref { mutability: Mutability::Mut, pointee }],
                        ) if matches!(
                            (&**pointee, &dst_ty),
                            (
                                Ty::Box { pointee: inner },
                                Ty::Ref {
                                    mutability: Mutability::Mut,
                                    pointee: dpt,
                                }
                            ) if inner == dpt
                        ) => {}
                        (CoreCallOp::BoxClone, [Ty::Ref { pointee, .. }])
                            if matches!(&**pointee, Ty::Box { .. }) && **pointee == dst_ty => {}
                        (CoreCallOp::BoxNew { pointee }, [val_ty])
                            if *val_ty == *pointee
                                && pointee.is_owned_data()
                                && dst_ty == Ty::Box { pointee: Box::new(pointee.clone()) } => {}
                        (
                            CoreCallOp::PartialEqNe { ty },
                            [Ty::Ref { pointee: pt1, .. }, Ty::Ref { pointee: pt2, .. }],
                        ) if ty.is_array_eq_elem_supported()
                            && **pt1 == *ty
                            && **pt2 == *ty
                            && dst_ty == Ty::Bool => {}
                        (CoreCallOp::ManuallyDropNew { ty }, [arg_ty])
                            if *arg_ty == *ty
                                && matches!(
                                    &dst_ty,
                                    Ty::Struct(sty) if sty.is_transparent_wrapper_of(ty)
                                ) => {}
                        (CoreCallOp::ManuallyDropIntoInner { ty }, [Ty::Struct(sty)])
                            if sty.is_transparent_wrapper_of(ty) && dst_ty == *ty => {}
                        (
                            CoreCallOp::ManuallyDropDeref { mutability, ty },
                            [Ty::Ref {
                                mutability: arg_mut,
                                pointee,
                            }],
                        ) if *arg_mut == *mutability
                            && ty.is_owned_data()
                            && matches!(
                                &**pointee,
                                Ty::Struct(sty) if sty.is_transparent_wrapper_of(ty)
                            )
                            && matches!(
                                &dst_ty,
                                Ty::Ref {
                                    mutability: dst_mut,
                                    pointee: dst_pt,
                                } if *dst_mut == *mutability && **dst_pt == *ty
                            ) => {}
                        _ => {
                            return Err(format!(
                                "invalid CoreCall {op:?} arguments {arg_tys:?} -> {dst_ty:?}"
                            ));
                        }
                    }
                    // `mem::replace`, `Option::take`, and the raw-pointer/slice
                    // `CoreCallOp`s enforce `moveDefinitelyDisjoint` via
                    // `Trusted.MirSemantics.coreCallOperandsAdmittedV2`: moved
                    // operands must be unprojected and pairwise disjoint from
                    // each other and from `dst`. `mem::replace` and
                    // `Option::take` also require unprojected copy operands,
                    // and `mem::replace` on heap-owning types requires a moved
                    // or constant source so no buffer gets two owners. Lean's
                    // `coreCallOperandsAdmittedV2` further rejects indirect
                    // destinations and in-place moved indirect arguments at
                    // runtime.
                    match op {
                        CoreCallOp::MemReplace { ty } => {
                            check_move_disjoint(args, dst.local)?;
                            if ty.has_heap_handle_v2()
                                && !matches!(
                                    args.get(1),
                                    Some(Operand::Move { .. } | Operand::Constant { .. })
                                )
                            {
                                return Err(format!(
                                    "mem::replace of {ty:?}, which owns heap buffers, \
                                     requires a moved or constant source operand"
                                ));
                            }
                        }
                        CoreCallOp::MemSwap { .. }
                        | CoreCallOp::OptionTake { .. }
                        | CoreCallOp::SliceIterNext { .. } => {
                            check_move_disjoint(args, dst.local)?
                        }
                        CoreCallOp::ManuallyDropNew { ty }
                        | CoreCallOp::ManuallyDropIntoInner { ty } => {
                            if ty.has_heap_handle_v2()
                                && !matches!(
                                    args.first(),
                                    Some(
                                        Operand::Move { .. }
                                            | Operand::MovePlace { .. }
                                            | Operand::Constant { .. }
                                    )
                                )
                            {
                                return Err(format!(
                                    "ManuallyDrop op on {ty:?}, which owns heap buffers, \
                                     requires a moved or constant operand"
                                ));
                            }
                        }
                        CoreCallOp::PtrIsNull { .. }
                        | CoreCallOp::PtrNull { .. }
                        | CoreCallOp::PtrSliceFromRawParts { .. }
                        | CoreCallOp::PtrIsAligned { .. }
                        | CoreCallOp::PtrReadUnaligned { .. }
                        | CoreCallOp::PtrWriteUnaligned { .. }
                        | CoreCallOp::PtrRead { .. }
                        | CoreCallOp::PtrWrite { .. }
                        | CoreCallOp::PtrCopy { .. }
                        | CoreCallOp::PtrCopyFrom { .. }
                        | CoreCallOp::PtrSwap { .. }
                        | CoreCallOp::PtrCopyNonoverlapping { .. }
                        | CoreCallOp::PtrCopyFromNonoverlapping { .. }
                        | CoreCallOp::NonNullNewUnchecked { .. }
                        | CoreCallOp::PtrCast { .. }
                        | CoreCallOp::SliceAsPtr { .. }
                        | CoreCallOp::SliceAsMutPtr { .. }
                        | CoreCallOp::SliceFromRawParts { .. }
                        | CoreCallOp::SliceFromRawPartsMut { .. } => {
                            check_move_definitely_disjoint(args, dst.local)?;
                        }
                        CoreCallOp::PtrOffset { .. }
                        | CoreCallOp::PtrSub { .. }
                        | CoreCallOp::PtrWrappingOffset { .. }
                        | CoreCallOp::PtrWrappingAdd { .. }
                        | CoreCallOp::PtrWrappingSub { .. }
                        | CoreCallOp::PtrByteOffset { .. }
                        | CoreCallOp::PtrByteAdd { .. }
                        | CoreCallOp::PtrByteSub { .. }
                        | CoreCallOp::PtrWrappingByteOffset { .. }
                        | CoreCallOp::PtrWrappingByteAdd { .. }
                        | CoreCallOp::PtrWrappingByteSub { .. } => {
                            check_move_definitely_disjoint(args, dst.local)?;
                        }
                        _ => {}
                    }
                    let is_diverging_panic = matches!(op, CoreCallOp::PanicAbort);
                    match (is_diverging_panic, target) {
                        (true, None) => {}
                        (false, Some(target_block)) => {
                            check_normal_edge(block.cleanup, *target_block)?;
                        }
                        (true, Some(_)) => {
                            return Err(format!(
                                "diverging panic CoreCall {op:?} must not have a return target"
                            ));
                        }
                        (false, None) => {
                            return Err(format!(
                                "returning CoreCall {op:?} must have a return target"
                            ));
                        }
                    }
                    check_unwind(*unwind)?;
                }
                Terminator::Call { args, dst, target, unwind, .. }
                | Terminator::CallNe { args, dst, target, unwind, .. } => {
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    let dst_ty = check_local(&local_tys, *dst, "call destination")?;
                    check_move_disjoint(args, *dst)?;
                    if let Terminator::CallNe { .. } = &block.terminator {
                        // The provided `ne` compares two `&Self` of one
                        // admitted crate-local type and returns `bool`.
                        let comparable = match arg_tys.as_slice() {
                            [Ty::Ref { pointee: l, .. }, Ty::Ref { pointee: r, .. }] => {
                                l == r
                                    && matches!(
                                        &**l,
                                        Ty::Enum(_)
                                            | Ty::Struct(_)
                                            | Ty::AdtEnum(_)
                                            | Ty::RecAdt { .. }
                                    )
                            }
                            _ => false,
                        };
                        if !comparable || *dst_ty != Ty::Bool || target.is_none() {
                            return Err(format!(
                                "invalid PartialEq::ne call {arg_tys:?} -> {dst_ty:?}"
                            ));
                        }
                    }
                    if let Some(target_block) = target {
                        check_normal_edge(block.cleanup, *target_block)?;
                    }
                    check_unwind(*unwind)?;
                }
                Terminator::VtableCall { trait_id, args, dst, target, unwind, .. } => {
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    check_local(&local_tys, *dst, "vtable call destination")?;
                    check_move_disjoint(args, *dst)?;
                    let Some(Ty::Ref { pointee, .. }) = arg_tys.first() else {
                        return Err(format!(
                            "VtableCall receiver must be &dyn Trait, got {:?}",
                            arg_tys.first()
                        ));
                    };
                    if **pointee != (Ty::DynTrait { trait_id: *trait_id }) {
                        return Err(format!(
                            "VtableCall trait_id {trait_id} disagrees with receiver {pointee:?}"
                        ));
                    }
                    let Some(target_block) = target else {
                        return Err(
                            "diverging VtableCall without return target is unsupported".into(),
                        );
                    };
                    check_normal_edge(block.cleanup, *target_block)?;
                    check_unwind(*unwind)?;
                }
                Terminator::OsSync { eff, args, dst, target, unwind } => {
                    if mode != AliasingMode::ConcurrentV2 {
                        return Err(format!(
                            "OsSync {eff:?} requires AliasingMode::ConcurrentV2, got {mode:?}"
                        ));
                    }
                    if !dst.projection.is_empty() {
                        return Err("OsSync destination must be an unprojected local".into());
                    }
                    let dst_ty = check_local(&local_tys, dst.local, "OS sync destination")?.clone();
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    if arg_tys != eff.arg_tys() || dst_ty != Ty::Bool {
                        return Err(format!(
                            "invalid OsSync {eff:?} arguments {arg_tys:?} -> {dst_ty:?}"
                        ));
                    }
                    check_move_definitely_disjoint(args, dst.local)?;
                    let Some(target_block) = target else {
                        return Err(format!(
                            "diverging OsSync {eff:?} without return target is unsupported"
                        ));
                    };
                    check_normal_edge(block.cleanup, *target_block)?;
                    check_unwind(*unwind)?;
                }
                Terminator::CallIndirect { abi, func, args, dst, target, unwind } => {
                    if matches!(abi, AbiKind::C { unwind: true } | AbiKind::System { unwind: true })
                    {
                        return Err(format!(
                            "CallIndirect with unwinding foreign ABI ({abi:?}) is unsupported"
                        ));
                    }
                    let func_ty = check_operand(&local_tys, func)?;
                    if !matches!(func_ty, Ty::FnPtr { .. }) {
                        return Err(format!(
                            "CallIndirect callee must have FnPtr type, got {func_ty:?}"
                        ));
                    }
                    for op in args {
                        check_operand(&local_tys, op)?;
                    }
                    check_local(&local_tys, *dst, "indirect call destination")?;
                    let mut all_ops = Vec::with_capacity(1 + args.len());
                    all_ops.push(func.clone());
                    all_ops.extend(args.iter().cloned());
                    check_move_disjoint(&all_ops, *dst)?;
                    let Some(target_block) = target else {
                        return Err(
                            "diverging CallIndirect without return target is unsupported".into(),
                        );
                    };
                    check_normal_edge(block.cleanup, *target_block)?;
                    check_unwind(*unwind)?;
                }
                Terminator::CallVia { via, args, dst, target, unwind, .. } => {
                    let arg_tys = args
                        .iter()
                        .map(|op| check_operand(&local_tys, op))
                        .collect::<Result<Vec<_>, _>>()?;
                    let dst_ty = check_local(&local_tys, *dst, "call destination")?;
                    check_move_disjoint(args, *dst)?;
                    match via {
                        // `<&A as PartialEq<&A>>::{eq, ne}` compares two
                        // `&&A` of one admitted crate-local type and returns
                        // `bool`.
                        CallVia::RefPartialEq { .. } => {
                            let shared_ref_pointee = |t: &Ty| match t {
                                Ty::Ref { mutability: Mutability::Shared, pointee } => {
                                    match &**pointee {
                                        Ty::Ref { mutability: Mutability::Shared, pointee } => {
                                            Some((**pointee).clone())
                                        }
                                        _ => None,
                                    }
                                }
                                _ => None,
                            };
                            let comparable = match arg_tys.as_slice() {
                                [l, r] => match (shared_ref_pointee(l), shared_ref_pointee(r)) {
                                    (Some(l), Some(r)) => {
                                        l == r
                                            && matches!(
                                                l,
                                                Ty::Enum(_)
                                                    | Ty::Struct(_)
                                                    | Ty::AdtEnum(_)
                                                    | Ty::RecAdt { .. }
                                            )
                                    }
                                    _ => false,
                                },
                                _ => false,
                            };
                            if !comparable || *dst_ty != Ty::Bool || target.is_none() {
                                return Err(format!(
                                    "invalid reference PartialEq call {arg_tys:?} -> {dst_ty:?}"
                                ));
                            }
                        }
                        // `PartialOrd::{lt, le, gt, ge}` compares two `&A`
                        // of one admitted crate-local type and returns
                        // `bool`.
                        CallVia::PartialOrd { .. } => {
                            let comparable = match arg_tys.as_slice() {
                                [
                                    Ty::Ref { mutability: Mutability::Shared, pointee: l },
                                    Ty::Ref { mutability: Mutability::Shared, pointee: r },
                                ] => {
                                    l == r
                                        && matches!(
                                            **l,
                                            Ty::Enum(_)
                                                | Ty::Struct(_)
                                                | Ty::AdtEnum(_)
                                                | Ty::RecAdt { .. }
                                        )
                                }
                                _ => false,
                            };
                            if !comparable || *dst_ty != Ty::Bool || target.is_none() {
                                return Err(format!(
                                    "invalid PartialOrd comparison call {arg_tys:?} -> {dst_ty:?}"
                                ));
                            }
                        }
                        // `Box::clone` takes `&Box<T>` and returns `Box<T>`.
                        CallVia::BoxClone { pointee } => {
                            let boxed = Ty::Box { pointee: Box::new(pointee.clone()) };
                            let self_ty = Ty::Ref {
                                mutability: Mutability::Shared,
                                pointee: Box::new(boxed.clone()),
                            };
                            if arg_tys != [self_ty] || *dst_ty != boxed || target.is_none() {
                                return Err(format!(
                                    "invalid Box::clone call {arg_tys:?} -> {dst_ty:?}"
                                ));
                            }
                        }
                        CallVia::OptionClone { opt_ty, inner } => {
                            let self_ty = Ty::Ref {
                                mutability: Mutability::Shared,
                                pointee: Box::new(opt_ty.clone()),
                            };
                            if opt_ty.adt_option_payload() != Some(inner)
                                || arg_tys != [self_ty]
                                || dst_ty != opt_ty
                                || target.is_none()
                            {
                                return Err(format!(
                                    "invalid Option::clone call {arg_tys:?} -> {dst_ty:?}"
                                ));
                            }
                        }
                        CallVia::OptionPartialEq { opt_ty, inner, .. } => {
                            let self_ty = Ty::Ref {
                                mutability: Mutability::Shared,
                                pointee: Box::new(opt_ty.clone()),
                            };
                            if opt_ty.adt_option_payload() != Some(inner)
                                || arg_tys != [self_ty.clone(), self_ty]
                                || *dst_ty != Ty::Bool
                                || target.is_none()
                            {
                                return Err(format!(
                                    "invalid Option::PartialEq call {arg_tys:?} -> {dst_ty:?}"
                                ));
                            }
                        }
                    }
                    if let Some(target_block) = target {
                        check_normal_edge(block.cleanup, *target_block)?;
                    }
                    check_unwind(*unwind)?;
                }
                Terminator::SysrootCall { op, args, dst, target, unwind } => {
                    if args.len() != 2 {
                        return Err(format!(
                            "sysroot numeric call expects 2 arguments, got {}",
                            args.len()
                        ));
                    }
                    let expected_ty = Ty::Int(op.ty);
                    for (idx, arg) in args.iter().enumerate() {
                        let arg_ty = check_operand(&local_tys, arg)?;
                        if arg_ty != expected_ty {
                            return Err(format!(
                                "sysroot numeric call argument {idx} type {arg_ty:?} \
                                 disagrees with {expected_ty:?}"
                            ));
                        }
                    }
                    let dst_ty = check_local(&local_tys, *dst, "sysroot call destination")?;
                    if *dst_ty != expected_ty {
                        return Err(format!(
                            "sysroot numeric call destination type {dst_ty:?} \
                             disagrees with {expected_ty:?}"
                        ));
                    }
                    check_move_disjoint(args, *dst)?;
                    if let Some(target_block) = target {
                        check_normal_edge(block.cleanup, *target_block)?;
                    }
                    check_unwind(*unwind)?;
                }
                Terminator::Drop { place, target, unwind } => {
                    // `Trusted.MirSemantics.evalTerminatorV2` executes a
                    // `Drop` of an unprojected local; of `*r` or `*r` followed
                    // by field and (constant) index projections with
                    // `r: &mut T` (the drop half of `*r = new`,
                    // `(*r).f = new`, and `(*r).f[i] = new`): through the
                    // handle readers for a `Vec` or `Box` pointee and
                    // `dropDerefPlaceV2` otherwise, which requires a supported
                    // leaf type with drop glue; of a field `t.i` of a tuple
                    // local, moved out as by `Operand.move`; and of field and
                    // (constant) index projections of a local (`s.f[i]`),
                    // dropped in its stack allocation (`dropLocalPlaceV2`).
                    // It faults on every other place.
                    let base = check_local(&local_tys, place.local, "drop")?;
                    match place.projection.as_slice() {
                        [] => {}
                        [PlaceElem::Deref]
                            if matches!(
                                base,
                                Ty::Ref { mutability: Mutability::Mut, pointee }
                                    if matches!(**pointee, Ty::Vec { .. } | Ty::Box { .. })
                            ) => {}
                        [PlaceElem::Deref, rest @ ..]
                            if rest.iter().all(|e| {
                                matches!(
                                    e,
                                    PlaceElem::Field { .. }
                                        | PlaceElem::Index { .. }
                                        | PlaceElem::ConstantIndex { .. }
                                )
                            }) =>
                        {
                            if !matches!(
                                base,
                                Ty::Ref { mutability: Mutability::Mut, pointee }
                                    if pointee.is_sized()
                            ) {
                                return Err(format!(
                                    "Drop through a dereference of {base:?} is unsupported; \
                                     only `&mut T` with a sized `T` is admitted"
                                ));
                            }
                            let leaf = check_place(&local_tys, place, "drop", false, true, true)?;
                            if !leaf.is_supported_v2_local() || !leaf.needs_drop_v2() {
                                return Err(format!(
                                    "Drop through a dereference to {leaf:?} is unsupported; \
                                     the dropped type must be a supported local type \
                                     with drop glue"
                                ));
                            }
                        }
                        rest if rest.iter().all(|e| {
                            matches!(
                                e,
                                PlaceElem::Field { .. }
                                    | PlaceElem::Index { .. }
                                    | PlaceElem::ConstantIndex { .. }
                                    | PlaceElem::Downcast { .. }
                            )
                        }) =>
                        {
                            // A field chain of a tuple held directly in its
                            // slot (fields and variants only) is moved out
                            // (`moveTuplePathV2` when nested) and its glue run;
                            // every other such place is dropped in the local's
                            // stack allocation (`dropLocalPlaceV2`), which
                            // needs a layout. A variant field (`(l.f as V).i`)
                            // has its glue run in place.
                            let tuple_path = matches!(base, Ty::Tuple { .. })
                                && matches!(rest.first(), Some(PlaceElem::Field { .. }))
                                && rest.iter().all(|e| {
                                    matches!(
                                        e,
                                        PlaceElem::Field { .. } | PlaceElem::Downcast { .. }
                                    )
                                })
                                && (rest.len() == 1
                                    || rest[1..]
                                        .iter()
                                        .any(|e| matches!(e, PlaceElem::Downcast { .. })));
                            if !tuple_path && base.v2_layout().is_none() {
                                return Err(format!(
                                    "Drop of a projection of {base:?} is unsupported; \
                                     the local must have a Profile v2 layout"
                                ));
                            }
                            let leaf =
                                check_place(&local_tys, place, "drop", false, false, !tuple_path)?;
                            if !leaf.is_supported_v2_local() || !leaf.needs_drop_v2() {
                                return Err(format!(
                                    "Drop of a projection of type {leaf:?} is unsupported; \
                                     the dropped type must be a supported local type \
                                     with drop glue"
                                ));
                            }
                        }
                        _ => {
                            return Err("Drop place must be an unprojected local, a local \
                                        or a dereference of `&mut T` followed by field \
                                        and index projections"
                                .into());
                        }
                    }
                    check_normal_edge(block.cleanup, *target)?;
                    check_unwind(*unwind)?;
                }
                Terminator::Ret => {
                    if block.cleanup {
                        return Err("Return terminator in cleanup block is unsupported".into());
                    }
                }
                Terminator::UnwindResume => {
                    if !block.cleanup {
                        return Err(
                            "UnwindResume terminator outside cleanup block is unsupported".into(),
                        );
                    }
                }
                Terminator::Unreachable | Terminator::Unsupported => {}
            }
        }
        Ok(Self {
            arg_count,
            is_unsafe,
            local_tys,
            blocks,
            identity,
            is_external: false,
            abi,
            vtables,
            callees,
            aliasing_mode: mode,
            tb_local_facts: Vec::new(),
            tb_struct_field_facts: Vec::new(),
        })
    }

    pub fn with_tb_local_facts(
        mut self,
        facts: Vec<(usize, TbLocalFacts)>,
    ) -> Result<Self, String> {
        if facts.is_empty() {
            self.tb_local_facts = facts;
            return Ok(self);
        }
        if self.aliasing_mode != AliasingMode::TreeBorrowsV3 {
            return Err(
                "TbProgramMeta local facts are only valid under AliasingMode::TreeBorrowsV3"
                    .into(),
            );
        }
        let mut seen = BTreeSet::new();
        for (lid, _) in &facts {
            if *lid >= self.local_tys.len() {
                return Err(format!(
                    "TbLocalFacts local index _{lid} out of bounds for {} locals",
                    self.local_tys.len()
                ));
            }
            if !seen.insert(*lid) {
                return Err(format!("duplicate TbLocalFacts entry for local _{lid}"));
            }
        }
        self.tb_local_facts = facts;
        Ok(self)
    }

    pub fn tb_local_facts(&self) -> &[(usize, TbLocalFacts)] {
        &self.tb_local_facts
    }

    pub fn with_tb_struct_field_facts(
        mut self,
        facts: Vec<((u32, usize), TbLocalFacts)>,
    ) -> Result<Self, String> {
        if facts.is_empty() {
            self.tb_struct_field_facts = facts;
            return Ok(self);
        }
        if self.aliasing_mode != AliasingMode::TreeBorrowsV3 {
            return Err(
                "TbProgramMeta struct field facts are only valid under AliasingMode::TreeBorrowsV3"
                    .into(),
            );
        }
        let mut seen = BTreeSet::new();
        for (key, _) in &facts {
            if !seen.insert(*key) {
                return Err(format!("duplicate TbLocalFacts entry for struct field {key:?}"));
            }
        }
        self.tb_struct_field_facts = facts;
        Ok(self)
    }

    pub fn tb_struct_field_facts(&self) -> &[((u32, usize), TbLocalFacts)] {
        &self.tb_struct_field_facts
    }

    pub fn arg_count(&self) -> usize {
        self.arg_count
    }

    pub fn is_unsafe(&self) -> bool {
        self.is_unsafe
    }

    pub fn is_external(&self) -> bool {
        self.is_external
    }

    pub const fn abi(&self) -> AbiKind {
        self.abi
    }

    pub fn vtables(&self) -> &[VTableDesc] {
        &self.vtables
    }

    pub fn local_tys(&self) -> &[Ty] {
        &self.local_tys
    }

    pub fn blocks(&self) -> &[Block] {
        &self.blocks
    }

    pub fn identity(&self) -> &str {
        &self.identity
    }

    /// Whether this body requires Profile v2 execution rules
    /// (`mir_profile_version = 2`).
    #[cfg(test)]
    pub fn uses_profile_v2(&self) -> bool {
        self.profile_v2_trigger().is_some()
    }

    /// The first construct in this body that requires Profile v2 execution
    /// rules, described for diagnostics, or `None` if the body stays in
    /// Profile v1.
    ///
    /// [`super::Program::try_new_with_options_and_vtables`] names this
    /// construct when it refuses a Profile v1 call, so users can find which
    /// body selected Profile v2.
    pub fn profile_v2_trigger(&self) -> Option<String> {
        if self.is_external {
            return Some("external stub declaration".into());
        }
        if !self.vtables.is_empty() {
            return Some("body carries trait-object vtable descriptors".into());
        }
        let v2_local = self.local_tys.iter().enumerate().find(|(_, ty)| ty.is_profile_v2());
        if let Some((idx, ty)) = v2_local {
            return Some(format!("local _{idx} has Profile v2 type {ty:?}"));
        }
        for (bb, block) in self.blocks.iter().enumerate() {
            if block.cleanup {
                return Some(format!("bb{bb}: cleanup block"));
            }
            for (idx, stmt) in block.statements.iter().enumerate() {
                match stmt {
                    Statement::AssignPlace { .. } => {
                        return Some(format!("bb{bb}[{idx}]: assignment to a projected place"));
                    }
                    // Profile v1 faults on a projected `PlaceMention`.
                    Statement::PlaceMentionPlace { .. } => {
                        return Some(format!("bb{bb}[{idx}]: projected `PlaceMention`"));
                    }
                    // Profile v1 faults on statement intrinsics.
                    Statement::IntrinsicAssume { .. } => {
                        return Some(format!("bb{bb}[{idx}]: `Intrinsic::Assume`"));
                    }
                    Statement::IntrinsicCopyNonoverlapping { .. } => {
                        return Some(format!("bb{bb}[{idx}]: `Intrinsic::CopyNonOverlapping`"));
                    }
                    Statement::SetDiscriminant { .. } => {
                        return Some(format!("bb{bb}[{idx}]: `SetDiscriminant`"));
                    }
                    Statement::Assign { value, .. } => match value {
                        Rvalue::Use { operand, .. } => {
                            if operand.is_profile_v2() {
                                return Some(format!("bb{bb}[{idx}]: `Use` of {operand:?}"));
                            }
                        }
                        Rvalue::Binary { op, left, right } => {
                            if *op == BinOp::Offset || left.is_profile_v2() || right.is_profile_v2()
                            {
                                return Some(format!(
                                    "bb{bb}[{idx}]: binary `{op:?}` of {left:?}, {right:?}"
                                ));
                            }
                        }
                        Rvalue::Unary { op, operand } => {
                            if *op == UnOp::PtrMetadata || operand.is_profile_v2() {
                                return Some(format!(
                                    "bb{bb}[{idx}]: unary `{op:?}` of {operand:?}"
                                ));
                            }
                        }
                        Rvalue::Cast { cast_kind, operand, ty } => {
                            if *cast_kind != CastKind::IntToInt
                                || operand.is_profile_v2()
                                || ty.is_profile_v2()
                            {
                                return Some(format!(
                                    "bb{bb}[{idx}]: `{cast_kind:?}` cast of {operand:?} to {ty:?}"
                                ));
                            }
                        }
                        Rvalue::Discriminant { place } => {
                            if !place.projection.is_empty() {
                                return Some(format!(
                                    "bb{bb}[{idx}]: `Discriminant` of projected {place:?}"
                                ));
                            }
                        }
                        Rvalue::UseRetag { .. }
                        | Rvalue::Ref { .. }
                        | Rvalue::AddressOf { .. }
                        | Rvalue::FakeAddressOf { .. }
                        | Rvalue::AggregateTuple { .. }
                        | Rvalue::AggregateArray { .. }
                        | Rvalue::AggregateStruct { .. }
                        | Rvalue::AggregateUnion { .. }
                        | Rvalue::AggregateRawPtr { .. }
                        | Rvalue::ReifyFnPtr { .. }
                        | Rvalue::Repeat { .. }
                        | Rvalue::AggregateRangeTo { .. }
                        | Rvalue::AggregateRangeFrom { .. }
                        | Rvalue::AggregateRange { .. }
                        | Rvalue::AggregateOption { .. }
                        | Rvalue::AggregateAdtEnum { .. }
                        | Rvalue::AggregateOrdering { .. } => {
                            return Some(format!("bb{bb}[{idx}]: rvalue {value:?}"));
                        }
                    },
                    Statement::StorageLive { .. }
                    | Statement::StorageDead { .. }
                    | Statement::PlaceMention { .. }
                    | Statement::Nop => {}
                }
            }
            match &block.terminator {
                Terminator::SwitchInt { operand, .. } => {
                    if operand.is_profile_v2() {
                        return Some(format!("bb{bb} terminator: `SwitchInt` on {operand:?}"));
                    }
                }
                // Profile v1 `evalTerminator` already models `Assert` for
                // primitive conditions with `lean-miri` correspondence
                // (`CanaryD17AssertPanicAbortClaim`); route to Profile v2 only
                // when `cond` requires Profile v2 or `msg` is an optional
                // arithmetic overflow assert outside Profile v1's domain.
                Terminator::Assert { cond, msg, unwind, .. } => {
                    if matches!(unwind, UnwindAction::Cleanup { .. })
                        || cond.is_profile_v2()
                        || !matches!(
                            msg,
                            AssertKind::DivByZero
                                | AssertKind::RemByZero
                                | AssertKind::Overflow { op: BinOp::Div | BinOp::Rem }
                                | AssertKind::BoundsCheck
                                | AssertKind::MisalignedPtrDeref
                                | AssertKind::NullPtrDeref
                        )
                    {
                        return Some(format!(
                            "bb{bb} terminator: `Assert` ({msg:?}, {unwind:?}) on {cond:?}"
                        ));
                    }
                }
                Terminator::CoreCall { op, .. } => {
                    return Some(format!("bb{bb} terminator: core call {op:?}"));
                }
                Terminator::CallNe { eq_callee, .. } => {
                    return Some(format!(
                        "bb{bb} terminator: `PartialEq::ne` via body {eq_callee}"
                    ));
                }
                Terminator::CallVia { via, callee, .. } => {
                    return Some(format!("bb{bb} terminator: `{via:?}` via body {callee}"));
                }
                Terminator::VtableCall { trait_id, slot_idx, .. } => {
                    return Some(format!(
                        "bb{bb} terminator: virtual call on trait {trait_id} slot {slot_idx}"
                    ));
                }
                Terminator::CallIndirect { .. } => {
                    return Some(format!("bb{bb} terminator: indirect fn-pointer call"));
                }
                Terminator::OsSync { eff, .. } => {
                    return Some(format!("bb{bb} terminator: OS sync {eff:?}"));
                }
                Terminator::Drop { place, .. } => {
                    return Some(format!("bb{bb} terminator: `Drop` of {place:?}"));
                }
                Terminator::UnwindResume => {
                    return Some(format!("bb{bb} terminator: `UnwindResume`"));
                }
                // Intra-crate calls and `core::num` sysroot calls are admitted
                // in both profiles unless they carry a cleanup unwind edge. A
                // `Call` whose callee is an `unsafe fn` selects Profile v2 in
                // `Program::try_new_with_options_mode_and_vtables`, where the
                // callee body executes and call-site safety preconditions are
                // discharged.
                Terminator::Call { unwind, .. } | Terminator::SysrootCall { unwind, .. } => {
                    if matches!(unwind, UnwindAction::Cleanup { .. }) {
                        return Some(format!(
                            "bb{bb} terminator: call with `UnwindAction::Cleanup`"
                        ));
                    }
                }
                Terminator::Goto { .. }
                | Terminator::Ret
                | Terminator::Unreachable
                | Terminator::Unsupported => {}
            }
        }
        None
    }

    pub fn callees(&self) -> &BTreeSet<String> {
        &self.callees
    }

    /// Deterministic AST-node weight used for sharding budgets, counting local
    /// types, basic blocks, and exact `_root_.String.ofList` and
    /// `_root_.Char.ofNat` identity chunk nodes matching `lean.rs`.
    pub fn ast_nodes(&self) -> usize {
        self.identity_ast_nodes()
            + self.local_tys.iter().map(Ty::ast_nodes).sum::<usize>()
            + self.blocks.iter().map(Block::ast_nodes).sum::<usize>()
            + self.vtables.iter().map(VTableDesc::ast_nodes).sum::<usize>()
    }

    pub(super) fn identity_ast_nodes(&self) -> usize {
        let id_chars = self.identity.chars().count();
        if id_chars == 0 {
            return 1;
        }
        // Matches `lean::identity_at`: 16-char `_root_.String.ofList` chunks
        // joined by `Trusted.MirAst.stringAppend`, with one
        // `(_root_.Char.ofNat n)` term per Unicode scalar character.
        let chunks = id_chars.div_ceil(16);
        1 + (2 * chunks - 1) + 2 * id_chars
    }

    /// Record every nominal [`super::EnumTy::id`] referenced anywhere in this
    /// body.
    ///
    /// Exhaustive matching guarantees that any future statement, rvalue,
    /// operand, or terminator variant carrying a [`Ty`] must update this
    /// traversal so emitted enum keys cannot bypass collision checks.
    pub fn collect_enum_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_ty(&mut |ty| ty.collect_enum_ids(out));
    }

    /// Record every nominal [`super::types::StructLayout::id`] referenced
    /// anywhere in this body.
    pub fn collect_struct_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_ty(&mut |ty| ty.collect_struct_ids(out));
    }

    /// Collect every synthetic (non-local) struct in this body.
    pub fn collect_synthetic_structs(&self, out: &mut Vec<StructTy>) {
        self.for_each_ty(&mut |ty| ty.collect_synthetic_structs(out));
    }

    pub fn collect_synthetic_unions(&self, out: &mut Vec<super::UnionTy>) {
        self.for_each_ty(&mut |ty| ty.collect_synthetic_unions(out));
    }

    /// Collect every non-nominal keyed enum in this body
    /// ([`Ty::collect_keyed_enums`]).
    pub fn collect_keyed_enums(&self, out: &mut Vec<KeyedEnum>) {
        self.for_each_ty(&mut |ty| ty.collect_keyed_enums(out));
    }

    /// Record every `trait_id` referenced by any `DynTrait`, `DynMetadata`, or
    /// `Terminator::VtableCall` in this body, mirroring
    /// `Trusted.MirSemantics.bodyDynTraitIdsAdmittedV2`.
    pub fn collect_dyn_trait_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_ty(&mut |ty| ty.collect_dyn_trait_ids(out));
        for block in &self.blocks {
            if let Terminator::VtableCall { trait_id, .. } = &block.terminator {
                out.insert(*trait_id);
            }
        }
    }

    /// Visit every type written in this body: local types, projection field
    /// types, constant types, and the types carried by rvalues and core calls.
    pub(super) fn for_each_ty(&self, f: &mut dyn FnMut(&Ty)) {
        for vt in &self.vtables {
            f(&vt.concrete_ty);
        }
        for ty in &self.local_tys {
            f(ty);
        }
        for block in &self.blocks {
            for stmt in &block.statements {
                let (place_opt, value_opt) = match stmt {
                    Statement::Assign { value, .. } => (None, Some(value)),
                    Statement::AssignPlace { place, value } => (Some(place), Some(value)),
                    Statement::PlaceMentionPlace { place }
                    | Statement::SetDiscriminant { place, .. } => (Some(place), None),
                    Statement::IntrinsicAssume { cond } => {
                        cond.for_each_ty(f);
                        (None, None)
                    }
                    Statement::IntrinsicCopyNonoverlapping {
                        elem,
                        src,
                        dst,
                        count,
                    } => {
                        f(elem);
                        src.for_each_ty(f);
                        dst.for_each_ty(f);
                        count.for_each_ty(f);
                        (None, None)
                    }
                    Statement::StorageLive { .. }
                    | Statement::StorageDead { .. }
                    | Statement::PlaceMention { .. }
                    | Statement::Nop => (None, None),
                };
                if let Some(p) = place_opt {
                    p.for_each_ty(f);
                }
                if let Some(value) = value_opt {
                    match value {
                        Rvalue::Use { operand, .. }
                        | Rvalue::UseRetag { operand }
                        | Rvalue::Unary { operand, .. } => operand.for_each_ty(f),
                        Rvalue::Binary { left, right, .. } => {
                            left.for_each_ty(f);
                            right.for_each_ty(f);
                        }
                        Rvalue::Cast { operand, ty, .. } => {
                            operand.for_each_ty(f);
                            f(ty);
                        }
                        Rvalue::Ref { place, .. }
                        | Rvalue::AddressOf { place, .. }
                        | Rvalue::FakeAddressOf { place }
                        | Rvalue::Discriminant { place } => place.for_each_ty(f),
                        Rvalue::AggregateTuple { fields } => {
                            for op in fields {
                                op.for_each_ty(f);
                            }
                        }
                        Rvalue::AggregateArray { elem_ty: ty, elems: ops }
                        | Rvalue::AggregateStruct { ty, fields: ops }
                        | Rvalue::AggregateAdtEnum { ty, fields: ops, .. } => {
                            f(ty);
                            for op in ops {
                                op.for_each_ty(f);
                            }
                        }
                        Rvalue::AggregateUnion { union_ty, val, .. } => {
                            f(union_ty);
                            val.for_each_ty(f);
                        }
                        Rvalue::AggregateRawPtr { pointee_ty, data_ptr, meta, .. } => {
                            f(pointee_ty);
                            data_ptr.for_each_ty(f);
                            meta.for_each_ty(f);
                        }
                        Rvalue::ReifyFnPtr { operand, ty, .. } => {
                            f(ty);
                            operand.for_each_ty(f);
                        }
                        Rvalue::Repeat { operand, elem_ty, .. }
                        | Rvalue::AggregateRangeTo { elem_ty, end: operand }
                        | Rvalue::AggregateRangeFrom { elem_ty, start: operand } => {
                            f(elem_ty);
                            operand.for_each_ty(f);
                        }
                        Rvalue::AggregateRange { elem_ty, start, end } => {
                            f(elem_ty);
                            start.for_each_ty(f);
                            end.for_each_ty(f);
                        }
                        Rvalue::AggregateOption { inner_ty, payload, .. } => {
                            f(inner_ty);
                            if let Some(op) = payload {
                                op.for_each_ty(f);
                            }
                        }
                        Rvalue::AggregateOrdering { .. } => {}
                    }
                }
            }
            match &block.terminator {
                Terminator::SwitchInt { operand, .. } => operand.for_each_ty(f),
                Terminator::Assert { cond, .. } => cond.for_each_ty(f),
                Terminator::CoreCall { op, args, dst, .. } => {
                    match op {
                        CoreCallOp::PtrAdd { pointee: ty, .. }
                        | CoreCallOp::PtrOffset { pointee: ty, .. }
                        | CoreCallOp::PtrSub { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingOffset { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingAdd { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingSub { pointee: ty, .. }
                        | CoreCallOp::PtrByteOffset { pointee: ty, .. }
                        | CoreCallOp::PtrByteAdd { pointee: ty, .. }
                        | CoreCallOp::PtrByteSub { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingByteOffset { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingByteAdd { pointee: ty, .. }
                        | CoreCallOp::PtrWrappingByteSub { pointee: ty, .. }
                        | CoreCallOp::PtrIsNull { pointee: ty, .. }
                        | CoreCallOp::PtrNull { pointee: ty, .. }
                        | CoreCallOp::PtrSliceFromRawParts { elem: ty, .. }
                        | CoreCallOp::PtrIsAligned { pointee: ty, .. }
                        | CoreCallOp::PtrReadUnaligned { ty, .. }
                        | CoreCallOp::PtrWriteUnaligned { ty }
                        | CoreCallOp::PtrCopyNonoverlapping { elem: ty, .. }
                        | CoreCallOp::PtrCopyFromNonoverlapping { elem: ty }
                        | CoreCallOp::PtrRead { ty, .. }
                        | CoreCallOp::PtrWrite { ty }
                        | CoreCallOp::PtrCopy { elem: ty, .. }
                        | CoreCallOp::PtrCopyFrom { elem: ty }
                        | CoreCallOp::PtrSwap { ty }
                        | CoreCallOp::NonNullNewUnchecked { pointee: ty }
                        | CoreCallOp::MemReplace { ty }
                        | CoreCallOp::MemSwap { ty }
                        | CoreCallOp::ManuallyDropNew { ty }
                        | CoreCallOp::ManuallyDropIntoInner { ty }
                        | CoreCallOp::ManuallyDropDeref { ty, .. }
                        | CoreCallOp::DefaultVal { ty }
                        | CoreCallOp::MemSizeOf { ty }
                        | CoreCallOp::MemZeroed { ty }
                        | CoreCallOp::SimdSplat { ty }
                        | CoreCallOp::SimdFromArray { ty }
                        | CoreCallOp::SimdToArray { ty }
                        | CoreCallOp::MemSizeOfVal { pointee: ty }
                        | CoreCallOp::MemAlignOfVal { pointee: ty }
                        | CoreCallOp::BoxNew { pointee: ty }
                        | CoreCallOp::ArrayEq { elem: ty, .. }
                        | CoreCallOp::StructuralArrayEq { elem: ty, .. }
                        | CoreCallOp::SliceGet { elem: ty }
                        | CoreCallOp::SliceIterNew { elem: ty }
                        | CoreCallOp::SliceIterNext { elem: ty }
                        | CoreCallOp::SliceIndexRange { elem: ty, .. }
                        | CoreCallOp::SliceIndexRangeFrom { elem: ty, .. }
                        | CoreCallOp::SliceIsEmpty { elem: ty }
                        | CoreCallOp::SliceSplitAt { elem: ty, .. }
                        | CoreCallOp::SliceAsPtr { elem: ty }
                        | CoreCallOp::SliceAsMutPtr { elem: ty }
                        | CoreCallOp::SliceFromRawParts { elem: ty }
                        | CoreCallOp::SliceFromRawPartsMut { elem: ty }
                        | CoreCallOp::OptionIsSome { inner: ty }
                        | CoreCallOp::OptionIsNone { inner: ty }
                        | CoreCallOp::OptionTake { inner: ty }
                        | CoreCallOp::OptionUnwrap { inner: ty }
                        | CoreCallOp::OptionUnwrapOr { inner: ty }
                        | CoreCallOp::RefValPartialEq { ty, .. }
                        | CoreCallOp::RefSlicePartialEq { elem: ty, .. }
                        | CoreCallOp::OptionPartialEq { opt_ty: ty, .. }
                        | CoreCallOp::TryBranchOption { inner: ty }
                        | CoreCallOp::FromResidualOption { inner: ty }
                        | CoreCallOp::VecNew { elem: ty }
                        | CoreCallOp::VecWithCapacity { elem: ty }
                        | CoreCallOp::PartialEqNe { ty }
                        | CoreCallOp::ScalarClone { ty }
                        | CoreCallOp::RefClone { ty }
                        | CoreCallOp::UnsafeCellNew { inner: ty }
                        | CoreCallOp::UnsafeCellGet { inner: ty }
                        | CoreCallOp::UnsafeCellRawGet { inner: ty }
                        | CoreCallOp::UnsafeCellGetMut { inner: ty }
                        | CoreCallOp::UnsafeCellIntoInner { inner: ty }
                        | CoreCallOp::AtomicNew { inner: ty }
                        | CoreCallOp::AtomicLoad { inner: ty }
                        | CoreCallOp::AtomicStore { inner: ty }
                        | CoreCallOp::AtomicSwap { inner: ty }
                        | CoreCallOp::AtomicCompareExchange { inner: ty }
                        | CoreCallOp::AtomicCompareExchangeWeak { inner: ty }
                        | CoreCallOp::AtomicFetchAdd { inner: ty }
                        | CoreCallOp::AtomicFetchSub { inner: ty }
                        | CoreCallOp::AtomicFetchAnd { inner: ty }
                        | CoreCallOp::AtomicFetchOr { inner: ty }
                        | CoreCallOp::AtomicFetchXor { inner: ty }
                        | CoreCallOp::AtomicFetchMax { inner: ty }
                        | CoreCallOp::AtomicFetchMin { inner: ty }
                        | CoreCallOp::AtomicAsPtr { inner: ty }
                        | CoreCallOp::AtomicGetMut { inner: ty }
                        | CoreCallOp::AtomicIntoInner { inner: ty }
                        | CoreCallOp::CellNew { inner: ty }
                        | CoreCallOp::CellAsPtr { inner: ty }
                        | CoreCallOp::CellGet { inner: ty }
                        | CoreCallOp::CellSet { inner: ty }
                        | CoreCallOp::CellReplace { inner: ty }
                        | CoreCallOp::CellGetMut { inner: ty }
                        | CoreCallOp::CellIntoInner { inner: ty } => f(ty),
                        CoreCallOp::OptionOkOr { ok, err }
                        | CoreCallOp::TryBranchResult { ok, err }
                        | CoreCallOp::FromResidualResult { ok, err }
                        | CoreCallOp::ResultIsOk { ok_ty: ok, err_ty: err }
                        | CoreCallOp::ResultIsErr { ok_ty: ok, err_ty: err } => {
                            f(ok);
                            f(err);
                        }
                        CoreCallOp::SliceLen
                        | CoreCallOp::SliceGetUncheckedRangeTo
                        | CoreCallOp::SliceGetUncheckedRangeFrom
                        | CoreCallOp::SliceGetUncheckedRange
                        | CoreCallOp::SliceGetUncheckedIndex
                        | CoreCallOp::NumIsMultipleOf(_)
                        | CoreCallOp::NumNextMultipleOf(_)
                        | CoreCallOp::NumDivCeil(_)
                        | CoreCallOp::NumCheckedAdd(_)
                        | CoreCallOp::NumCheckedMul(_)
                        | CoreCallOp::NumCheckedSub(_)
                        | CoreCallOp::NumCheckedShl(_)
                        | CoreCallOp::NumSaturatingAdd(_)
                        | CoreCallOp::NumSaturatingSub(_)
                        | CoreCallOp::NumSaturatingMul(_)
                        | CoreCallOp::NumWrappingShl(_)
                        | CoreCallOp::NumWrappingShr(_)
                        | CoreCallOp::NumRotateLeft(_)
                        | CoreCallOp::NumRotateRight(_)
                        | CoreCallOp::NumLeadingZeros(_)
                        | CoreCallOp::NumCountOnes(_)
                        | CoreCallOp::NumTrailingZeros(_)
                        | CoreCallOp::NumCountZeros(_)
                        | CoreCallOp::NumSwapBytes(_)
                        | CoreCallOp::NumReverseBits(_)
                        | CoreCallOp::NumToLe(_)
                        | CoreCallOp::NumFromLe(_)
                        | CoreCallOp::NumToBe(_)
                        | CoreCallOp::NumFromBe(_)
                        | CoreCallOp::NumNextPowerOfTwo(_)
                        | CoreCallOp::NumIsPowerOfTwo(_)
                        | CoreCallOp::NonZeroGet(_)
                        | CoreCallOp::NonZeroNew(_)
                        | CoreCallOp::NonZeroNewUnchecked(_)
                        | CoreCallOp::NumOverflowingAdd(_)
                        | CoreCallOp::NumOverflowingSub(_)
                        | CoreCallOp::NumOverflowingMul(_)
                        | CoreCallOp::CmpMin(_)
                        | CoreCallOp::CmpMax(_)
                        | CoreCallOp::CmpClamp(_)
                        | CoreCallOp::UsizeUncheckedSub
                        | CoreCallOp::IntToLeBytes { .. }
                        | CoreCallOp::IntFromLeBytes { .. }
                        | CoreCallOp::IntToBeBytes { .. }
                        | CoreCallOp::IntFromBeBytes { .. }
                        | CoreCallOp::IntToNeBytes { .. }
                        | CoreCallOp::IntFromNeBytes { .. }
                        | CoreCallOp::StrAsBytes
                        | CoreCallOp::FmtWriteStr
                        | CoreCallOp::FmtDebugCall
                        | CoreCallOp::FmtBuilderNew
                        | CoreCallOp::FmtBuilderStep
                        | CoreCallOp::PtrCast { .. }
                        | CoreCallOp::VecLen
                        | CoreCallOp::VecPush
                        | CoreCallOp::VecResize
                        | CoreCallOp::VecExtendFromSlice
                        | CoreCallOp::VecIndex
                        | CoreCallOp::VecIndexMut
                        | CoreCallOp::VecDeref
                        | CoreCallOp::VecDerefMut
                        | CoreCallOp::VecReserve
                        | CoreCallOp::BoxFromVec
                        | CoreCallOp::BoxDeref
                        | CoreCallOp::BoxDerefMut
                        | CoreCallOp::BoxClone
                        | CoreCallOp::PanicAbort
                        | CoreCallOp::IntFromInt { .. }
                        | CoreCallOp::IntFromBool { .. }
                        | CoreCallOp::FloatAbs { .. }
                        | CoreCallOp::FloatToBits { .. }
                        | CoreCallOp::FloatFromBits { .. }
                        | CoreCallOp::FloatMin { .. }
                        | CoreCallOp::FloatMax { .. }
                        | CoreCallOp::FloatClamp { .. }
                        | CoreCallOp::FloatNextDown { .. }
                        | CoreCallOp::FloatNextUp { .. }
                        | CoreCallOp::FloatCopysign { .. }
                        | CoreCallOp::RefIntPartialEq { .. }
                        | CoreCallOp::RefIntOrdCmp { .. }
                        | CoreCallOp::UnitPartialEq { .. }
                        | CoreCallOp::AtomicFence
                        | CoreCallOp::AtomicCompilerFence
                        | CoreCallOp::SpinLoop => {}
                    }
                    for a in args {
                        a.for_each_ty(f);
                    }
                    dst.for_each_ty(f);
                }
                Terminator::OsSync { args, dst, .. } => {
                    for a in args {
                        a.for_each_ty(f);
                    }
                    dst.for_each_ty(f);
                }
                Terminator::Call { args, .. }
                | Terminator::CallNe { args, .. }
                | Terminator::SysrootCall { args, .. }
                | Terminator::VtableCall { args, .. } => {
                    for a in args {
                        a.for_each_ty(f);
                    }
                }
                Terminator::CallIndirect { func, args, .. } => {
                    func.for_each_ty(f);
                    for a in args {
                        a.for_each_ty(f);
                    }
                }
                Terminator::CallVia { via, args, .. } => {
                    match via {
                        CallVia::RefPartialEq { .. } | CallVia::PartialOrd { .. } => {}
                        CallVia::BoxClone { pointee } => f(pointee),
                        CallVia::OptionClone { opt_ty, inner }
                        | CallVia::OptionPartialEq { opt_ty, inner, .. } => {
                            f(opt_ty);
                            f(inner);
                        }
                    }
                    for a in args {
                        a.for_each_ty(f);
                    }
                }
                Terminator::Drop { place, .. } => place.for_each_ty(f),
                Terminator::Goto { .. }
                | Terminator::Ret
                | Terminator::Unreachable
                | Terminator::UnwindResume
                | Terminator::Unsupported => {}
            }
        }
    }
}
