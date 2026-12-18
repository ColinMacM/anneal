// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Instance-argument parity tripwire and duplicate-identity check.
//!
//! Cross-checks an instantiated generic family body (`bodyOf_f a`) against
//! concrete monomorphized lowering modulo only two ratified normalizations:
//! `.useRetag -> .use` at retag-free types (`dst_ty.is_retag_noop()`) and
//! `Terminator::Drop { place, target, .. } -> Terminator::Goto { block }` at
//! drop-glue-free types (`!place_ty(local_tys, place)?.needs_drop_v2()`).
//! All other terminators—including `needs_drop_v2() == true` drops,
//! `CoreCallOp::MemSizeOf { ty }` with its exact type argument, and
//! `UnwindAction`—are compared structurally without rewriting.
//!
//! Any residual structural difference, non-retag-free `.useRetag` mismatch,
//! `needs_drop_v2() == true` `Drop` mismatch, terminator/`UnwindAction`/
//! `MemSizeOf` type mismatch, or duplicate `instName` across a family's closed
//! instantiations fails closed. `Rvalue::Use` retag semantics, `ty::Instance`
//! resolution, `core::mem::size_of`, and `!needs_drop` `Drop` elision match
//! pinned `rust-lang/rust` (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1365
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L502
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/mod.rs#L373-L932
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/remove_unneeded_drops.rs#L16-L33

use std::collections::{BTreeMap, BTreeSet};

use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::LocalDefId;

use super::{
    ir::{FamilyBody, FamilyGenArgs},
    lower::{
        check_args_not_shadowing_external_crate, check_local_def_not_shadowing_external_crate,
        check_nominal_ids_unique, check_unique_local_callable_path, collect_local_nominal_ids,
    },
};
use crate::{
    capture::{finalize_session_ctfe_audit, verify_session_crate_admission},
    extract::extract_instantiated_body,
    ir,
    mir_shared::{canonical_def_path, instance_path},
    tripwires,
};

/// Extract the concrete monomorphized [`ir::Body`] for a resolved
/// `ty::Instance<'tcx>` after running the crate-level admission guards,
/// resolving any crate-local callees through `callee_def_ids`.
pub fn extract_concrete_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: ty::Instance<'tcx>,
    callee_def_ids: &dyn Fn(&str) -> Option<usize>,
) -> Result<ir::Body, String> {
    let admission = verify_session_crate_admission(tcx)?;
    let ty::InstanceKind::Item(def_id) = instance.def else {
        return Err(format!(
            "unsupported non-item monomorphic instance kind in parity extraction: {:?}",
            instance.def
        ));
    };
    let local_def = def_id.as_local().ok_or_else(|| {
        format!(
            "non-local concrete instance `{}` is unsupported in parity extraction",
            instance_path(tcx, instance)
        )
    })?;
    let path = canonical_def_path(tcx, def_id);
    check_local_def_not_shadowing_external_crate(tcx, local_def, "concrete instance")?;
    check_unique_local_callable_path(tcx, local_def, &path)?;
    check_args_not_shadowing_external_crate(
        tcx,
        instance.args,
        &format!("concrete instance `{path}`"),
    )?;
    let verified_inst = crate::mono::resolve_concrete_instance(tcx, def_id, instance.args, &path)?;
    if verified_inst != instance {
        return Err(format!(
            "instance `{}` resolved to a different monomorphic instance `{}`",
            instance_path(tcx, instance),
            instance_path(tcx, verified_inst)
        ));
    }
    check_args_not_shadowing_external_crate(
        tcx,
        verified_inst.args,
        &format!("concrete instance `{path}`"),
    )?;
    let resolved = crate::mono::instantiate_resolved(tcx, verified_inst)?;
    let inst_path = instance_path(tcx, verified_inst);
    tripwires::check_mir_body(&admission.as_crate_facts(), &inst_path, &resolved.body)?;
    let (extracted, _) = extract_instantiated_body(
        tcx,
        &resolved,
        crate::capture::FeaturePolicy::Normal(&[]),
        false,
    )?;
    let mut body_indices: BTreeMap<u32, usize> = BTreeMap::new();
    let mut seen_callee_identities: BTreeMap<String, LocalDefId> = BTreeMap::new();
    let mut seen_body_indices: BTreeMap<usize, String> = BTreeMap::new();
    for &callee in extracted.local_callees() {
        if body_indices.contains_key(&callee.local_def_index.as_u32()) {
            continue;
        }
        let callee_path = canonical_def_path(tcx, callee.to_def_id());
        check_local_def_not_shadowing_external_crate(tcx, callee, "concrete local callee")?;
        check_unique_local_callable_path(tcx, callee, &callee_path)?;
        let identity = format!("rust-path-v1::{callee_path}");
        if let Some(prev_callee) = seen_callee_identities.insert(identity.clone(), callee)
            && prev_callee != callee
        {
            return Err(format!(
                "ambiguous concrete local callee identity `{identity}` shared by distinct \
                 definitions {prev_callee:?} and {callee:?}"
            ));
        }
        let body_idx = callee_def_ids(&identity).ok_or_else(|| {
            format!("missing DefId mapping for concrete local callee `{identity}`")
        })?;
        if let Some(prev_ident) = seen_body_indices.get(&body_idx)
            && prev_ident != &identity
        {
            return Err(format!(
                "distinct concrete callees `{prev_ident}` and `{identity}` mapped to the same \
                 body index {body_idx}"
            ));
        }
        seen_body_indices.insert(body_idx, identity);
        body_indices.insert(callee.local_def_index.as_u32(), body_idx);
    }
    let mut instance_body_indices: Vec<usize> = Vec::with_capacity(extracted.instances().len());
    for &inst in extracted.instances() {
        check_args_not_shadowing_external_crate(
            tcx,
            inst.args,
            &format!("concrete instance callee `{}`", instance_path(tcx, inst)),
        )?;
        let identity = format!("rust-path-v1::{}", instance_path(tcx, inst));
        let body_idx = callee_def_ids(&identity).ok_or_else(|| {
            format!("missing DefId mapping for concrete instance callee `{identity}`")
        })?;
        if let Some(prev_ident) = seen_body_indices.get(&body_idx)
            && prev_ident != &identity
        {
            return Err(format!(
                "distinct concrete callees `{prev_ident}` and `{identity}` mapped to the same \
                 body index {body_idx}"
            ));
        }
        seen_body_indices.insert(body_idx, identity);
        instance_body_indices.push(body_idx);
    }
    let (body, _) = extracted.resolve(&body_indices, &instance_body_indices)?;
    let (local_structs, local_enums) = collect_local_nominal_ids(tcx);
    let mut used_structs = BTreeSet::new();
    let mut used_enums = BTreeSet::new();
    let mut synthetics = Vec::new();
    body.collect_struct_ids(&mut used_structs);
    body.collect_enum_ids(&mut used_enums);
    body.collect_synthetic_structs(&mut synthetics);
    check_nominal_ids_unique(tcx, &local_structs, &local_enums, &used_structs, &used_enums)?;
    let local_struct_id_set: BTreeSet<u32> = local_structs.keys().copied().collect();
    let local_enum_id_set: BTreeSet<u32> = local_enums.keys().copied().collect();
    ir::check_synthetic_struct_ids(synthetics.iter(), &local_struct_id_set, &local_enum_id_set)?;
    let mut keyed_enums = Vec::new();
    body.collect_keyed_enums(&mut keyed_enums);
    let reserved: BTreeSet<u32> = local_struct_id_set
        .iter()
        .chain(&local_enum_id_set)
        .copied()
        .chain(synthetics.iter().map(|sty| sty.layout().id()))
        .collect();
    ir::check_enum_instance_ids(&keyed_enums, &reserved)?;
    finalize_session_ctfe_audit(tcx)?;
    Ok(body)
}

/// Verify `family.instantiate_concrete(args)` matches the concrete body
/// `concrete` modulo `.useRetag -> .use` at retag-free types and
/// `!needs_drop_v2()` `Drop -> Goto` elision.
pub fn check_parity(
    family: &FamilyBody,
    args: &FamilyGenArgs,
    concrete: &ir::Body,
) -> Result<(), String> {
    if args.inst_name.is_empty() {
        return Err("parity failure: GenArgs.inst_name must be non-empty".into());
    }
    let inst_body = family.instantiate_concrete(args)?;
    compare_normalized_bodies(&inst_body, concrete)
}

/// Compare two concrete `ir::Body` values modulo `.useRetag -> .use` at
/// retag-free types and `!needs_drop_v2()` `Drop -> Goto` elision (exposed
/// directly so negative canaries can test malformed lowered bodies against
/// concrete lowering).
pub fn compare_normalized_bodies(
    family_inst: &ir::Body,
    concrete: &ir::Body,
) -> Result<(), String> {
    if family_inst.identity() != concrete.identity() {
        return Err(format!(
            "parity identity mismatch: family `{}` vs concrete `{}`",
            family_inst.identity(),
            concrete.identity()
        ));
    }
    if family_inst.arg_count() != concrete.arg_count() {
        return Err(format!(
            "parity arg_count mismatch in `{}`: family {} vs concrete {}",
            concrete.identity(),
            family_inst.arg_count(),
            concrete.arg_count()
        ));
    }
    if family_inst.is_unsafe() != concrete.is_unsafe() {
        return Err(format!(
            "parity is_unsafe mismatch in `{}`: family {} vs concrete {}",
            concrete.identity(),
            family_inst.is_unsafe(),
            concrete.is_unsafe()
        ));
    }
    if family_inst.abi() != concrete.abi() {
        return Err(format!(
            "parity abi mismatch in `{}`: family {:?} vs concrete {:?}",
            concrete.identity(),
            family_inst.abi(),
            concrete.abi()
        ));
    }
    if family_inst.is_external() != concrete.is_external() {
        return Err(format!(
            "parity is_external mismatch in `{}`: family {} vs concrete {}",
            concrete.identity(),
            family_inst.is_external(),
            concrete.is_external()
        ));
    }
    if family_inst.local_tys() != concrete.local_tys() {
        return Err(format!(
            "parity local_tys mismatch in `{}`:\n  family:   {:?}\n  concrete: {:?}",
            concrete.identity(),
            family_inst.local_tys(),
            concrete.local_tys()
        ));
    }

    let fam_blocks = normalize_blocks(family_inst)?;
    let con_blocks = normalize_blocks(concrete)?;
    if fam_blocks.len() != con_blocks.len() {
        return Err(format!(
            "parity basic block count mismatch in `{}`: family {} vs concrete {}",
            concrete.identity(),
            fam_blocks.len(),
            con_blocks.len()
        ));
    }

    for (bb, (fb, cb)) in fam_blocks.iter().zip(&con_blocks).enumerate() {
        if fb.cleanup != cb.cleanup {
            return Err(format!(
                "parity cleanup flag mismatch in `{}` bb{bb}: family {} vs concrete {}",
                concrete.identity(),
                fb.cleanup,
                cb.cleanup
            ));
        }
        if fb.statements != cb.statements {
            return Err(format!(
                "parity statement mismatch in `{}` bb{bb}:\n  family:   {:?}\n  concrete: {:?}",
                concrete.identity(),
                fb.statements,
                cb.statements
            ));
        }
        if fb.terminator != cb.terminator {
            return Err(format!(
                "parity terminator mismatch in `{}` bb{bb}:\n  family:   {:?}\n  concrete: {:?}",
                concrete.identity(),
                fb.terminator,
                cb.terminator
            ));
        }
    }

    Ok(())
}

/// Fail closed if any closed instantiation in `entries` has an empty or
/// duplicate `instName`.
pub fn check_unique_inst_names(entries: &[FamilyGenArgs]) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for (idx, entry) in entries.iter().enumerate() {
        if entry.inst_name.is_empty() {
            return Err(format!("GenArgs entry {idx} has empty instName"));
        }
        if !seen.insert(entry.inst_name.as_str()) {
            return Err(format!("duplicate GenArgs.instName `{}` at entry {idx}", entry.inst_name));
        }
    }
    Ok(())
}

fn normalize_blocks(body: &ir::Body) -> Result<Vec<ir::Block>, String> {
    let local_tys = body.local_tys();
    let mut out = Vec::with_capacity(body.blocks().len());
    for blk in body.blocks() {
        let statements = blk
            .statements
            .iter()
            .map(|stmt| normalize_statement(local_tys, stmt))
            .collect::<Result<Vec<_>, _>>()?;
        let terminator = normalize_terminator(local_tys, &blk.terminator)?;
        out.push(ir::Block { statements, terminator, cleanup: blk.cleanup });
    }
    Ok(out)
}

fn normalize_terminator(
    local_tys: &[ir::Ty],
    term: &ir::Terminator,
) -> Result<ir::Terminator, String> {
    match term {
        ir::Terminator::Drop { place, target, .. }
            if !place_ty(local_tys, place)?.needs_drop_v2() =>
        {
            Ok(ir::Terminator::Goto { block: *target })
        }
        other => Ok(other.clone()),
    }
}

fn normalize_statement(
    local_tys: &[ir::Ty],
    stmt: &ir::Statement,
) -> Result<ir::Statement, String> {
    match stmt {
        ir::Statement::Assign { local, value } => {
            let dst_ty = local_tys.get(*local as usize).ok_or_else(|| {
                format!("local {local} out of bounds during parity normalization")
            })?;
            Ok(ir::Statement::Assign { local: *local, value: normalize_rvalue(dst_ty, value) })
        }
        ir::Statement::AssignPlace { place, value } => {
            let dst_ty = place_ty(local_tys, place)?;
            Ok(ir::Statement::AssignPlace {
                place: place.clone(),
                value: normalize_rvalue(&dst_ty, value),
            })
        }
        other => Ok(other.clone()),
    }
}

fn normalize_rvalue(dst_ty: &ir::Ty, rv: &ir::Rvalue) -> ir::Rvalue {
    match rv {
        ir::Rvalue::UseRetag { operand } if dst_ty.is_retag_noop() => {
            ir::Rvalue::Use { operand: operand.clone(), with_retag: false }
        }
        ir::Rvalue::Use { operand, with_retag: true } if dst_ty.is_retag_noop() => {
            ir::Rvalue::Use { operand: operand.clone(), with_retag: false }
        }
        other => other.clone(),
    }
}

fn place_ty(local_tys: &[ir::Ty], place: &ir::Place) -> Result<ir::Ty, String> {
    let mut cur = local_tys
        .get(place.local as usize)
        .cloned()
        .ok_or_else(|| format!("local {} out of bounds", place.local))?;
    for elem in &place.projection {
        cur = match elem {
            ir::PlaceElem::Deref => match cur {
                ir::Ty::Ref { pointee, .. }
                | ir::Ty::RawPtr { pointee, .. }
                | ir::Ty::Box { pointee } => *pointee,
                other => return Err(format!("cannot deref `{other:?}`")),
            },
            ir::PlaceElem::Field { ty, .. } => ty.clone(),
            ir::PlaceElem::ConstantIndex { .. } | ir::PlaceElem::Index { .. } => match cur {
                ir::Ty::Array { elem, .. } | ir::Ty::Slice { elem } => *elem,
                other => return Err(format!("cannot index `{other:?}`")),
            },
            ir::PlaceElem::Downcast { .. } => {
                return Err("downcast place projection unsupported in parity normalization".into());
            }
            #[allow(unreachable_patterns)]
            other => {
                return Err(format!(
                    "unsupported place projection `{other:?}` in parity normalization"
                ));
            }
        };
    }
    Ok(cur)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn u32_ty() -> ir::Ty {
        ir::Ty::Int(ir::IntTy { width: ir::IntWidth::I32, signed: false })
    }

    fn mk_body(local_tys: Vec<ir::Ty>, blocks: Vec<ir::Block>) -> ir::Body {
        ir::Body::try_new(1, false, local_tys, blocks, "rust-path-v1::parity_test".to_owned())
            .expect("valid test ir::Body")
    }

    #[test]
    fn parity_preserves_ratified_normalizations_and_strict_op_checks() {
        // 1. Retag-free `.useRetag -> .use` and `!needs_drop_v2()`
        //    `Drop -> Goto` normalizations remain admitted.
        let fam_norm = mk_body(
            vec![u32_ty(), u32_ty()],
            vec![
                ir::Block {
                    statements: vec![ir::Statement::Assign {
                        local: 0,
                        value: ir::Rvalue::Use {
                            operand: ir::Operand::Copy { local: 1 },
                            with_retag: true,
                        },
                    }],
                    terminator: ir::Terminator::Drop {
                        place: ir::Place { local: 1, projection: Vec::new() },
                        target: 1,
                        unwind: ir::UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                ir::Block { statements: Vec::new(), terminator: ir::Terminator::Ret, cleanup: false },
            ],
        );
        let con_norm = mk_body(
            vec![u32_ty(), u32_ty()],
            vec![
                ir::Block {
                    statements: vec![ir::Statement::Assign {
                        local: 0,
                        value: ir::Rvalue::Use {
                            operand: ir::Operand::Copy { local: 1 },
                            with_retag: false,
                        },
                    }],
                    terminator: ir::Terminator::Goto { block: 1 },
                    cleanup: false,
                },
                ir::Block { statements: Vec::new(), terminator: ir::Terminator::Ret, cleanup: false },
            ],
        );
        compare_normalized_bodies(&fam_norm, &con_norm)
            .expect("ratified retag-free and no-drop normalizations must pass parity");

        // 2. Any concrete MIR op mismatch (e.g. `BinOp::Add` vs `BinOp::Sub`)
        //    must still fail closed.
        let fam_add = mk_body(
            vec![u32_ty(), u32_ty()],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Binary {
                        op: ir::BinOp::Add,
                        left: ir::Operand::Copy { local: 1 },
                        right: ir::Operand::Copy { local: 1 },
                    },
                }],
                terminator: ir::Terminator::Ret,
                cleanup: false,
            }],
        );
        let con_sub = mk_body(
            vec![u32_ty(), u32_ty()],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Binary {
                        op: ir::BinOp::Sub,
                        left: ir::Operand::Copy { local: 1 },
                        right: ir::Operand::Copy { local: 1 },
                    },
                }],
                terminator: ir::Terminator::Ret,
                cleanup: false,
            }],
        );
        let op_err = compare_normalized_bodies(&fam_add, &con_sub)
            .expect_err("mismatched BinOp must fail parity");
        assert!(op_err.contains("parity statement mismatch"), "unexpected error: {op_err}");

        // 3. Non-retag-free `.useRetag` vs `.use` on `&mut u32` must fail
        //    closed.
        let mut_ref_u32 =
            ir::Ty::Ref { mutability: ir::Mutability::Mut, pointee: Box::new(u32_ty()) };
        let fam_retag = mk_body(
            vec![mut_ref_u32.clone(), mut_ref_u32.clone()],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::UseRetag { operand: ir::Operand::Move { local: 1 } },
                }],
                terminator: ir::Terminator::Ret,
                cleanup: false,
            }],
        );
        let con_no_retag = mk_body(
            vec![mut_ref_u32.clone(), mut_ref_u32],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Move { local: 1 },
                        with_retag: false,
                    },
                }],
                terminator: ir::Terminator::Ret,
                cleanup: false,
            }],
        );
        let retag_err = compare_normalized_bodies(&fam_retag, &con_no_retag)
            .expect_err("non-retag-free .useRetag mismatch must fail parity");
        assert!(retag_err.contains("parity statement mismatch"), "unexpected error: {retag_err}");

        // 4. `needs_drop_v2() == true` `Drop` vs `Goto` on `Box<u32>` must
        //    fail closed.
        let box_u32 = ir::Ty::Box { pointee: Box::new(u32_ty()) };
        let fam_drop = mk_body(
            vec![ir::Ty::Unit, box_u32.clone()],
            vec![
                ir::Block {
                    statements: Vec::new(),
                    terminator: ir::Terminator::Drop {
                        place: ir::Place { local: 1, projection: Vec::new() },
                        target: 1,
                        unwind: ir::UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                ir::Block { statements: Vec::new(), terminator: ir::Terminator::Ret, cleanup: false },
            ],
        );
        let con_goto = mk_body(
            vec![ir::Ty::Unit, box_u32],
            vec![
                ir::Block { statements: Vec::new(), terminator: ir::Terminator::Goto { block: 1 }, cleanup: false },
                ir::Block { statements: Vec::new(), terminator: ir::Terminator::Ret, cleanup: false },
            ],
        );
        let drop_err = compare_normalized_bodies(&fam_drop, &con_goto)
            .expect_err("needs_drop_v2() Drop vs Goto mismatch must fail parity");
        assert!(drop_err.contains("parity terminator mismatch"), "unexpected error: {drop_err}");

        // 5. Unsupported place projection (`Downcast`) in `place_ty` must
        //    fail closed.
        let downcast_err = place_ty(
            &[u32_ty()],
            &ir::Place { local: 0, projection: vec![ir::PlaceElem::Downcast { variant_idx: 0 }] },
        )
        .expect_err("Downcast projection must fail closed in parity normalization");
        assert!(
            downcast_err.contains("downcast place projection unsupported"),
            "unexpected error: {downcast_err}"
        );
    }
}
