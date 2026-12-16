// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Call-target, intra-crate call-graph, and `core`/`alloc` contract walker for
//! `anneal-corpus-scan-driver`.

use anneal_corpus_scan::UnsafeOpClass as UnsafeCls;
use rustc_abi::ExternAbi;
use rustc_hir::{LangItem, def::DefKind, def_id::DefId};
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir,
    ty::{self, Mutability, Ty, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::{Span, def_id::LocalDefId, sym};
use rustc_target::spec::PanicStrategy;
use rustc_trait_selection::infer::{InferCtxtExt as _, TyCtxtInferExt as _};

use crate::{
    blk, classify, ctfe, has_unmodeled_codegen_attrs, uop,
    walker::{self, MAX_WALK_DEPTH, is_ordering_enum},
};

fn is_range_usize(tcx: TyCtxt<'_>, t: Ty<'_>, include_to: bool) -> bool {
    let ty::Adt(adt, args) = *t.kind() else { return false };
    let core_rng = !adt.did().is_local()
        && Some(adt.did().krate) == ctfe::sysroot_core_crate(tcx)
        && args.len() == 1
        && (tcx.is_lang_item(adt.did(), LangItem::Range)
            || tcx.is_lang_item(adt.did(), LangItem::RangeFrom)
            || (include_to && tcx.is_lang_item(adt.did(), LangItem::RangeTo)));
    core_rng && args[0].as_type().is_some_and(|x| matches!(x.kind(), ty::Uint(ty::UintTy::Usize)))
}

fn is_array_eq_elem<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>, depth: u32) -> bool {
    if depth > MAX_WALK_DEPTH {
        return false;
    }
    match *t.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) => true,
        ty::Tuple(ts) => ts.is_empty(),
        ty::Array(e, len) => {
            len.try_to_target_usize(tcx).is_some_and(|n| usize::try_from(n).is_ok())
                && is_array_eq_elem(tcx, e, depth + 1)
        }
        ty::Adt(adt, args) => is_ordering_enum(tcx, adt, args),
        _ => false,
    }
}

fn is_opt_scalar(t: Ty<'_>) -> bool {
    matches!(t.kind(), ty::Bool | ty::Int(_) | ty::Uint(_))
        || matches!(t.kind(), ty::Tuple(ts) if ts.is_empty())
}

// Matches `ir::Ty::is_sized_no_ref` (scalars, `NonZero`, `FnDef`/`FnPtr`, `()`,
// `!`, packed SIMD, fieldless enums, and `Option<scalar|bool|()>` — excluding
// structs, arrays, handles, refs, ptrs).
pub(super) fn is_sized_no_ref<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>, depth: u32) -> bool {
    if depth > MAX_WALK_DEPTH {
        return false;
    }
    match *t.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Never => true,
        ty::Float(f) if matches!(f.bit_width(), 32 | 64) => true,
        ty::FnDef(..) | ty::FnPtr(..) => true,
        ty::Tuple(ts) => ts.is_empty(),
        ty::Adt(adt, args)
            if is_ordering_enum(tcx, adt, args)
                || classify::is_core_nonzero(tcx, adt, args)
                || classify::is_core_infallible(tcx, adt, args)
                || classify::is_admitted_packed_simd_ty(tcx, t, adt, args) =>
        {
            true
        }
        ty::Adt(adt, args)
            if adt.did().is_local()
                && adt.is_enum()
                && classify::local_adt_generics_ok(tcx, t, adt, args) =>
        {
            (!adt.variants().is_empty() || !adt.has_dtor(tcx))
                && adt.variants().iter().all(|v| v.fields.is_empty())
                && classify::enum_layout_ok(tcx, t, adt.variants().len())
        }
        ty::Adt(adt, args) if args.len() == 1 && classify::is_core_opt(tcx, adt.did()) => {
            args[0].as_type().is_some_and(is_opt_scalar)
        }
        _ => false,
    }
}

fn has_trivial_clone<'tcx>(tcx: TyCtxt<'tcx>, args: ty::GenericArgsRef<'tcx>) -> bool {
    let Some(elem) = args.first().and_then(|a| a.as_type()) else { return false };
    let Some(tc) = tcx.lang_items().get(LangItem::TrivialClone) else { return false };
    let (infcx, env) = tcx.infer_ctxt().build_with_typing_env(TypingEnv::fully_monomorphized());
    infcx.type_implements_trait(tc, [elem], env).must_apply_modulo_regions()
}

fn size_of_arg_ok<'tcx>(tcx: TyCtxt<'tcx>, tenv: TypingEnv<'tcx>, t: Ty<'tcx>) -> bool {
    if t.has_param() || t.has_aliases() || classify::has_ty_blockers(tcx, t) {
        return false;
    }
    if !tcx
        .layout_of(tenv.as_query_input(t))
        .is_ok_and(|l| !l.is_unsized() && usize::try_from(l.size.bytes()).is_ok())
    {
        return false;
    }
    match *t.kind() {
        ty::Tuple(ts) => ts.is_empty(),
        ty::Adt(adt, args) if classify::is_core_range(tcx, adt.did()) => {
            !(classify::core_range_kind(tcx, adt.did()) == Some(classify::CoreRangeKind::Range)
                && args.len() == 1
                && args[0]
                    .as_type()
                    .is_some_and(|x| matches!(x.kind(), ty::Uint(ty::UintTy::Usize))))
        }
        ty::Adt(adt, args) if args.len() == 1 && classify::is_core_opt(tcx, adt.did()) => {
            args[0].as_type().is_some_and(|i| {
                is_opt_scalar(i)
                    || classify::is_box_ty(tcx, i).is_some()
                    || classify::is_vec_ty(tcx, i).is_some()
                    || walker::owned_data_info(tcx, tenv, i, &mut Vec::new(), 0).0
            })
        }
        _ => true,
    }
}

pub(super) fn has_heap_handle<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: Ty<'tcx>,
    visiting: &mut Vec<DefId>,
) -> bool {
    match *t.kind() {
        ty::Array(e, _) => has_heap_handle(tcx, e, visiting),
        ty::Tuple(ts) => ts.iter().any(|e| has_heap_handle(tcx, e, visiting)),
        ty::Adt(adt, args) => {
            if classify::is_box_ty(tcx, t).is_some() || classify::is_vec_ty(tcx, t).is_some() {
                return true;
            }
            if args.len() == 1
                && ((adt.is_enum() && classify::is_core_opt(tcx, adt.did()))
                    || (adt.is_struct()
                        && (classify::is_core_cell_or_unsafe_cell(tcx, adt, args)
                            || classify::is_core_manually_drop(tcx, adt)
                            || classify::is_core_range(tcx, adt.did()))))
            {
                return args[0].as_type().is_some_and(|e| has_heap_handle(tcx, e, visiting));
            }
            if args.len() == 2 && adt.is_enum() && classify::is_core_result_or_cf(tcx, adt.did()) {
                return args.types().any(|e| has_heap_handle(tcx, e, visiting));
            }
            if !adt.did().is_local()
                || !classify::local_adt_generics_ok(tcx, t, adt, args)
                || visiting.contains(&adt.did())
            {
                return false;
            }
            let mono = TypingEnv::fully_monomorphized();
            visiting.push(adt.did());
            let any = adt.all_fields().any(|f| {
                let raw = f.ty(tcx, args);
                let ft = tcx
                    .try_normalize_erasing_regions(mono, raw)
                    .unwrap_or_else(|_| raw.skip_norm_wip());
                has_heap_handle(tcx, ft, visiting)
            });
            visiting.pop();
            any
        }
        _ => false,
    }
}

pub(super) fn admitted_fn_ptr_abi(
    tcx: TyCtxt<'_>,
    abi: ExternAbi,
    c_variadic: bool,
) -> Option<ExternAbi> {
    if c_variadic {
        return None;
    }
    match abi {
        ExternAbi::Rust => Some(ExternAbi::Rust),
        ExternAbi::C { unwind: false } => Some(ExternAbi::C { unwind: false }),
        ExternAbi::System { unwind: false }
            if tcx.sess.target.os == rustc_target::spec::Os::Linux =>
        {
            Some(ExternAbi::System { unwind: false })
        }
        _ => None,
    }
}

fn assoc_trait_did(tcx: TyCtxt<'_>, did: DefId) -> Option<DefId> {
    let item = tcx.opt_associated_item(did)?;
    match item.container {
        ty::AssocContainer::Trait => Some(item.container_id(tcx)),
        ty::AssocContainer::TraitImpl(_) => {
            item.trait_item_def_id().and_then(|tid| tcx.trait_of_assoc(tid))
        }
        ty::AssocContainer::InherentImpl => None,
    }
}

fn is_unsafe_trait_or_method(tcx: TyCtxt<'_>, did: DefId) -> bool {
    let Some(trait_did) = assoc_trait_did(tcx, did) else {
        return false;
    };
    tcx.trait_def(trait_did).safety == rustc_hir::Safety::Unsafe
        || tcx.fn_sig(did).instantiate_identity().skip_binder().safety().is_unsafe()
}

/// Mirror `rustc-capture`'s `extract/calls.rs::resolve_reifiable_fn_callee`:
/// admits crate-local non-`#[track_caller]` `Fn`/`AssocFn` items (not unsafe
/// trait methods, foreign items, shims, or unmodeled codegen attrs) with an
/// admitted fn-pointer ABI.
pub(super) fn reifiable_fn_callee_ok<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    callee_did: DefId,
    gargs: ty::GenericArgsRef<'tcx>,
) -> Option<(LocalDefId, ExternAbi)> {
    if gargs.has_non_region_param() || gargs.has_aliases() || gargs.references_error() {
        return None;
    }
    let (eff_did, eff_args) = if tcx.trait_of_assoc(callee_did).is_some()
        || tcx.generics_of(callee_did).count() != 0
        || !gargs.is_empty()
    {
        let inst = ty::Instance::try_resolve(tcx, tenv, callee_did, gargs).ok().flatten()?;
        let ty::InstanceKind::Item(d) = inst.def else {
            return None;
        };
        (d, inst.args)
    } else {
        (callee_did, gargs)
    };
    let local = eff_did.as_local()?;
    if tcx.is_foreign_item(eff_did)
        || !matches!(tcx.def_kind(eff_did), DefKind::Fn | DefKind::AssocFn)
        || is_unsafe_trait_or_method(tcx, eff_did)
        || tcx.codegen_fn_attrs(eff_did).flags.contains(CodegenFnAttrFlags::TRACK_CALLER)
        || has_unmodeled_codegen_attrs(tcx, eff_did)
    {
        return None;
    }
    let bound_sig = tcx.fn_sig(eff_did).instantiate(tcx, eff_args);
    let norm_sig = tcx.try_normalize_erasing_regions(tenv, bound_sig).ok()?;
    let sig = tcx.instantiate_bound_regions_with_erased(norm_sig);
    let abi = admitted_fn_ptr_abi(tcx, sig.abi(), sig.c_variadic())?;
    Some((local, abi))
}

enum CoreCallOutcome {
    Supported(&'static str, bool),
    CorePtrUnsupportedPointee,
    Unsupported,
}

fn core_ptr_pointee_ok<'tcx>(tcx: TyCtxt<'tcx>, tenv: TypingEnv<'tcx>, pt: Ty<'tcx>) -> bool {
    let sized = tcx
        .layout_of(tenv.as_query_input(pt))
        .is_ok_and(|l| !l.is_unsized() && usize::try_from(l.size.bytes()).is_ok());
    sized
        && !classify::has_ty_blockers(tcx, Ty::new_imm_ptr(tcx, pt))
        && (is_sized_no_ref(tcx, pt, 0)
            || (walker::owned_data_info(tcx, tenv, pt, &mut Vec::new(), 0).0
                && !has_heap_handle(tcx, pt, &mut Vec::new()))
            || walker::is_const_plain_data(tcx, pt, &mut Vec::new(), 0))
}

fn size_of_val_elem_ok<'tcx>(tcx: TyCtxt<'tcx>, tenv: TypingEnv<'tcx>, t: Ty<'tcx>) -> bool {
    !classify::has_ty_blockers(tcx, t)
        && tcx
            .layout_of(tenv.as_query_input(t))
            .is_ok_and(|l| !l.is_unsized() && usize::try_from(l.size.bytes()).is_ok())
        && (is_sized_no_ref(tcx, t, 0)
            || walker::owned_data_info(tcx, tenv, t, &mut Vec::new(), 0).0)
}

fn size_of_val_arg_ok<'tcx>(tcx: TyCtxt<'tcx>, tenv: TypingEnv<'tcx>, t: Ty<'tcx>) -> bool {
    if t.has_param() || t.has_aliases() {
        return false;
    }
    match *t.kind() {
        ty::Str => true,
        ty::Slice(elem) => size_of_val_elem_ok(tcx, tenv, elem),
        _ => size_of_val_elem_ok(tcx, tenv, t),
    }
}

fn core_num_op(
    tcx: TyCtxt<'_>,
    path: &str,
    gargs: ty::GenericArgsRef<'_>,
) -> Option<(&'static str, bool)> {
    let (tn, m) = path.strip_prefix("core::num::<impl ")?.split_once(">::")?;
    let (usz, signed) = match tn {
        "u8" | "u16" | "u32" | "u64" | "u128" => (false, false),
        "usize" => (true, false),
        "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => (false, true),
        _ => return None,
    };
    let no_ub =
        !tcx.sess.ub_checks() && !tcx.sess.overflow_checks() && !tcx.sess.opts.debug_assertions;
    // `term_call_sysroot_core_num` has `unsafe_class: none`, while
    // `usize::unchecked_sub` emits `RawPtrDeref` under
    // `term_call_core_scalar_cmp_mem_option`.
    match m {
        "is_multiple_of" | "next_multiple_of" | "div_ceil" | "next_power_of_two" if !signed => {
            Some(("term_call_core_scalar_cmp_mem_option", false))
        }
        "checked_add" | "checked_mul" | "checked_sub" | "checked_shl" | "saturating_add"
        | "saturating_sub" | "saturating_mul" | "wrapping_shl" | "wrapping_shr" | "rotate_left"
        | "rotate_right" | "leading_zeros" | "count_ones" | "trailing_zeros" | "count_zeros"
        | "swap_bytes" | "reverse_bits" | "to_le" | "from_le" | "to_be" | "from_be"
        | "overflowing_add" | "overflowing_sub" | "overflowing_mul" | "to_le_bytes"
        | "from_le_bytes" | "to_be_bytes" | "from_be_bytes" | "to_ne_bytes" | "from_ne_bytes" => {
            Some(("term_call_core_scalar_cmp_mem_option", false))
        }
        "unchecked_sub" if usz => Some(("term_call_core_scalar_cmp_mem_option", true)),
        "unchecked_add" | "unchecked_sub" | "unchecked_mul" if no_ub && gargs.is_empty() => {
            Some(("term_call_sysroot_core_num", false))
        }
        "wrapping_add" | "wrapping_sub" | "wrapping_mul" if gargs.is_empty() => {
            Some(("term_call_sysroot_core_num", false))
        }
        _ => None,
    }
}

fn core_call_supported<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
    def: DefId,
    gargs: ty::GenericArgsRef<'tcx>,
) -> CoreCallOutcome {
    let Some(path) = ctfe::core_or_alloc_def_path(tcx, def) else {
        return CoreCallOutcome::Unsupported;
    };
    let non_concrete =
        gargs.iter().any(|a| a.as_region().is_none() && (a.has_param() || a.has_aliases()));
    let ptr_res = |ok: bool, cid: &'static str, uns: bool| {
        if ok && !non_concrete {
            CoreCallOutcome::Supported(cid, uns)
        } else {
            CoreCallOutcome::CorePtrUnsupportedPointee
        }
    };
    let ta = |i: usize| gargs.get(i).and_then(|a| a.as_type());
    const SC: &str = "term_call_core_scalar_cmp_mem_option";
    const SL: &str = "term_call_core_slice_ops";
    match path.as_str() {
        "core::ptr::const_ptr::<impl *const [T]>::len"
        | "core::ptr::mut_ptr::<impl *mut [T]>::len" => {
            let mutab = if path.contains("mut_ptr") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).is_some_and(|elem| {
                    tcx.layout_of(tenv.as_query_input(elem)).is_ok_and(|l| !l.is_unsized())
                        && !classify::has_ty_blockers(
                            tcx,
                            Ty::new_ptr(tcx, Ty::new_slice(tcx, elem), mutab),
                        )
                });
            return ptr_res(ok, SL, false);
        }
        "core::ptr::const_ptr::<impl *const T>::add"
        | "core::ptr::mut_ptr::<impl *mut T>::add"
        | "core::ptr::const_ptr::<impl *const T>::offset"
        | "core::ptr::mut_ptr::<impl *mut T>::offset"
        | "core::ptr::const_ptr::<impl *const T>::sub"
        | "core::ptr::mut_ptr::<impl *mut T>::sub" => {
            let mutab = if path.contains("mut_ptr") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).is_some_and(|pt| {
                    tcx.layout_of(tenv.as_query_input(pt)).is_ok_and(|l| !l.is_unsized())
                        && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, pt, mutab))
                });
            return ptr_res(ok, SC, true);
        }
        "core::ptr::const_ptr::<impl *const T>::wrapping_offset"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_offset"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_add"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_add"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_sub"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_sub" => {
            let mutab = if path.contains("mut_ptr") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).is_some_and(|pt| {
                    tcx.layout_of(tenv.as_query_input(pt)).is_ok_and(|l| !l.is_unsized())
                        && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, pt, mutab))
                });
            return ptr_res(ok, SC, false);
        }
        "core::ptr::const_ptr::<impl *const T>::byte_offset"
        | "core::ptr::mut_ptr::<impl *mut T>::byte_offset"
        | "core::ptr::const_ptr::<impl *const T>::byte_add"
        | "core::ptr::mut_ptr::<impl *mut T>::byte_add"
        | "core::ptr::const_ptr::<impl *const T>::byte_sub"
        | "core::ptr::mut_ptr::<impl *mut T>::byte_sub" => {
            let mutab = if path.contains("mut_ptr") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).is_some_and(|pt| {
                    let pt_ok = matches!(*pt.kind(), ty::Slice(_) | ty::Str)
                        || tcx.layout_of(tenv.as_query_input(pt)).is_ok_and(|l| !l.is_unsized());
                    pt_ok && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, pt, mutab))
                });
            return ptr_res(ok, SC, true);
        }
        "core::ptr::const_ptr::<impl *const T>::wrapping_byte_offset"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_byte_offset"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_byte_add"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_byte_add"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_byte_sub"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_byte_sub" => {
            let mutab = if path.contains("mut_ptr") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).is_some_and(|pt| {
                    let pt_ok = matches!(*pt.kind(), ty::Slice(_) | ty::Str)
                        || tcx.layout_of(tenv.as_query_input(pt)).is_ok_and(|l| !l.is_unsized());
                    pt_ok && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, pt, mutab))
                });
            return ptr_res(ok, SC, false);
        }
        "core::ptr::read"
        | "core::ptr::const_ptr::<impl *const T>::read"
        | "core::ptr::mut_ptr::<impl *mut T>::read"
        | "core::ptr::read_unaligned"
        | "core::ptr::const_ptr::<impl *const T>::read_unaligned"
        | "core::ptr::mut_ptr::<impl *mut T>::read_unaligned"
        | "core::ptr::write"
        | "core::ptr::mut_ptr::<impl *mut T>::write"
        | "core::ptr::write_unaligned"
        | "core::ptr::mut_ptr::<impl *mut T>::write_unaligned"
        | "core::ptr::copy"
        | "core::ptr::const_ptr::<impl *const T>::copy_to"
        | "core::ptr::mut_ptr::<impl *mut T>::copy_to"
        | "core::ptr::mut_ptr::<impl *mut T>::copy_from"
        | "core::ptr::copy_nonoverlapping"
        | "core::ptr::const_ptr::<impl *const T>::copy_to_nonoverlapping"
        | "core::ptr::mut_ptr::<impl *mut T>::copy_to_nonoverlapping"
        | "core::ptr::mut_ptr::<impl *mut T>::copy_from_nonoverlapping"
        | "core::ptr::swap"
        | "core::ptr::mut_ptr::<impl *mut T>::swap"
        | "core::ptr::write_bytes"
        | "core::ptr::mut_ptr::<impl *mut T>::write_bytes" => {
            let ok = !non_concrete && ta(0).is_some_and(|pt| core_ptr_pointee_ok(tcx, tenv, pt));
            return ptr_res(ok, SC, true);
        }
        // `cast_mut` / `cast_const` / `ptr::eq`: address-only operations over
        // thin, slice, or `str` pointees (`CoreCallOp::{PtrCastMut,
        // PtrCastConst, RawPtrEq}`).
        "core::ptr::const_ptr::<impl *const T>::cast_mut"
        | "core::ptr::mut_ptr::<impl *mut T>::cast_const"
        | "core::ptr::eq" => {
            let mutab = if path.contains("mut_ptr") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).is_some_and(|pt| {
                    let pt_ok = matches!(*pt.kind(), ty::Slice(_) | ty::Str)
                        || tcx.layout_of(tenv.as_query_input(pt)).is_ok_and(|l| !l.is_unsized());
                    pt_ok && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, pt, mutab))
                });
            return ptr_res(ok, SC, false);
        }
        // `NonNull::dangling` / `ptr::dangling_mut`
        // (`CoreCallOp::NonNullDangling`).
        "core::ptr::non_null::NonNull::<T>::dangling" | "core::ptr::dangling_mut" => {
            let ok = !non_concrete
                && ta(0).is_some_and(|pt| {
                    core_ptr_pointee_ok(tcx, tenv, pt)
                        && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, pt, Mutability::Mut))
                });
            return ptr_res(ok, SC, false);
        }
        "core::ptr::const_ptr::<impl *const T>::is_null"
        | "core::ptr::mut_ptr::<impl *mut T>::is_null" => {
            let mutab = if path.contains("mut_ptr") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).is_some_and(|pt| {
                    let pt_ok = matches!(*pt.kind(), ty::Slice(_))
                        || tcx.layout_of(tenv.as_query_input(pt)).is_ok_and(|l| !l.is_unsized());
                    pt_ok && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, pt, mutab))
                });
            return ptr_res(ok, SC, false);
        }
        "core::ptr::const_ptr::<impl *const T>::is_aligned"
        | "core::ptr::mut_ptr::<impl *mut T>::is_aligned" => {
            let ok = !non_concrete && ta(0).is_some_and(|pt| core_ptr_pointee_ok(tcx, tenv, pt));
            return ptr_res(ok, SC, false);
        }
        "core::ptr::const_ptr::<impl *const T>::cast"
        | "core::ptr::mut_ptr::<impl *mut T>::cast" => {
            let mutab = if path.contains("mut_ptr") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).zip(ta(1)).is_some_and(|(src, dst)| {
                    let src_ok = matches!(*src.kind(), ty::Slice(_) | ty::Str)
                        || tcx.layout_of(tenv.as_query_input(src)).is_ok_and(|l| !l.is_unsized());
                    let dst_ok =
                        tcx.layout_of(tenv.as_query_input(dst)).is_ok_and(|l| !l.is_unsized());
                    src_ok
                        && dst_ok
                        && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, src, mutab))
                        && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, dst, mutab))
                });
            return ptr_res(ok, SC, false);
        }
        "core::ptr::null" | "core::ptr::null_mut" => {
            let mutab = if path.ends_with("_mut") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).is_some_and(|pt| {
                    core_ptr_pointee_ok(tcx, tenv, pt)
                        && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, pt, mutab))
                });
            return ptr_res(ok, SC, false);
        }
        "core::ptr::slice_from_raw_parts" | "core::ptr::slice_from_raw_parts_mut" => {
            let mutab = if path.ends_with("_mut") { Mutability::Mut } else { Mutability::Not };
            let ok = !non_concrete
                && ta(0).is_some_and(|elem| {
                    tcx.layout_of(tenv.as_query_input(elem)).is_ok_and(|l| !l.is_unsized())
                        && is_sized_no_ref(tcx, elem, 0)
                        && !classify::has_ty_blockers(tcx, Ty::new_ptr(tcx, elem, mutab))
                        && !classify::has_ty_blockers(
                            tcx,
                            Ty::new_ptr(tcx, Ty::new_slice(tcx, elem), mutab),
                        )
                });
            return ptr_res(ok, SC, false);
        }
        _ => {}
    }
    if non_concrete {
        return CoreCallOutcome::Unsupported;
    }
    match core_non_ptr_call_supported(tcx, tenv, body, args, def, &path, gargs) {
        Some((cid, uns)) => CoreCallOutcome::Supported(cid, uns),
        None => CoreCallOutcome::Unsupported,
    }
}

/// Classify an inherent sysroot `MaybeUninit` method call, mirroring
/// `trusted/rustc-capture`'s `extract::calls::core_ops::
/// try_maybe_uninit_core_call_op`.
///
/// Returns `None` when `def` is not an inherent `MaybeUninit` method. Only the
/// ten `impl<T> MaybeUninit<T>` methods with a `CoreCallOp` are admitted, and
/// only when `MaybeUninit<T>` itself is an admitted pointer-free type (no
/// type blockers).
/// Other inherent methods, including those of `impl<T, const N: usize>
/// MaybeUninit<[T; N]>`, are refused, as in capture. The `bool` is whether the
/// callee is an `unsafe fn` (the `assume_init*` family).
fn maybe_uninit_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    gargs: ty::GenericArgsRef<'tcx>,
) -> Option<Option<(&'static str, bool)>> {
    const SC: &str = "term_call_core_scalar_cmp_mem_option";
    if def.is_local()
        || Some(def.krate) != ctfe::sysroot_core_crate(tcx)
        || tcx.trait_of_assoc(def).is_some()
    {
        return None;
    }
    let impl_did = tcx.impl_of_assoc(def)?;
    let impl_self = tcx.type_of(impl_did).instantiate_identity().skip_norm_wip();
    let ty::Adt(adt, impl_args) = *impl_self.kind() else {
        return None;
    };
    if !classify::is_core_maybe_uninit(tcx, adt) {
        return None;
    }
    if impl_args.len() != 1
        || !matches!(impl_args[0].as_type().map(|t| t.kind()), Some(ty::Param(_)))
    {
        return Some(None);
    }
    let uns = match tcx.item_name(def).as_str() {
        "uninit" | "new" | "zeroed" | "write" | "as_ptr" | "as_mut_ptr" => false,
        "assume_init" | "assume_init_read" | "assume_init_ref" | "assume_init_mut" => true,
        _ => return Some(None),
    };
    let Some(inner) = gargs.first().and_then(|a| a.as_type()) else {
        return Some(None);
    };
    let mu = Ty::new_maybe_uninit(tcx, inner);
    Some((!classify::has_ty_blockers(tcx, mu)).then_some((SC, uns)))
}

fn core_non_ptr_call_supported<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
    def: DefId,
    path: &str,
    gargs: ty::GenericArgsRef<'tcx>,
) -> Option<(&'static str, bool)> {
    if let Some(res) = core_num_op(tcx, path, gargs) {
        return Some(res);
    }
    if let Some(res) = maybe_uninit_call(tcx, def, gargs) {
        return res;
    }
    let ta = |i: usize| gargs.get(i).and_then(|a| a.as_type());
    let is_usz = |t: Ty<'_>| matches!(t.kind(), ty::Uint(ty::UintTy::Usize));
    let slice_len_elem_ok = |e: Ty<'tcx>| {
        !classify::has_ty_blockers(
            tcx,
            Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, Ty::new_slice(tcx, e)),
        )
    };
    const SC: &str = "term_call_core_scalar_cmp_mem_option";
    const SL: &str = "term_call_core_slice_ops";
    const AB: &str = "term_call_alloc_vec_box";
    match path {
        "core::slice::<impl [T]>::len" => slice_len_elem_ok(ta(0)?).then_some((SL, false)),
        "core::slice::<impl [T]>::is_empty"
        | "core::slice::<impl [T]>::split_at"
        | "core::slice::<impl [T]>::split_at_mut" => {
            is_sized_no_ref(tcx, ta(0)?, 0).then_some((SL, false))
        }
        "core::slice::<impl [T]>::as_ptr" | "core::slice::<impl [T]>::as_mut_ptr" => {
            let elem = ta(0)?;
            let sized = tcx.layout_of(tenv.as_query_input(elem)).is_ok_and(|l| !l.is_unsized());
            (sized && !classify::has_ty_blockers(tcx, Ty::new_imm_ptr(tcx, elem)))
                .then_some((SL, false))
        }
        "core::slice::raw::from_raw_parts"
        | "core::slice::from_raw_parts"
        | "core::slice::raw::from_raw_parts_mut"
        | "core::slice::from_raw_parts_mut" => {
            let elem = gargs.types().next()?;
            let sized = tcx.layout_of(tenv.as_query_input(elem)).is_ok_and(|l| !l.is_unsized());
            (sized && !classify::has_ty_blockers(tcx, Ty::new_imm_ptr(tcx, elem)))
                .then_some((SL, true))
        }
        "core::slice::<impl [T]>::get_unchecked" => {
            let (e, i) = (ta(0)?, ta(1)?);
            let recv_shared = matches!(
                args.first().map(|a| a.node.ty(&body.local_decls, tcx).kind()),
                Some(ty::Ref(_, _, Mutability::Not))
            );
            let elem_ok = if is_usz(i) {
                is_sized_no_ref(tcx, e, 0)
            } else {
                is_range_usize(tcx, i, true) && matches!(e.kind(), ty::Int(_) | ty::Uint(_))
            };
            (recv_shared && elem_ok).then_some((SL, true))
        }
        "core::ops::index::Index::index" | "core::ops::index::IndexMut::index_mut" => {
            let st = ta(0)?;
            let self_ok = match *st.kind() {
                ty::Slice(e) => is_sized_no_ref(tcx, e, 0),
                ty::Array(e, _) => {
                    is_sized_no_ref(tcx, e, 0)
                        && walker::is_const_plain_data(tcx, st, &mut Vec::new(), 0)
                        && tcx
                            .layout_of(tenv.as_query_input(st))
                            .is_ok_and(|l| !l.is_unsized() && l.size.bytes() <= isize::MAX as u64)
                }
                _ => false,
            };
            // `Range`, `RangeFrom`, and `RangeTo`
            // (`CoreCallOp::{SliceIndexRange, SliceIndexRangeFrom,
            // SliceIndexRangeTo}`).
            (self_ok && is_range_usize(tcx, ta(1)?, true)).then_some((SL, false))
        }
        "core::cmp::min"
        | "core::cmp::max"
        | "core::cmp::Ord::min"
        | "core::cmp::Ord::max"
        | "core::cmp::Ord::clamp" => {
            matches!(ta(0)?.kind(), ty::Int(_) | ty::Uint(_)).then_some((SC, false))
        }
        "core::cmp::impls::<impl core::cmp::Ord for i8>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for i16>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for i32>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for i64>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for i128>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for isize>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for u8>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for u16>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for u32>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for u64>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for u128>::clamp"
        | "core::cmp::impls::<impl core::cmp::Ord for usize>::clamp" => Some((SC, false)),
        "core::mem::size_of" => size_of_arg_ok(tcx, tenv, ta(0)?).then_some((SC, false)),
        // `CoreCallOp::{SliceCopyFromSlice, SliceCopyWithin, SliceFill}`.
        "core::slice::<impl [T]>::copy_from_slice" => {
            is_sized_no_ref(tcx, ta(0)?, 0).then_some((SL, false))
        }
        "core::slice::<impl [T]>::copy_within" => (is_sized_no_ref(tcx, ta(0)?, 0)
            && is_range_usize(tcx, ta(1)?, true))
        .then_some((SL, false)),
        "core::slice::<impl [T]>::fill" => {
            matches!(ta(0)?.kind(), ty::Int(_) | ty::Uint(_) | ty::Bool | ty::Char)
                .then_some((SL, false))
        }
        // `CoreCallOp::{MemTake, MemAlignOf, MemForget}`.
        "core::mem::take" => {
            let t = ta(0)?;
            let core_default = match t.kind() {
                ty::Int(_) | ty::Uint(_) | ty::Bool => true,
                ty::Adt(adt, _) => {
                    tcx.is_diagnostic_item(rustc_span::sym::Option, adt.did())
                        && is_sized_no_ref(tcx, t, 0)
                }
                _ => false,
            };
            core_default.then_some((SC, false))
        }
        "core::mem::align_of" => size_of_arg_ok(tcx, tenv, ta(0)?).then_some((SC, false)),
        "core::mem::forget" => {
            let t = ta(0)?;
            (size_of_arg_ok(tcx, tenv, t)
                && !has_heap_handle(tcx, t, &mut Vec::new())
                && !t.needs_drop(tcx, tenv))
            .then_some((SC, false))
        }
        "core::mem::zeroed" => {
            let t = ta(0)?;
            (size_of_arg_ok(tcx, tenv, t) && !has_heap_handle(tcx, t, &mut Vec::new()))
                .then_some((SC, true))
        }
        "core::mem::size_of_val" => size_of_val_arg_ok(tcx, tenv, ta(0)?).then_some((SC, false)),
        "core::str::<impl str>::as_bytes" => gargs.is_empty().then_some((SC, false)),
        "core::intrinsics::simd::simd_splat"
        | "core::core_simd::vector::Simd::<T, N>::splat"
        | "core::simd::Simd::<T, N>::splat"
        | "core::core_simd::vector::Simd::<T, N>::from_array"
        | "core::simd::Simd::<T, N>::from_array"
        | "core::core_simd::vector::Simd::<T, N>::to_array"
        | "core::simd::Simd::<T, N>::to_array" => {
            let sig = tcx
                .try_normalize_erasing_regions(tenv, tcx.fn_sig(def).instantiate(tcx, gargs))
                .ok()?;
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            let [in_ty] = sig.inputs() else {
                return None;
            };
            let simd_ty = if path.ends_with("::to_array") { *in_ty } else { sig.output() };
            let ty::Adt(adt, a) = *simd_ty.kind() else {
                return None;
            };
            classify::is_admitted_packed_simd_ty(tcx, simd_ty, adt, a)
                .then_some((SC, path == "core::intrinsics::simd::simd_splat"))
        }
        _ if tcx.item_name(def).as_str() == "write_str"
            && tcx.opt_associated_item(def).is_some_and(|item| {
                item.trait_item_def_id().is_none()
                    && matches!(
                        *tcx.type_of(item.container_id(tcx)).skip_binder().kind(),
                        ty::Adt(adt, a) if classify::is_core_fmt_formatter(tcx, adt, a)
                    )
            }) =>
        {
            (gargs.iter().all(|a| a.as_region().is_some())
                && args.len() == 2
                && matches!(
                    args[0].node.ty(&body.local_decls, tcx).kind(),
                    ty::Ref(_, pt, Mutability::Mut)
                        if matches!(
                            *pt.kind(),
                            ty::Adt(adt, a) if classify::is_core_fmt_formatter(tcx, adt, a)
                        )
                )
                && matches!(
                    args[1].node.ty(&body.local_decls, tcx).kind(),
                    ty::Ref(_, pt, Mutability::Not) if pt.is_str()
                ))
            .then_some((SC, false))
        }
        "core::mem::drop" => {
            let ty = ta(0)?;
            walker::drop_ty_ok(tcx, tenv, ty).then_some((SC, false))
        }
        "core::mem::replace" | "core::mem::swap" => {
            let ty = ta(0)?;
            (is_sized_no_ref(tcx, ty, 0)
                || walker::owned_data_info(tcx, tenv, ty, &mut Vec::new(), 0).0)
                .then_some((SC, false))
        }
        "core::mem::manually_drop::ManuallyDrop::<T>::new"
        | "core::mem::ManuallyDrop::<T>::new"
        | "core::mem::manually_drop::ManuallyDrop::<T>::into_inner"
        | "core::mem::ManuallyDrop::<T>::into_inner" => {
            let inner = ta(0)?;
            let sized = tcx
                .layout_of(tenv.as_query_input(inner))
                .is_ok_and(|l| !l.is_unsized() && !l.is_uninhabited());
            (sized && !classify::has_ty_blockers(tcx, inner)).then_some((SC, false))
        }
        _ if (path.starts_with("<core::mem::manually_drop::ManuallyDrop<T> as core::ops::")
            || path.starts_with("<core::mem::ManuallyDrop<T> as core::ops::"))
            && (path.ends_with("Deref>::deref") || path.ends_with("DerefMut>::deref_mut")) =>
        {
            let inner = ta(0)?;
            let sized = tcx
                .layout_of(tenv.as_query_input(inner))
                .is_ok_and(|l| !l.is_unsized() && !l.is_uninhabited());
            (sized
                && walker::owned_data_info(tcx, tenv, inner, &mut Vec::new(), 0).0
                && !classify::has_ty_blockers(tcx, inner))
            .then_some((SC, false))
        }
        "<core::result::Result<T, E> as core::ops::try_trait::Try>::branch" => {
            (ta(0).is_some() && ta(1).is_some()).then_some((SC, false))
        }
        "<core::option::Option<T> as core::ops::try_trait::Try>::branch"
        | "<core::option::Option<T> as core::ops::try_trait::FromResidual<\
           core::option::Option<core::convert::Infallible>>>::from_residual" => {
            ta(0).is_some().then_some((SC, false))
        }
        "<core::result::Result<T, F> as core::ops::try_trait::FromResidual<\
         core::result::Result<core::convert::Infallible, E>>>::from_residual" => {
            (ta(0).is_some() && ta(1).is_some() && ta(1) == ta(2)).then_some((SC, false))
        }
        "core::option::Option::<T>::is_some"
        | "core::option::Option::<T>::is_none"
        | "core::option::Option::<T>::take" => is_opt_scalar(ta(0)?).then_some((SC, false)),
        "core::option::Option::<T>::unwrap" => {
            let _ = ta(0)?;
            Some((SC, false))
        }
        "core::num::nonzero::NonZero::<T>::get"
        | "core::num::NonZero::<T>::get"
        | "core::num::nonzero::NonZero::<T>::new"
        | "core::num::NonZero::<T>::new" => {
            matches!(ta(0)?.kind(), ty::Int(_) | ty::Uint(_)).then_some((SC, false))
        }
        "core::num::nonzero::NonZero::<T>::new_unchecked"
        | "core::num::NonZero::<T>::new_unchecked" => {
            matches!(ta(0)?.kind(), ty::Int(_) | ty::Uint(_)).then_some((SC, true))
        }
        "core::cmp::PartialEq::eq" => match (ta(0)?.kind(), ta(1)?.kind()) {
            (ty::Array(e, len), ty::Array(..))
                if ta(0) == ta(1)
                    && len.try_to_target_usize(tcx).is_some_and(|n| usize::try_from(n).is_ok())
                    && is_array_eq_elem(tcx, *e, 0) =>
            {
                Some((SC, false))
            }
            _ => None,
        },
        "core::cmp::PartialEq::ne" => {
            let s = ta(0)?;
            (s == ta(1).unwrap_or(s) && is_array_eq_elem(tcx, s, 0)).then_some((SC, false))
        }
        "core::clone::impls::<impl core::clone::Clone for bool>::clone"
        | "core::clone::impls::<impl core::clone::Clone for char>::clone"
        | "core::clone::impls::<impl core::clone::Clone for i8>::clone"
        | "core::clone::impls::<impl core::clone::Clone for i16>::clone"
        | "core::clone::impls::<impl core::clone::Clone for i32>::clone"
        | "core::clone::impls::<impl core::clone::Clone for i64>::clone"
        | "core::clone::impls::<impl core::clone::Clone for i128>::clone"
        | "core::clone::impls::<impl core::clone::Clone for isize>::clone"
        | "core::clone::impls::<impl core::clone::Clone for u8>::clone"
        | "core::clone::impls::<impl core::clone::Clone for u16>::clone"
        | "core::clone::impls::<impl core::clone::Clone for u32>::clone"
        | "core::clone::impls::<impl core::clone::Clone for u64>::clone"
        | "core::clone::impls::<impl core::clone::Clone for u128>::clone"
        | "core::clone::impls::<impl core::clone::Clone for usize>::clone" => Some((SC, false)),
        "core::clone::Clone::clone"
            if ta(0).is_some_and(|t| {
                matches!(t.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_))
            }) =>
        {
            Some((SC, false))
        }
        "alloc::vec::Vec::<T>::new"
        | "alloc::vec::Vec::<T>::with_capacity"
        | "alloc::boxed::Box::<T>::new" => Some((AB, false)),
        _ if matches!(
            path,
            "alloc::vec::Vec::<T, A>::len"
                | "alloc::vec::Vec::<T>::len"
                | "alloc::vec::Vec::<T, A>::push"
                | "alloc::vec::Vec::<T>::push"
                | "alloc::vec::Vec::<T, A>::reserve"
                | "alloc::vec::Vec::<T>::reserve"
                | "<alloc::boxed::Box<[T], A> as core::convert::From<alloc::vec::Vec<T, A>>>::from"
                | "alloc::vec::<impl core::convert::From<alloc::vec::Vec<T, A>> \
                   for alloc::boxed::Box<[T], A>>::from"
        ) || ((path.starts_with("<alloc::vec::Vec<T, A> as core::ops::")
            || path.starts_with("<alloc::boxed::Box<T, A> as core::ops::"))
            && (path.ends_with("Deref>::deref") || path.ends_with("DerefMut>::deref_mut"))) =>
        {
            classify::is_global_alloc(tcx, gargs, 1).then_some((AB, false))
        }
        "alloc::vec::Vec::<T, A>::resize"
        | "alloc::vec::Vec::<T>::resize"
        | "alloc::vec::Vec::<T, A>::extend_from_slice"
        | "alloc::vec::Vec::<T>::extend_from_slice"
        | "<alloc::boxed::Box<T, A> as core::clone::Clone>::clone"
        | "<alloc::boxed::Box<[T], A> as core::clone::Clone>::clone" => {
            (classify::is_global_alloc(tcx, gargs, 1) && has_trivial_clone(tcx, gargs))
                .then_some((AB, false))
        }
        _ if (path.starts_with("<alloc::vec::Vec<T, A> as core::ops::index::Index")
            || path.starts_with("<alloc::vec::Vec<T, A> as core::ops::Index"))
            && (path.ends_with("::index") || path.ends_with("::index_mut")) =>
        {
            (ta(1).is_some_and(is_usz) && classify::is_global_alloc(tcx, gargs, 2))
                .then_some((AB, false))
        }
        // Mirrors `trusted/rustc-capture`'s `try_int_from_widen_core_call_op`
        // (`CoreCallOp::IntFromWiden`): resolved lossless integer
        // `core::convert::num` `From` impls.
        _ if path.starts_with("core::convert::num::<impl core::convert::From<")
            && path.ends_with(">::from") =>
        {
            int_from_widen_path_ok(path).then_some((SC, false))
        }
        // `CoreCallOp::ArrayCopyClone`: `<[T; N] as Clone>::clone` for
        // pointer-free `TrivialClone` data `T`.
        "core::array::<impl core::clone::Clone for [T; N]>::clone" => {
            let elem = ta(0)?;
            (has_trivial_clone(tcx, gargs)
                && !matches!(elem.kind(), ty::FnPtr(..))
                && walker::is_const_plain_data(tcx, elem, &mut Vec::new(), 0))
            .then_some((SC, false))
        }
        "core::str::<impl str>::as_ptr" => gargs.is_empty().then_some((SC, false)),
        "core::str::<impl str>::trim_end_matches" => {
            matches!(ta(0)?.kind(), ty::Char).then_some((SC, false))
        }
        "core::ops::range::RangeInclusive::<Idx>::new" => {
            let idx = ta(0)?;
            (is_sized_no_ref(tcx, idx, 0) && !classify::has_ty_blockers(tcx, idx))
                .then_some((SC, false))
        }
        _ => None,
    }
}

/// Whether the resolved `core::convert::num::<impl core::convert::From<Src>
/// for Dst>::from` path names a lossless widening between primitive integers
/// (mirroring `anneal_rustc_capture::ir::int_widen_lossless`).
fn int_from_widen_path_ok(path: &str) -> bool {
    let int = |name: &str| -> Option<(u32, bool)> {
        Some(match name {
            "u8" => (8, false),
            "u16" => (16, false),
            "u32" => (32, false),
            "u64" | "usize" => (64, false),
            "u128" => (128, false),
            "i8" => (8, true),
            "i16" => (16, true),
            "i32" => (32, true),
            "i64" | "isize" => (64, true),
            "i128" => (128, true),
            _ => return None,
        })
    };
    let Some(inner) = path
        .strip_prefix("core::convert::num::<impl core::convert::From<")
        .and_then(|rest| rest.strip_suffix(">::from"))
    else {
        return false;
    };
    let Some((src, dst)) = inner.split_once("> for ") else {
        return false;
    };
    let (Some((src_bits, src_signed)), Some((dst_bits, dst_signed))) = (int(src), int(dst)) else {
        return false;
    };
    if src_signed == dst_signed { src_bits <= dst_bits } else { !src_signed && src_bits < dst_bits }
}

fn sysroot_special_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    did: DefId,
    gargs: ty::GenericArgsRef<'tcx>,
) -> bool {
    let Some(core) = ctfe::sysroot_core_crate(tcx) else { return false };
    let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, tenv, did, gargs) else {
        return false;
    };
    let ty::InstanceKind::Item(imp) = inst.def else { return false };
    if imp.is_local() || imp.krate != core {
        return false;
    }
    if matches!(
        ctfe::core_or_alloc_def_path(tcx, did).as_deref(),
        Some(
            "core::ops::deref::Deref::deref"
                | "core::ops::Deref::deref"
                | "core::ops::deref::DerefMut::deref_mut"
                | "core::ops::DerefMut::deref_mut"
        )
    ) && let Some(self_ty) = gargs.first().and_then(|a| a.as_type())
        && let ty::Adt(adt, adt_args) = *self_ty.kind()
        && adt_args.len() == 1
        && classify::is_core_manually_drop(tcx, adt)
        && let Some(inner) = adt_args[0].as_type()
    {
        let inner =
            tcx.try_normalize_erasing_regions(tenv, ty::Unnormalized::new(inner)).unwrap_or(inner);
        let sized = tcx
            .layout_of(tenv.as_query_input(inner))
            .is_ok_and(|l| !l.is_unsized() && !l.is_uninhabited());
        return sized
            && walker::owned_data_info(tcx, tenv, inner, &mut Vec::new(), 0).0
            && !classify::has_ty_blockers(tcx, inner);
    }
    let is_it = |sym| {
        tcx.get_diagnostic_item(sym).is_some_and(|d| {
            d == did || tcx.opt_associated_item(did).and_then(|i| i.trait_item_def_id()) == Some(d)
        })
    };
    if is_it(sym::cmp_partialeq_eq) || is_it(sym::cmp_partialeq_ne) {
        let Some(s) = gargs.first().and_then(|a| a.as_type()) else { return false };
        let r = gargs.get(1).and_then(|a| a.as_type()).unwrap_or(s);
        return s == r
            && match *s.kind() {
                ty::Tuple(ts) => ts.is_empty(),
                ty::Ref(_, t, Mutability::Not) => matches!(t.kind(), ty::Int(_) | ty::Uint(_)),
                _ => false,
            };
    }
    if is_it(sym::ord_cmp_method) && inst.args.is_empty() {
        let sig = tcx.fn_sig(imp).instantiate_identity().skip_binder();
        return matches!(
            sig.inputs(),
            [a, b]
                if matches!(
                    (a.kind(), b.kind()),
                    (
                        ty::Ref(_, ta, Mutability::Not),
                        ty::Ref(_, tb, Mutability::Not),
                    ) if *ta == *tb && matches!(ta.kind(), ty::Int(_) | ty::Uint(_))
                )
        ) && matches!(
            *sig.output().kind(),
            ty::Adt(adt, args) if is_ordering_enum(tcx, adt, args)
        );
    }
    is_it(sym::default_fn)
        && inst.args.is_empty()
        && matches!(
            tcx.fn_sig(imp).instantiate_identity().skip_binder().output().kind(),
            ty::Int(_) | ty::Uint(_) | ty::Bool
        )
}

fn default_local_cmp_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    did: DefId,
    gargs: ty::GenericArgsRef<'tcx>,
    resolved: Option<ty::Instance<'tcx>>,
) -> Option<(LocalDefId, ty::GenericArgsRef<'tcx>)> {
    if Some(did.krate) != ctfe::sysroot_core_crate(tcx) {
        return None;
    }
    let (target_sym, target_path) = match ctfe::core_or_alloc_def_path(tcx, did).as_deref() {
        Some("core::cmp::PartialEq::ne") => (sym::eq, "core::cmp::PartialEq::eq"),
        Some(
            "core::cmp::PartialOrd::lt"
            | "core::cmp::PartialOrd::le"
            | "core::cmp::PartialOrd::gt"
            | "core::cmp::PartialOrd::ge",
        ) => (sym::partial_cmp, "core::cmp::PartialOrd::partial_cmp"),
        _ => return None,
    };
    let (s, r) = (gargs.first()?.as_type()?, gargs.get(1)?.as_type()?);
    let ty::Adt(adt, args) = *s.kind() else { return None };
    if s != r
        || !adt.did().is_local()
        || args.has_non_region_param()
        || args.has_aliases()
        || (!adt.is_enum() && !adt.is_struct())
        || adt.variants().is_empty()
        || classify::has_ty_blockers(tcx, s)
    {
        return None;
    }
    if !matches!(resolved, Some(ty::Instance { def: ty::InstanceKind::Item(rd), .. }) if rd == did)
    {
        return None;
    }
    let target_did = tcx.associated_item_def_ids(tcx.parent(did)).iter().copied().find(|d| {
        tcx.item_name(*d) == target_sym
            && ctfe::core_or_alloc_def_path(tcx, *d).as_deref() == Some(target_path)
    })?;
    let inst = ty::Instance::try_resolve(tcx, tenv, target_did, gargs).ok().flatten()?;
    let ty::InstanceKind::Item(imp) = inst.def else { return None };
    imp.as_local().map(|local| (local, inst.args))
}

fn ref_forwarded_local_partial_eq<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    did: DefId,
    gargs: ty::GenericArgsRef<'tcx>,
    resolved: Option<ty::Instance<'tcx>>,
) -> Option<(LocalDefId, ty::GenericArgsRef<'tcx>)> {
    let core = ctfe::sysroot_core_crate(tcx)?;
    if did.krate != core {
        return None;
    }
    let is_ne = match ctfe::core_or_alloc_def_path(tcx, did).as_deref() {
        Some("core::cmp::PartialEq::eq") => false,
        Some("core::cmp::PartialEq::ne") => true,
        _ => return None,
    };
    let (s, r) = (gargs.first()?.as_type()?, gargs.get(1)?.as_type()?);
    let (ty::Ref(_, pt, Mutability::Not), ty::Ref(_, rpt, Mutability::Not)) =
        (*s.kind(), *r.kind())
    else {
        return None;
    };
    let ty::Adt(adt, args) = *pt.kind() else { return None };
    if pt != rpt
        || !adt.did().is_local()
        || args.has_non_region_param()
        || args.has_aliases()
        || (!adt.is_enum() && !adt.is_struct())
        || adt.variants().is_empty()
        || classify::has_ty_blockers(tcx, pt)
    {
        return None;
    }
    let Some(ty::Instance { def: ty::InstanceKind::Item(impl_did), .. }) = resolved else {
        return None;
    };
    if impl_did.is_local() || impl_did.krate != core {
        return None;
    }
    let inner_args = tcx.mk_args(&[pt.into(), pt.into()]);
    let inner_inst = ty::Instance::try_resolve(tcx, tenv, did, inner_args).ok().flatten()?;
    let ty::InstanceKind::Item(inner_did) = inner_inst.def else { return None };
    if is_ne && inner_did == did {
        return default_local_cmp_callee(tcx, tenv, did, inner_args, Some(inner_inst));
    }
    inner_did.as_local().map(|local| (local, inner_inst.args))
}

fn local_box_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    tenv: TypingEnv<'tcx>,
    did: DefId,
    gargs: ty::GenericArgsRef<'tcx>,
    resolved: Option<ty::Instance<'tcx>>,
) -> Option<(LocalDefId, ty::GenericArgsRef<'tcx>)> {
    if Some(did.krate) != ctfe::sysroot_core_crate(tcx)
        || ctfe::core_or_alloc_def_path(tcx, did).as_deref() != Some("core::clone::Clone::clone")
    {
        return None;
    }
    let self_ty = gargs.first()?.as_type()?;
    let pointee = classify::is_box_ty(tcx, self_ty)?;
    let ty::Adt(pa, _) = *pointee.kind() else { return None };
    if !pa.did().is_local()
        || classify::has_ty_blockers(tcx, pointee)
        || has_trivial_clone(tcx, tcx.mk_args(&[pointee.into()]))
    {
        return None;
    }
    let Some(ty::Instance { def: ty::InstanceKind::Item(impl_did), args: impl_args }) = resolved
    else {
        return None;
    };
    if ctfe::core_or_alloc_def_path(tcx, impl_did).as_deref()
        != Some("<alloc::boxed::Box<T, A> as core::clone::Clone>::clone")
        || !classify::is_global_alloc(tcx, impl_args, 1)
    {
        return None;
    }
    let clone_args = tcx.mk_args(&[pointee.into()]);
    let clone_inst = ty::Instance::try_resolve(tcx, tenv, did, clone_args).ok().flatten()?;
    let ty::InstanceKind::Item(clone_did) = clone_inst.def else { return None };
    clone_did.as_local().map(|local| (local, clone_inst.args))
}

fn record_local_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    rec: &mut anneal_corpus_scan::RawFunctionInput,
    eff: DefId,
    resolved_item: bool,
    check_args: ty::GenericArgsRef<'tcx>,
    dest_projected: bool,
    sp: Span,
) {
    rec.callees.insert(eff.as_local().expect("local callee").local_def_index.as_u32());
    if dest_projected {
        blk(rec, "proj_subslice_opaquecast_subtype_unwrap_binder");
    }
    if matches!(tcx.def_kind(eff), DefKind::Closure) {
        return blk(rec, "term_call_closure_or_fnptr");
    }
    let is_unsafe_fn = tcx.fn_sig(eff).instantiate_identity().skip_binder().safety().is_unsafe();
    if is_unsafe_trait_or_method(tcx, eff) {
        blk(rec, "item_unsafe_trait_or_impl");
        if is_unsafe_fn {
            uop(rec, UnsafeCls::FfiExternUnsafeFn, "item_unsafe_trait_or_impl", sp);
        }
    } else if is_unsafe_fn {
        uop(rec, UnsafeCls::FfiExternUnsafeFn, "term_call_intra_unsafe_fn_callee", sp);
    }
    // Concrete calls to generic local functions, trait impls, and forwarded
    // `CallNe`/`CallVia` targets monomorphize transitively in `rustc-capture`,
    // so only unmonomorphizable calls (unresolved or carrying type/const
    // params or aliases) stay blocked on `term_call_generic_callee`.
    let concrete_mono = resolved_item
        && !check_args.has_non_region_param()
        && !check_args.has_aliases()
        && !check_args.references_error();
    if (tcx.generics_of(eff).count() != 0 || !check_args.is_empty()) && !concrete_mono {
        blk(rec, "term_call_generic_callee");
    }
    if tcx.def_kind(eff).has_codegen_attrs() && has_unmodeled_codegen_attrs(tcx, eff) {
        blk(rec, "crate_gate_codegen_attrs");
    }
}

pub(super) fn walk_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
    tenv: TypingEnv<'tcx>,
    rec: &mut anneal_corpus_scan::RawFunctionInput,
    term: &mir::Terminator<'tcx>,
) {
    let mir::TerminatorKind::Call { func, args, destination: dest, target, .. } = &term.kind else {
        return;
    };
    let sp = term.source_info.span;
    let func_raw_ty = func.ty(body, tcx);
    let func_norm_ty = tcx
        .try_normalize_erasing_regions(tenv, ty::Unnormalized::new(func_raw_ty))
        .unwrap_or(func_raw_ty);
    if let ty::FnPtr(_, hdr) = *func_norm_ty.kind() {
        if target.is_none() {
            blk(rec, "term_call_diverging_other_unsupported");
            if hdr.safety().is_unsafe() {
                uop(rec, UnsafeCls::FfiExternUnsafeFn, "term_call_diverging_other_unsupported", sp);
            }
            return;
        }
        if !dest.projection.is_empty() {
            blk(rec, "proj_subslice_opaquecast_subtype_unwrap_binder");
        }
        let abi_ok = admitted_fn_ptr_abi(tcx, hdr.abi(), hdr.c_variadic()).is_some();
        if !abi_ok {
            blk(rec, "term_call_closure_or_fnptr");
        }
        if hdr.safety().is_unsafe() {
            let cid = if abi_ok {
                "term_call_intra_unsafe_fn_callee"
            } else {
                "term_call_closure_or_fnptr"
            };
            uop(rec, UnsafeCls::FfiExternUnsafeFn, cid, sp);
        }
        return;
    }
    let mir::Operand::Constant(co) = func else {
        return blk(rec, "term_call_closure_or_fnptr");
    };
    let zst = matches!(co.const_, mir::Const::Val(mir::ConstValue::ZeroSized, _));
    let ty::FnDef(did, gargs) = *co.const_.ty().kind() else {
        return blk(rec, "term_call_closure_or_fnptr");
    };
    if !zst {
        return blk(rec, "term_call_closure_or_fnptr");
    }
    let sig0 = tcx.fn_sig(did).instantiate_identity().skip_binder();
    let is_ffi = |d: DefId| {
        tcx.is_foreign_item(d)
            || !matches!(
                tcx.fn_sig(d).instantiate_identity().skip_binder().abi(),
                ExternAbi::Rust | ExternAbi::RustCall | ExternAbi::RustCold
            )
    };
    if target.is_none() {
        let core_p = (Some(did.krate) == ctfe::sysroot_core_crate(tcx) && !did.is_local())
            .then(|| ctfe::core_or_alloc_def_path(tcx, did))
            .flatten();
        let no_local_ph =
            !tcx.lang_items().iter().any(|(li, d)| d.is_local() && li == LangItem::PanicImpl);
        let path_ok = match core_p.as_deref() {
            Some("core::panicking::panic") => true,
            Some("core::panicking::panic_nounwind") => {
                tcx.sess.panic_strategy() == PanicStrategy::Abort
            }
            _ => false,
        };
        let panic_ok = no_local_ph
            && path_ok
            && gargs.is_empty()
            && args.len() == 1
            && dest.projection.is_empty()
            && body.local_decls[dest.local].ty.is_never()
            && matches!(args[0].node.ty(&body.local_decls, tcx).kind(), ty::Ref(_, t, Mutability::Not) if t.is_str());
        // Matches `extract/calls.rs#is_unreachable_unchecked_call`: capture
        // lowers this call to `Unreachable`, so it is an unsafe operation
        // whose undefined behavior is modeled, not a blocker.
        let unreachable_ok = core_p.as_deref() == Some("core::hint::unreachable_unchecked")
            && gargs.is_empty()
            && args.is_empty();
        if unreachable_ok {
            uop(rec, UnsafeCls::FfiExternUnsafeFn, "term_goto_return_unreachable", sp);
        } else if !panic_ok {
            blk(rec, "term_call_diverging_other_unsupported");
            if is_ffi(did) {
                uop(rec, UnsafeCls::FfiExternUnsafeFn, "term_call_extern_ffi", sp);
            } else if sig0.safety().is_unsafe() {
                uop(rec, UnsafeCls::FfiExternUnsafeFn, "term_call_diverging_other_unsupported", sp);
            }
        }
        return;
    }
    if is_ffi(did) {
        blk(rec, "term_call_extern_ffi");
        uop(rec, UnsafeCls::FfiExternUnsafeFn, "term_call_extern_ffi", sp);
        return;
    }
    let is_trait = tcx.trait_of_assoc(did).is_some();
    let resolved = (!gargs.has_param() && !gargs.has_aliases())
        .then(|| ty::Instance::try_resolve(tcx, tenv, did, gargs).ok().flatten())
        .flatten();
    let dest_proj = !dest.projection.is_empty();
    // Static `Fn::call`, `FnMut::call_mut`, and `FnOnce::call_once` calls on
    // resolved crate-local static closures (including `(Fn, FnMut)` reborrows
    // and drop-free `ClosureOnceShim` adapters) lower directly to the closure
    // body in `extract/closures.rs#closure_call`.
    if let Some(trait_did) = tcx.trait_of_assoc(did)
        && let Some(trait_kind) = tcx.fn_trait_kind_from_def_id(trait_did)
        && let Some(self_ty) = gargs.types().next()
        && let ty::Closure(closure_def, closure_args) = *self_ty.kind()
    {
        if dest_proj {
            blk(rec, "proj_subslice_opaquecast_subtype_unwrap_binder");
        }
        let mono = TypingEnv::fully_monomorphized();
        let norm_self = tcx
            .try_normalize_erasing_regions(mono, ty::Unnormalized::new(self_ty))
            .unwrap_or(self_ty);
        let ckind = closure_args.as_closure().kind_ty().to_opt_closure_kind();
        let has_ptr_or_ref = classify::ty_has_ptr_or_ref_leaf(tcx, norm_self, &mut Vec::new(), 0);
        let args_ok = args.len() == 2
            && !classify::mentions_closure(dest.ty(&body.local_decls, tcx).ty)
            && match *args[1].node.ty(&body.local_decls, tcx).kind() {
                ty::Tuple(elems) => {
                    matches!(args[1].node, mir::Operand::Move(_))
                        || (matches!(args[1].node, mir::Operand::Constant(_)) && elems.is_empty())
                }
                _ => false,
            };
        let resolved_ok = match (ckind, trait_kind, resolved) {
            (
                Some(ty::ClosureKind::Fn),
                ty::ClosureKind::Fn | ty::ClosureKind::FnMut,
                Some(ty::Instance { def: ty::InstanceKind::Item(d), .. }),
            )
            | (
                Some(ty::ClosureKind::FnMut),
                ty::ClosureKind::FnMut,
                Some(ty::Instance { def: ty::InstanceKind::Item(d), .. }),
            )
            | (
                Some(ty::ClosureKind::FnOnce),
                ty::ClosureKind::FnOnce,
                Some(ty::Instance { def: ty::InstanceKind::Item(d), .. }),
            ) => d == closure_def,
            (
                Some(ty::ClosureKind::Fn | ty::ClosureKind::FnMut),
                ty::ClosureKind::FnOnce,
                Some(ty::Instance {
                    def: ty::InstanceKind::ClosureOnceShim { call_once, track_caller: false },
                    args: rargs,
                }),
            ) => call_once == did && rargs.len() == 2,
            _ => false,
        };
        let closure_ok = classify::is_static_closure_def(tcx, closure_def)
            && !norm_self.has_non_region_param()
            && !norm_self.has_non_region_infer()
            && !norm_self.references_error()
            && !norm_self.needs_drop(tcx, mono)
            && norm_self.is_freeze(tcx, mono)
            && norm_self.is_unpin(tcx, mono)
            && !(has_ptr_or_ref && ckind != Some(ty::ClosureKind::FnOnce))
            && args_ok
            && resolved_ok;
        if closure_ok && let Some(local_def) = closure_def.as_local() {
            rec.callees.insert(local_def.local_def_index.as_u32());
            return;
        }
        return blk(rec, "term_call_closure_or_fnptr");
    }
    let eff = match resolved {
        Some(inst) => match inst.def {
            ty::InstanceKind::Item(d) => d,
            ty::InstanceKind::Virtual(..) => {
                blk(rec, "term_call_dyn_trait");
                blk(rec, "trait_objects_and_vtables");
                if sig0.safety().is_unsafe() || is_unsafe_trait_or_method(tcx, did) {
                    blk(rec, "item_unsafe_trait_or_impl");
                    if sig0.safety().is_unsafe() {
                        uop(rec, UnsafeCls::FfiExternUnsafeFn, "item_unsafe_trait_or_impl", sp);
                    }
                }
                return;
            }
            ty::InstanceKind::ClosureOnceShim { .. }
            | ty::InstanceKind::FnPtrShim(..)
            | ty::InstanceKind::FnPtrAddrShim(..) => return blk(rec, "term_call_closure_or_fnptr"),
            _ => inst.def_id(),
        },
        None => did,
    };
    let resolved_item =
        matches!(resolved, Some(ty::Instance { def: ty::InstanceKind::Item(_), .. }));
    if eff.is_local() {
        if is_trait && resolved.is_none() {
            if dest_proj {
                blk(rec, "proj_subslice_opaquecast_subtype_unwrap_binder");
            }
            if sig0.safety().is_unsafe() || is_unsafe_trait_or_method(tcx, did) {
                blk(rec, "item_unsafe_trait_or_impl");
                if sig0.safety().is_unsafe() {
                    uop(rec, UnsafeCls::FfiExternUnsafeFn, "item_unsafe_trait_or_impl", sp);
                }
            }
            return blk(rec, "term_call_generic_callee");
        }
        let local_trait = is_trait && eff != did;
        let check_args = if local_trait { resolved.map_or(gargs, |i| i.args) } else { gargs };
        return record_local_callee(tcx, rec, eff, resolved_item, check_args, dest_proj, sp);
    }
    if let Some((cmp_local, cmp_args)) = default_local_cmp_callee(tcx, tenv, did, gargs, resolved)
        .or_else(|| ref_forwarded_local_partial_eq(tcx, tenv, did, gargs, resolved))
    {
        return record_local_callee(tcx, rec, cmp_local.to_def_id(), true, cmp_args, dest_proj, sp);
    }
    if let Some((clone_local, clone_args)) = local_box_clone(tcx, tenv, did, gargs, resolved) {
        return record_local_callee(
            tcx,
            rec,
            clone_local.to_def_id(),
            true,
            clone_args,
            dest_proj,
            sp,
        );
    }
    let trait_level = ctfe::core_or_alloc_def_path(tcx, did).as_deref()
        == Some("core::cmp::PartialEq::ne")
        || matches!(
            ctfe::core_or_alloc_def_path(tcx, did).as_deref(),
            Some(
                "core::ops::index::Index::index"
                    | "core::ops::index::IndexMut::index_mut"
                    | "core::cmp::PartialEq::eq"
            )
        ) && gargs
            .first()
            .and_then(|a| a.as_type())
            .is_some_and(|t| matches!(t.kind(), ty::Slice(_) | ty::Array(..)));
    let (core_did, core_args) = if !trait_level
        && is_trait
        && ctfe::core_or_alloc_def_path(tcx, did).is_some()
        && let Some(inst) = resolved
    {
        (inst.def_id(), inst.args)
    } else {
        (did, gargs)
    };
    // Sysroot `core::cell::{Ref, RefMut}::map_split` lowers under
    // `--experimental-tree-borrows` and `-Cpanic=abort` for static local
    // closures and crate-local `FnDef` callbacks
    // (`extract/calls/cell_map_split.rs`).
    if matches!(
        ctfe::core_or_alloc_def_path(tcx, did).as_deref(),
        Some("core::cell::Ref::<'b, T>::map_split" | "core::cell::RefMut::<'b, T>::map_split")
    ) && tcx.sess.panic_strategy() == PanicStrategy::Abort
        && gargs.len() == 5
        && args.len() == 2
        && !classify::mentions_closure(dest.ty(&body.local_decls, tcx).ty)
        && let Some(f_ty) = gargs[4].as_type()
    {
        let mono = TypingEnv::fully_monomorphized();
        let f_norm =
            tcx.try_normalize_erasing_regions(mono, ty::Unnormalized::new(f_ty)).unwrap_or(f_ty);
        match *f_norm.kind() {
            ty::Closure(closure_def, closure_args) => {
                let ckind = closure_args.as_closure().kind_ty().to_opt_closure_kind();
                let has_ptr_or_ref =
                    classify::ty_has_ptr_or_ref_leaf(tcx, f_norm, &mut Vec::new(), 0);
                let ok = classify::is_static_closure_def(tcx, closure_def)
                    && !f_norm.has_non_region_param()
                    && !f_norm.has_non_region_infer()
                    && !f_norm.references_error()
                    && !f_norm.needs_drop(tcx, mono)
                    && f_norm.is_freeze(tcx, mono)
                    && f_norm.is_unpin(tcx, mono)
                    && !(has_ptr_or_ref && ckind != Some(ty::ClosureKind::FnOnce));
                if ok && let Some(local_def) = closure_def.as_local() {
                    if dest_proj {
                        blk(rec, "proj_subslice_opaquecast_subtype_unwrap_binder");
                    }
                    rec.callees.insert(local_def.local_def_index.as_u32());
                    return;
                }
            }
            ty::FnDef(fn_did, fn_args) if fn_did.is_local() => {
                return record_local_callee(tcx, rec, fn_did, true, fn_args, dest_proj, sp);
            }
            _ => {}
        }
    }
    if sysroot_special_call(tcx, tenv, did, gargs) {
        if dest_proj {
            blk(rec, "proj_subslice_opaquecast_subtype_unwrap_binder");
        }
        return;
    }
    match core_call_supported(tcx, tenv, body, args, core_did, core_args) {
        CoreCallOutcome::Supported(cid, uns) => {
            if dest_proj {
                blk(rec, "proj_subslice_opaquecast_subtype_unwrap_binder");
            }
            if uns {
                uop(rec, UnsafeCls::RawPtrDeref, cid, sp);
            }
            return;
        }
        CoreCallOutcome::CorePtrUnsupportedPointee => {
            if gargs.has_param() {
                blk(rec, "ty_param_const_generic");
            }
            blk(rec, "core_ptr_unsupported_pointee");
            if sig0.safety().is_unsafe() {
                uop(rec, UnsafeCls::RawPtrDeref, "core_ptr_unsupported_pointee", sp);
            }
            return;
        }
        CoreCallOutcome::Unsupported => {}
    }
    let np = |d| {
        rustc_middle::ty::print::with_no_trimmed_paths!(
            rustc_middle::ty::print::with_no_visible_paths!(tcx.def_path_str(d))
        )
    };
    let (ep, pp) = (np(eff), np(did));
    let ret_uop = |rec: &mut _, cls, id| {
        blk(rec, id);
        if sig0.safety().is_unsafe() {
            uop(rec, cls, id, sp);
        }
    };
    if ep.starts_with("core::sync::atomic")
        || ep.starts_with("std::thread")
        || ep.starts_with("std::sync")
    {
        return ret_uop(rec, UnsafeCls::FfiExternUnsafeFn, "std_atomics_and_threads");
    }
    if ep.starts_with("core::arch::")
        || ep.starts_with("core::core_arch::")
        || ep.contains("::simd::")
    {
        blk(rec, "std_simd_intrinsics_and_portable_simd");
        return uop(rec, UnsafeCls::FfiExternUnsafeFn, "std_simd_intrinsics_and_portable_simd", sp);
    }
    if ep.starts_with("core::intrinsics::transmute") || ep == "core::mem::transmute" {
        blk(rec, "cast_transmute_and_box_as_raw_ptr");
        return uop(rec, UnsafeCls::TransmutePtrIntCast, "cast_transmute_and_box_as_raw_ptr", sp);
    }
    if matches!(
        ctfe::core_or_alloc_def_path(tcx, eff).as_deref(),
        Some(
            "core::slice::raw::from_raw_parts"
                | "core::slice::raw::from_raw_parts_mut"
                | "core::slice::<impl [T]>::as_ptr"
                | "core::slice::<impl [T]>::as_mut_ptr"
        )
    ) {
        return ret_uop(rec, UnsafeCls::RawPtrDeref, "core_slice_as_ptr_from_raw_parts");
    }
    if ep.starts_with("core::ptr::") || pp.starts_with("core::ptr::") {
        return ret_uop(rec, UnsafeCls::RawPtrDeref, "core_ptr_ops_unmodeled");
    }
    if sig0.safety().is_unsafe() {
        uop(rec, UnsafeCls::FfiExternUnsafeFn, "term_call_external_crate", sp);
    }
    if tcx.def_kind(eff).has_codegen_attrs()
        && tcx.codegen_fn_attrs(eff).flags.contains(CodegenFnAttrFlags::TRACK_CALLER)
    {
        blk(rec, "term_call_track_caller");
    }
    if gargs.has_param() {
        blk(rec, "term_call_generic_callee");
    }
    blk(rec, "term_call_external_crate");
}
