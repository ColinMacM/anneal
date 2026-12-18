// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Classification of sysroot `core`/`alloc` callees into the closed
//! [`ir::CoreCallOp`] table, plus the argument-shape checks it uses.

use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::extract::Result;
use crate::extract::types::{current_aliasing_mode, ty, ty_in, ty_nested};
use crate::ir::{self, IntTy, IntWidth};

use super::{
    core_def_path, core_or_alloc_def_path, is_core_manually_drop_adt, is_core_slice_iter_adt,
    is_global_allocator, is_nonnull_ptr_ty, non_null_core_call_op, parse_core_cmp_ord_int_clamp,
    parse_core_num_impl_method, sysroot_core_crate, try_verify_sysroot_default_call,
    try_verify_sysroot_fmt_debug_call, try_verify_sysroot_fmt_write_str_call,
    try_verify_sysroot_ord_cmp_call,
    try_verify_sysroot_partial_eq_call,
};

/// Verify that `rustc`'s computed layout for `raw_ty` is sized and agrees in
/// byte size with `ir_ty`'s modeled Profile v2 layout.
fn verify_v2_layout_matches<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    path: &str,
    raw_ty: ty::Ty<'tcx>,
    ir_ty: &ir::Ty,
    kind: &str,
) -> Result<()> {
    let Some((expected_size, _)) = ir_ty.v2_layout() else {
        return Err(format!("unsupported {path} {kind} {ir_ty:?} lacks v2 layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for {raw_ty:?}: {err}"))?;
    if layout.is_unsized() || layout.size.bytes() as usize != expected_size {
        return Err(format!(
            "{path} {kind} layout (unsized={}, size={}) disagrees with \
             modeled size {expected_size} for {ir_ty:?}",
            layout.is_unsized(),
            layout.size.bytes(),
        ));
    }
    Ok(())
}

/// Translate `raw_ty` as a sized Profile v2 pointee type and verify that its
/// modeled Profile v2 size and alignment agree with `rustc`'s `layout_of`.
pub(in crate::extract) fn verify_pointee_v2_layout<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    path: &str,
) -> Result<ir::Ty> {
    let ty_ir = ty(tcx, raw_ty)?;
    if !ty_ir.is_sized() || !ty_ir.is_supported_v2_pointee() {
        return Err(format!("unsupported {path} pointee type {ty_ir:?}"));
    }
    let Some((expected_size, expected_align_log2)) = ty_ir.v2_layout() else {
        return Err(format!("unsupported {path} type {ty_ir:?} lacks v2 layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for {raw_ty:?}: {err}"))?;
    if layout.is_unsized()
        || layout.size.bytes() as usize != expected_size
        || layout.align.abi.bytes().trailing_zeros() != expected_align_log2
    {
        return Err(format!(
            "{path} layout (unsized={}, size={}, align_log2={}) disagrees with \
             modeled ({expected_size}, {expected_align_log2}) for {ty_ir:?}",
            layout.is_unsized(),
            layout.size.bytes(),
            layout.align.abi.bytes().trailing_zeros(),
        ));
    }
    Ok(ty_ir)
}

/// Classify sysroot `core::mem::ManuallyDrop::<T>::{new, into_inner}` and
/// `<core::mem::ManuallyDrop<T> as Deref/DerefMut>::{deref, deref_mut}` calls
/// into [`ir::CoreCallOp`], failing closed on unsupported payloads or other
/// `ManuallyDrop` methods (such as `ManuallyDrop::drop` and `take`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/manually_drop.rs#L165-L295
fn try_manually_drop_core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    // 1. Trait-level `<ManuallyDrop<T> as Deref/DerefMut>::{deref, deref_mut}`.
    if let Some(mutability) = match core_def_path(tcx, def_id).as_deref() {
        Some("core::ops::deref::Deref::deref" | "core::ops::Deref::deref") => {
            Some(ir::Mutability::Shared)
        }
        Some("core::ops::deref::DerefMut::deref_mut" | "core::ops::DerefMut::deref_mut") => {
            Some(ir::Mutability::Mut)
        }
        _ => None,
    } && let Some(self_raw) = fn_args.first().and_then(|a| a.as_type())
        && let ty::Adt(adt, adt_args) = *self_raw.kind()
        && adt_args.len() == 1
        && is_core_manually_drop_adt(tcx, adt)
    {
        let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) else {
            return Err(format!(
                "failed to resolve ManuallyDrop Deref impl for `{}`",
                tcx.def_path_str(def_id)
            ));
        };
        if inst.def_id().is_local() || Some(inst.def_id().krate) != sysroot_core_crate(tcx) {
            return Err(format!(
                "ManuallyDrop Deref resolved outside sysroot core: `{}`",
                tcx.def_path_str(inst.def_id())
            ));
        }
        let inner_raw = adt_args[0]
            .as_type()
            .ok_or_else(|| "missing ManuallyDrop inner type in Deref".to_string())?;
        let inner_raw = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
            .map_err(|_| format!("unnormalizable ManuallyDrop Deref inner type {inner_raw:?}"))?;
        let inner_ty = ty_nested(tcx, inner_raw)?;
        if !inner_ty.is_sized() || !inner_ty.is_owned_data() {
            return Err(format!(
                "unsupported ManuallyDrop Deref inner type {inner_ty:?}"
            ));
        }
        verify_v2_layout_matches(
            tcx,
            typing_env,
            "ManuallyDrop::deref",
            inner_raw,
            &inner_ty,
            "inner",
        )?;
        return Ok(Some(ir::CoreCallOp::ManuallyDropDeref {
            mutability,
            ty: inner_ty,
        }));
    }

    // 2. Inherent `core::mem::ManuallyDrop::<T>::{new, into_inner}`.
    if !def_id.is_local()
        && Some(def_id.krate) == sysroot_core_crate(tcx)
        && tcx.trait_of_assoc(def_id).is_none()
        && let Some(impl_did) = tcx.impl_of_assoc(def_id)
        && tcx
            .type_of(impl_did)
            .instantiate_identity()
            .skip_norm_wip()
            .ty_adt_def()
            .is_some_and(|adt| is_core_manually_drop_adt(tcx, adt))
    {
        let name = tcx.item_name(def_id);
        let is_new = match name.as_str() {
            "new" => true,
            "into_inner" => false,
            _ => return Ok(None),
        };
        let inner_raw = fn_args
            .first()
            .and_then(|a| a.as_type())
            .ok_or_else(|| format!("missing ManuallyDrop inner type in `{name}`"))?;
        let inner_raw = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
            .map_err(|_| format!("unnormalizable ManuallyDrop inner type {inner_raw:?}"))?;
        let inner_ty = ty_nested(tcx, inner_raw)?;
        if !inner_ty.is_sized()
            || (!inner_ty.is_owned_data() && !inner_ty.is_ptr_or_ref_struct_field_v2())
        {
            return Err(format!(
                "unsupported ManuallyDrop::{name} inner type {inner_ty:?}"
            ));
        }
        verify_v2_layout_matches(
            tcx,
            typing_env,
            "ManuallyDrop",
            inner_raw,
            &inner_ty,
            "inner",
        )?;
        return Ok(Some(if is_new {
            ir::CoreCallOp::ManuallyDropNew { ty: inner_ty }
        } else {
            ir::CoreCallOp::ManuallyDropIntoInner { ty: inner_ty }
        }));
    }

    Ok(None)
}

fn try_slice_iter_core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let validate_elem = |elem_raw: ty::Ty<'tcx>, context: &str| -> Result<ir::Ty> {
        let elem_raw = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(elem_raw))
            .map_err(|_| format!("unnormalizable slice::Iter element type in {context}"))?;
        let elem = ty(tcx, elem_raw)?;
        if !(elem.is_sized_no_ref()
            || elem.is_owned_data()
            || elem.is_shared_ref_struct_or_enum())
        {
            return Err(format!("unsupported {context} element type {elem:?}"));
        }
        verify_v2_layout_matches(tcx, typing_env, context, elem_raw, &elem, "element")?;
        Ok(elem)
    };

    if core_def_path(tcx, def_id).as_deref() == Some("core::slice::<impl [T]>::iter") {
        let elem_raw = fn_args
            .first()
            .and_then(|a| a.as_type())
            .ok_or_else(|| "missing slice element type in core::slice::<impl [T]>::iter".to_string())?;
        let elem = validate_elem(elem_raw, "core::slice::<impl [T]>::iter")?;
        return Ok(Some(ir::CoreCallOp::SliceIterNew { elem }));
    }

    let trait_item_did = tcx
        .opt_associated_item(def_id)
        .and_then(|item| item.trait_item_def_id())
        .unwrap_or(def_id);
    let Some(trait_item_path) = core_def_path(tcx, trait_item_did) else {
        return Ok(None);
    };

    if matches!(
        trait_item_path.as_str(),
        "core::iter::traits::collect::IntoIterator::into_iter"
            | "core::iter::IntoIterator::into_iter"
    ) {
        let sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args).skip_norm_wip();
        let sig = tcx.instantiate_bound_regions_with_erased(sig);
        let [self_raw] = sig.inputs() else {
            return Ok(None);
        };
        let self_norm = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(*self_raw))
            .unwrap_or(*self_raw);
        let elem_raw = match *self_norm.kind() {
            ty::Ref(_, inner, rustc_ast::Mutability::Not) => match *inner.kind() {
                ty::Slice(elem) => elem,
                _ => return Ok(None),
            },
            ty::Adt(adt, adt_args)
                if adt_args.len() == 2
                    && adt_args[0].as_region().is_some()
                    && is_core_slice_iter_adt(tcx, adt) =>
            {
                let Some(elem) = adt_args[1].as_type() else {
                    return Ok(None);
                };
                elem
            }
            _ => return Ok(None),
        };
        let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) else {
            return Err(format!(
                "failed to resolve slice IntoIterator::into_iter impl for `{}`",
                tcx.def_path_str(def_id)
            ));
        };
        if !matches!(inst.def, ty::InstanceKind::Item(did) if !did.is_local() && Some(did.krate) == sysroot_core_crate(tcx)) {
            return Err(format!(
                "slice IntoIterator::into_iter resolved outside sysroot core: `{}`",
                tcx.def_path_str(inst.def_id())
            ));
        }
        let elem = validate_elem(elem_raw, "core::iter::IntoIterator::into_iter")?;
        return Ok(Some(ir::CoreCallOp::SliceIterNew { elem }));
    }

    if matches!(
        trait_item_path.as_str(),
        "core::iter::traits::iterator::Iterator::next" | "core::iter::Iterator::next"
    ) {
        let sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args).skip_norm_wip();
        let sig = tcx.instantiate_bound_regions_with_erased(sig);
        let [arg_raw] = sig.inputs() else {
            return Ok(None);
        };
        let arg_norm = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(*arg_raw))
            .unwrap_or(*arg_raw);
        let ty::Ref(_, self_raw, rustc_ast::Mutability::Mut) = *arg_norm.kind() else {
            return Ok(None);
        };
        let self_norm = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(self_raw))
            .unwrap_or(self_raw);
        let ty::Adt(adt, adt_args) = *self_norm.kind() else {
            return Ok(None);
        };
        if adt_args.len() != 2
            || adt_args[0].as_region().is_none()
            || !is_core_slice_iter_adt(tcx, adt)
        {
            return Ok(None);
        }
        let Some(elem_raw) = adt_args[1].as_type() else {
            return Ok(None);
        };
        let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) else {
            return Err(format!(
                "failed to resolve slice::Iter Iterator::next impl for `{}`",
                tcx.def_path_str(def_id)
            ));
        };
        if !matches!(inst.def, ty::InstanceKind::Item(did) if !did.is_local() && Some(did.krate) == sysroot_core_crate(tcx)) {
            return Err(format!(
                "slice::Iter Iterator::next resolved outside sysroot core: `{}`",
                tcx.def_path_str(inst.def_id())
            ));
        }
        let elem = validate_elem(elem_raw, "core::slice::Iter::next")?;
        return Ok(Some(ir::CoreCallOp::SliceIterNext { elem }));
    }

    Ok(None)
}

/// Classify sysroot `core::sync::atomic` operations, `core::hint::spin_loop`,
/// and `core::result::Result::{is_ok, is_err}` into [`ir::CoreCallOp`].
/// Atomic operations and fences are admitted only under `--concurrent`
/// (`AliasingMode::ConcurrentV2`).
fn try_verify_sysroot_concurrent_or_result_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(path) = core_def_path(tcx, def_id) else {
        return Ok(None);
    };
    let is_concurrent = current_aliasing_mode() == ir::AliasingMode::ConcurrentV2;
    match path.as_str() {
        "core::sync::atomic::fence" if is_concurrent && fn_args.is_empty() => {
            return Ok(Some(ir::CoreCallOp::AtomicFence));
        }
        "core::sync::atomic::compiler_fence" if is_concurrent && fn_args.is_empty() => {
            return Ok(Some(ir::CoreCallOp::AtomicCompilerFence));
        }
        "core::hint::spin_loop" if fn_args.is_empty() => {
            return Ok(Some(ir::CoreCallOp::SpinLoop));
        }
        _ => {}
    }
    let Some(assoc) = tcx.opt_associated_item(def_id) else {
        return Ok(None);
    };
    let Some(impl_did) = assoc.impl_container(tcx) else {
        return Ok(None);
    };
    if tcx.impl_opt_trait_ref(impl_did).is_some()
        || !tcx.generics_of(def_id).own_params.is_empty()
    {
        return Ok(None);
    }
    let raw_self = tcx.type_of(impl_did).instantiate(tcx, fn_args);
    let self_ty = tcx
        .try_normalize_erasing_regions(typing_env, raw_self)
        .unwrap_or_else(|_| raw_self.skip_norm_wip());
    let ty::Adt(adt, adt_args) = self_ty.kind() else {
        return Ok(None);
    };
    let sym = assoc.name();
    let name = sym.as_str();
    if is_concurrent
        && adt_args.len() == 1
        && core_def_path(tcx, adt.did()).as_deref() == Some("core::sync::atomic::Atomic")
    {
        let inner_raw = adt_args.type_at(0);
        let inner = ty(tcx, inner_raw)?;
        if !inner.is_atomic_elem_v2() {
            return Err(format!("unsupported Atomic element type {inner:?} in `{path}`"));
        }
        verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner, "inner")?;
        verify_v2_layout_matches(tcx, typing_env, &path, self_ty, &inner, "Atomic self")?;
        let op = match name {
            "new" => ir::CoreCallOp::AtomicNew { inner },
            "load" => ir::CoreCallOp::AtomicLoad { inner },
            "store" => ir::CoreCallOp::AtomicStore { inner },
            "swap" => ir::CoreCallOp::AtomicSwap { inner },
            "compare_exchange" => ir::CoreCallOp::AtomicCompareExchange { inner },
            "compare_exchange_weak" => ir::CoreCallOp::AtomicCompareExchangeWeak { inner },
            "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or" | "fetch_xor" | "fetch_max"
            | "fetch_min" => {
                if !matches!(inner, ir::Ty::Int(_)) {
                    return Err(format!(
                        "unsupported non-integer Atomic RMW `{path}` on {inner:?}"
                    ));
                }
                match name {
                    "fetch_add" => ir::CoreCallOp::AtomicFetchAdd { inner },
                    "fetch_sub" => ir::CoreCallOp::AtomicFetchSub { inner },
                    "fetch_and" => ir::CoreCallOp::AtomicFetchAnd { inner },
                    "fetch_or" => ir::CoreCallOp::AtomicFetchOr { inner },
                    "fetch_xor" => ir::CoreCallOp::AtomicFetchXor { inner },
                    "fetch_max" => ir::CoreCallOp::AtomicFetchMax { inner },
                    "fetch_min" => ir::CoreCallOp::AtomicFetchMin { inner },
                    _ => unreachable!(),
                }
            }
            "as_ptr" => ir::CoreCallOp::AtomicAsPtr { inner },
            "get_mut" => ir::CoreCallOp::AtomicGetMut { inner },
            "into_inner" => ir::CoreCallOp::AtomicIntoInner { inner },
            _ => return Ok(None),
        };
        return Ok(Some(op));
    }
    if adt_args.len() == 2
        && core_def_path(tcx, adt.did()).as_deref() == Some("core::result::Result")
        && matches!(name, "is_ok" | "is_err")
    {
        let ok_ty = ty(tcx, adt_args.type_at(0))?;
        let err_ty = ty(tcx, adt_args.type_at(1))?;
        let op = match name {
            "is_ok" => ir::CoreCallOp::ResultIsOk { ok_ty, err_ty },
            "is_err" => ir::CoreCallOp::ResultIsErr { ok_ty, err_ty },
            _ => unreachable!(),
        };
        return Ok(Some(op));
    }
    Ok(None)
}

/// Map a returning call to a sysroot `core` or `alloc` function onto the
/// closed [`ir::CoreCallOp`] table, refusing every other callee.
///
/// The callee is identified by [`core_or_alloc_def_path`] (pinned to the
/// sysroot `alloc` or the authenticated sysroot `core`), after resolving a
/// `core`/`alloc` trait method to its impl, and the generic arguments select
/// the operand types. Each entry corresponds to one pinned `library/core`
/// definition; `ir::Body::try_new` checks argument and destination types,
/// and `Trusted.MirSemantics` states the operational semantics:
///
/// - `<[T]>::{len, is_empty, split_at, split_at_mut, as_ptr, as_mut_ptr}`,
///   `core::slice::{from_raw_parts, from_raw_parts_mut}`, and
///   `core::ops::index::{Index::index, IndexMut::index_mut}` on `[T]` and
///   `[T; N]` for `Range<usize>` and `RangeFrom<usize>` (mixing reference and
///   raw-pointer locals remains refused fail-closed under Profile v2
///   `NoAliasingV2` and is admitted under opt-in Profile v3 `TreeBorrowsV3`);
/// - `<[T]>::get_unchecked::<I>`
///   (`get_unchecked<I>(&self, index: I) -> &I::Output`), admitted for
///   `I = Range<usize>`, `RangeTo<usize>`, `RangeFrom<usize>` (over integer
///   slices `[Int]`), or `usize` (over sized ref-free elements,
///   `SliceIndex<[T]>` in `library/core/src/slice/index.rs`);
///   `get_unchecked_mut` is not captured;
/// - `<*const T>::{add, offset, sub, wrapping_offset, wrapping_add,
///   wrapping_sub, byte_offset, byte_add, byte_sub, wrapping_byte_offset,
///   wrapping_byte_add, wrapping_byte_sub, cast, is_null, is_aligned, read,
///   read_unaligned, copy_to, copy_to_nonoverlapping}`, `<*mut T>::{add,
///   offset, sub, wrapping_offset, wrapping_add, wrapping_sub, byte_offset,
///   byte_add, byte_sub, wrapping_byte_offset, wrapping_byte_add,
///   wrapping_byte_sub, cast, is_null, is_aligned, read, read_unaligned,
///   write, write_unaligned, copy_to, copy_to_nonoverlapping, copy_from,
///   copy_from_nonoverlapping, swap}`, `core::ptr::{null, null_mut}`,
///   `core::ptr::{slice_from_raw_parts, slice_from_raw_parts_mut}`,
///   `core::ptr::{read, read_unaligned, write, write_unaligned}`, and
///   `core::ptr::{copy, copy_nonoverlapping, swap}` (element-stride arithmetic
///   and `null`/`null_mut` require `T: Sized`, with matching Profile v2 layout
///   for arithmetic; byte-stride arithmetic admits sized and unsized `[T]` /
///   `str` pointees while preserving wide metadata;
///   `slice_from_raw_parts{,_mut}` constructs `*const [T]` / `*mut [T]`
///   preserving data address, provenance, and `len` metadata with no
///   dereference or validity checks; `cast::<U>` preserves address and
///   provenance for thin-to-thin and wide-to-thin slice casts to a sized
///   pointee `U`);
/// - `core::num` inherent integer methods `unchecked_sub` (`usize` only),
///   `is_multiple_of` / `next_multiple_of` / `div_ceil` / `next_power_of_two`
///   (unsigned), `checked_{add, mul, sub, shl}`, `saturating_{add, sub, mul}`,
///   `wrapping_{shl, shr}`, `rotate_{left, right}`, `leading_zeros`,
///   `count_ones`, `trailing_zeros`, `count_zeros`, `swap_bytes`,
///   `reverse_bits`, `{to, from}_{le, be}`, `overflowing_{add, sub, mul}`,
///   `{to, from}_{le, be, ne}_bytes`;
/// - `core::cmp::{min, max}` and `core::cmp::Ord::{min, max, clamp}` on
///   primitive integers, `core::mem::{replace, swap}`,
///   `core::mem::size_of` (sized Profile v2 layout types),
///   `core::mem::zeroed` (sized non-heap-handle Profile v2 types; fails closed
///   with `.unsupported` on invalid all-zero values),
///   `core::mem::size_of_val<T: ?Sized>(val: &T)`
///   (sized Profile v2 pointees plus unsized `str` and `[T]` over sized-no-ref
///   or owned-data elements whose layout matches `rustc`),
///   `core::str::<impl str>::as_bytes`,
///   `core::option::Option::<T>::{is_some, is_none, take, unwrap}`, and
///   structural `<[T; N] as core::cmp::PartialEq>::eq`.
///
/// It also maps the `Vec<T, Global>` and `Box<T, Global>` methods matched
/// below, whose contracts are stated in `Trusted.MirSemantics.AllocContracts`.
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L101-L138
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L639-L660
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L726-L760
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L1953-L1992
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/raw.rs#L124-L191
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/index.rs#L237-L616
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/mod.rs#L383-L405
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/index.rs#L73-L179
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L22-L35
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L48-L50
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L811-L832
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L1207-L1253
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L1332-L1337
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L22-L24
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L31-L33
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L909-L930
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L1299-L1385
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L1473-L1479
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L1598-L1603
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mod.rs#L530-L545
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mod.rs#L1812-L1824
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mod.rs#L2014-L2023
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/uint_macros.rs#L84-L4085
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/int_macros.rs#L76-L3887
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L1034-L1078
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/mod.rs#L373-L932
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/str/mod.rs#L498-L501
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L632-L1903
///
/// Disjointness invariant for `--exclude-trait`: every admitted `core_call_op`
/// must remain free of trait dispatch into crate-local excluded impls; adding
/// any new `core`/`alloc` op whose bounds or body can invoke a trait method
/// must be checked against `ExclusionIndex::check_fn_ty` (which also rejects
/// non-local `FnDef`s whose elaborated `predicates_of` mention an excluded
/// trait or supertrait).
pub(in crate::extract) fn core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<ir::CoreCallOp> {
    if let Some(op) =
        try_verify_sysroot_concurrent_or_result_call(tcx, typing_env, def_id, fn_args)?
    {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_default_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_partial_eq_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_ord_cmp_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_manually_drop_core_call_op(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_slice_iter_core_call_op(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_fmt_write_str_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_fmt_debug_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    // `Index`/`IndexMut` on slices, `PartialEq::eq` on arrays, and every
    // `PartialEq::ne` are classified below by their trait method and generic
    // arguments. Resolving them would yield `core` impl paths that the closed
    // table does not list.
    let trait_level = core_or_alloc_def_path(tcx, def_id).as_deref()
        == Some("core::cmp::PartialEq::ne")
        || matches!(
            core_or_alloc_def_path(tcx, def_id).as_deref(),
            Some(
                "core::ops::index::Index::index"
                    | "core::ops::index::IndexMut::index_mut"
                    | "core::cmp::PartialEq::eq"
            )
        ) && fn_args
            .first()
            .and_then(|a| a.as_type())
            .is_some_and(|t| matches!(t.kind(), ty::Slice(_) | ty::Array(..)));
    let (def_id, fn_args) = if !trait_level
        && tcx.trait_of_assoc(def_id).is_some()
        && core_or_alloc_def_path(tcx, def_id).is_some()
    {
        if let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
            (inst.def_id(), inst.args)
        } else {
            (def_id, fn_args)
        }
    } else {
        (def_id, fn_args)
    };
    let Some(path) = core_or_alloc_def_path(tcx, def_id) else {
        return Err(format!(
            "external call to non-core/non-alloc def `{}` is unsupported",
            tcx.def_path_str(def_id)
        ));
    };
    let usize_int = IntTy {
        width: IntWidth::Isize,
        signed: false,
    };
    let usize_ty = ir::Ty::Int(usize_int);
    if let Some((ity, method)) = parse_core_num_impl_method(path.as_str()) {
        return match method {
            "is_multiple_of" if !ity.signed => Ok(ir::CoreCallOp::NumIsMultipleOf(ity)),
            "next_multiple_of" if !ity.signed => Ok(ir::CoreCallOp::NumNextMultipleOf(ity)),
            "div_ceil" if !ity.signed => Ok(ir::CoreCallOp::NumDivCeil(ity)),
            "checked_add" => Ok(ir::CoreCallOp::NumCheckedAdd(ity)),
            "checked_mul" => Ok(ir::CoreCallOp::NumCheckedMul(ity)),
            "checked_sub" => Ok(ir::CoreCallOp::NumCheckedSub(ity)),
            "checked_shl" => Ok(ir::CoreCallOp::NumCheckedShl(ity)),
            "saturating_add" => Ok(ir::CoreCallOp::NumSaturatingAdd(ity)),
            "saturating_sub" => Ok(ir::CoreCallOp::NumSaturatingSub(ity)),
            "saturating_mul" => Ok(ir::CoreCallOp::NumSaturatingMul(ity)),
            "wrapping_shl" => Ok(ir::CoreCallOp::NumWrappingShl(ity)),
            "wrapping_shr" => Ok(ir::CoreCallOp::NumWrappingShr(ity)),
            "rotate_left" => Ok(ir::CoreCallOp::NumRotateLeft(ity)),
            "rotate_right" => Ok(ir::CoreCallOp::NumRotateRight(ity)),
            "leading_zeros" => Ok(ir::CoreCallOp::NumLeadingZeros(ity)),
            "count_ones" => Ok(ir::CoreCallOp::NumCountOnes(ity)),
            "trailing_zeros" => Ok(ir::CoreCallOp::NumTrailingZeros(ity)),
            "count_zeros" => Ok(ir::CoreCallOp::NumCountZeros(ity)),
            "swap_bytes" => Ok(ir::CoreCallOp::NumSwapBytes(ity)),
            "reverse_bits" => Ok(ir::CoreCallOp::NumReverseBits(ity)),
            "to_le" => Ok(ir::CoreCallOp::NumToLe(ity)),
            "from_le" => Ok(ir::CoreCallOp::NumFromLe(ity)),
            "to_be" => Ok(ir::CoreCallOp::NumToBe(ity)),
            "from_be" => Ok(ir::CoreCallOp::NumFromBe(ity)),
            "next_power_of_two" if !ity.signed => Ok(ir::CoreCallOp::NumNextPowerOfTwo(ity)),
            "is_power_of_two" if !ity.signed => Ok(ir::CoreCallOp::NumIsPowerOfTwo(ity)),
            "overflowing_add" => Ok(ir::CoreCallOp::NumOverflowingAdd(ity)),
            "overflowing_sub" => Ok(ir::CoreCallOp::NumOverflowingSub(ity)),
            "overflowing_mul" => Ok(ir::CoreCallOp::NumOverflowingMul(ity)),
            "unchecked_sub" if ity == usize_int => Ok(ir::CoreCallOp::UsizeUncheckedSub),
            "to_le_bytes" => Ok(ir::CoreCallOp::IntToLeBytes { int_ty: ity }),
            "from_le_bytes" => Ok(ir::CoreCallOp::IntFromLeBytes { int_ty: ity }),
            "to_be_bytes" => Ok(ir::CoreCallOp::IntToBeBytes { int_ty: ity }),
            "from_be_bytes" => Ok(ir::CoreCallOp::IntFromBeBytes { int_ty: ity }),
            "to_ne_bytes" => Ok(ir::CoreCallOp::IntToNeBytes { int_ty: ity }),
            "from_ne_bytes" => Ok(ir::CoreCallOp::IntFromNeBytes { int_ty: ity }),
            _ => Err(format!("unsupported core call `{path}`")),
        };
    }
    if let Some(ity) = parse_core_cmp_ord_int_clamp(path.as_str()) {
        return Ok(ir::CoreCallOp::CmpClamp(ity));
    }
    if let Some(op) = non_null_core_call_op(tcx, &path, fn_args) {
        return op;
    }
    match path.as_str() {
        "core::slice::<impl [T]>::len"
        | "core::ptr::const_ptr::<impl *const [T]>::len"
        | "core::ptr::mut_ptr::<impl *mut [T]>::len" => Ok(ir::CoreCallOp::SliceLen),
        "core::slice::<impl [T]>::get" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            let idx_ty = fn_args
                .get(1)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing index type argument in {path}"))?;
            let elem = ty(tcx, elem_ty)?;
            if !(elem.is_sized_no_ref()
                || elem.is_owned_data()
                || elem.is_shared_ref_struct_or_enum())
            {
                return Err(format!("unsupported slice::get element type {elem:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, elem_ty, &elem, "element")?;
            match ty(tcx, idx_ty)? {
                ir::Ty::Int(ity) if ity == usize_int => Ok(ir::CoreCallOp::SliceGet { elem }),
                other => Err(format!("unsupported slice::get index type {other:?}")),
            }
        }
        "core::slice::<impl [T]>::get_unchecked" => {
            let idx_ty = fn_args
                .get(1)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing index type argument in {path}"))?;
            match ty(tcx, idx_ty)? {
                ir::Ty::RangeTo { elem: e } if *e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedRangeTo)
                }
                ir::Ty::RangeFrom { elem: e } if *e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedRangeFrom)
                }
                ir::Ty::Range { elem: e } if *e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedRange)
                }
                ir::Ty::Int(ity) if ity == usize_int => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedIndex)
                }
                other => Err(format!(
                    "unsupported get_unchecked index type {other:?}"
                )),
            }
        }
        "core::slice::<impl [T]>::is_empty" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            Ok(ir::CoreCallOp::SliceIsEmpty {
                elem: ty(tcx, elem_ty)?,
            })
        }
        "core::slice::<impl [T]>::split_at" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            Ok(ir::CoreCallOp::SliceSplitAt {
                mutability: ir::Mutability::Shared,
                elem: ty(tcx, elem_ty)?,
            })
        }
        "core::slice::<impl [T]>::split_at_mut" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            Ok(ir::CoreCallOp::SliceSplitAt {
                mutability: ir::Mutability::Mut,
                elem: ty(tcx, elem_ty)?,
            })
        }
        "core::slice::<impl [T]>::as_ptr" | "core::slice::<impl [T]>::as_mut_ptr" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            let elem = verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?;
            Ok(if path.ends_with("::as_mut_ptr") {
                ir::CoreCallOp::SliceAsMutPtr { elem }
            } else {
                ir::CoreCallOp::SliceAsPtr { elem }
            })
        }
        "core::slice::raw::from_raw_parts"
        | "core::slice::from_raw_parts"
        | "core::slice::raw::from_raw_parts_mut"
        | "core::slice::from_raw_parts_mut" => {
            let mut type_args = fn_args.types();
            let elem_ty = type_args
                .next()
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            if type_args.next().is_some() {
                return Err(format!("unexpected extra type arguments in {path}"));
            }
            let elem = verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?;
            Ok(if path.ends_with("_mut") {
                ir::CoreCallOp::SliceFromRawPartsMut { elem }
            } else {
                ir::CoreCallOp::SliceFromRawParts { elem }
            })
        }
        "core::ops::index::Index::index" | "core::ops::index::IndexMut::index_mut" => {
            let mutability = if path == "core::ops::index::IndexMut::index_mut" {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let self_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let idx_ty = fn_args
                .get(1)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Idx type argument in {path}"))?;
            match (ty(tcx, self_ty)?, ty(tcx, idx_ty)?) {
                (ir::Ty::Slice { elem } | ir::Ty::Array { elem, .. }, ir::Ty::Range { elem: idx_e })
                    if *idx_e == usize_ty =>
                {
                    Ok(ir::CoreCallOp::SliceIndexRange {
                        mutability,
                        elem: *elem,
                    })
                }
                (
                    ir::Ty::Slice { elem } | ir::Ty::Array { elem, .. },
                    ir::Ty::RangeFrom { elem: idx_e },
                ) if *idx_e == usize_ty => Ok(ir::CoreCallOp::SliceIndexRangeFrom {
                    mutability,
                    elem: *elem,
                }),
                (s_ty, i_ty) => Err(format!(
                    "unsupported {path} receiver/index types ({s_ty:?}, {i_ty:?})"
                )),
            }
        }
        "core::cmp::min"
        | "core::cmp::max"
        | "core::cmp::Ord::min"
        | "core::cmp::Ord::max" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            match &ty(tcx, arg_ty)? {
                ir::Ty::Int(ity) => Ok(if path.ends_with("::min") {
                    ir::CoreCallOp::CmpMin(*ity)
                } else {
                    ir::CoreCallOp::CmpMax(*ity)
                }),
                ir::Ty::Struct(sty)
                    if matches!(sty.fields(), [ir::Ty::Int(_)])
                        && tcx
                            .get_diagnostic_item(rustc_span::sym::Ord)
                            .and_then(|ord_trait| {
                                tcx.associated_items(ord_trait)
                                    .in_definition_order()
                                    .find(|it| it.name().as_str() == "cmp")
                                    .map(|it| it.def_id)
                            })
                            .and_then(|cmp_did| {
                                ty::Instance::try_resolve(
                                    tcx,
                                    typing_env,
                                    cmp_did,
                                    tcx.mk_args(&[arg_ty.into()]),
                                )
                                .ok()
                                .flatten()
                            })
                            .and_then(|inst| tcx.impl_of_assoc(inst.def_id()))
                            .is_some_and(|impl_did| tcx.is_automatically_derived(impl_did)) =>
                {
                    let ir::Ty::Int(ity) = sty.fields()[0] else {
                        unreachable!()
                    };
                    Ok(if path.ends_with("::min") {
                        ir::CoreCallOp::CmpMin(ity)
                    } else {
                        ir::CoreCallOp::CmpMax(ity)
                    })
                }
                other => Err(format!("unsupported {path} integer type {other:?}")),
            }
        }
        "core::cmp::Ord::clamp" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            match ty(tcx, arg_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::CmpClamp(ity)),
                other => Err(format!("unsupported {path} integer type {other:?}")),
            }
        }
        "core::mem::replace" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            Ok(ir::CoreCallOp::MemReplace {
                ty: ty(tcx, arg_ty)?,
            })
        }
        "core::mem::swap" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            Ok(ir::CoreCallOp::MemSwap {
                ty: ty(tcx, arg_ty)?,
            })
        }
        "core::mem::size_of" | "core::mem::zeroed" => {
            let is_zeroed = path == "core::mem::zeroed";
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            let ty_ir = ty(tcx, arg_ty)?;
            // `ty` admits a top-level `NonNull<T>` as `*mut T`, whose
            // all-zero value (null) the model would accept; `rustc`'s
            // `assert_zero_valid` aborts instead, so refuse it.
            if is_zeroed && is_nonnull_ptr_ty(tcx, arg_ty) {
                return Err(format!("unsupported {path} type {arg_ty:?}: null NonNull"));
            }
            if !ty_ir.is_sized()
                || !ty_ir.is_supported_v2_local()
                || (is_zeroed
                    && (ty_ir.has_heap_handle_v2() || ty_ir.has_overflow_pair_v2()))
            {
                return Err(format!("unsupported {path} type {ty_ir:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, arg_ty, &ty_ir, "type")?;
            Ok(if is_zeroed {
                ir::CoreCallOp::MemZeroed { ty: ty_ir }
            } else {
                ir::CoreCallOp::MemSizeOf { ty: ty_ir }
            })
        }
        "core::mem::size_of_val" | "core::mem::align_of_val" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            let pt_ir = ty(tcx, arg_ty)?;
            match (arg_ty.kind(), &pt_ir) {
                (ty::Dynamic(..), ir::Ty::DynTrait { .. }) | (ty::Str, ir::Ty::Str) => {}
                (ty::Slice(elem_raw), ir::Ty::Slice { elem }) => {
                    if !elem.is_sized_no_ref() && !elem.is_owned_data() {
                        return Err(format!(
                            "unsupported {path} slice element type {elem:?}"
                        ));
                    }
                    verify_v2_layout_matches(
                        tcx,
                        typing_env,
                        &path,
                        *elem_raw,
                        elem,
                        "slice element",
                    )?;
                }
                _ => {
                    if !pt_ir.is_sized()
                        || (!pt_ir.is_supported_v2_pointee() && !pt_ir.is_owned_data())
                    {
                        return Err(format!("unsupported {path} pointee type {pt_ir:?}"));
                    }
                    verify_v2_layout_matches(tcx, typing_env, &path, arg_ty, &pt_ir, "pointee")?;
                }
            }
            if path == "core::mem::size_of_val" {
                Ok(ir::CoreCallOp::MemSizeOfVal { pointee: pt_ir })
            } else {
                Ok(ir::CoreCallOp::MemAlignOfVal { pointee: pt_ir })
            }
        }
        "core::str::<impl str>::as_bytes" => Ok(ir::CoreCallOp::StrAsBytes),
        "core::intrinsics::simd::simd_splat"
        | "core::core_simd::vector::Simd::<T, N>::splat"
        | "core::simd::Simd::<T, N>::splat" => {
            let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
            let sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| format!("failed to normalize `{path}` signature"))?;
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            let [lane_raw] = sig.inputs() else {
                return Err(format!("unexpected arity in {path}"));
            };
            let simd_raw = sig.output();
            let simd_ir = ty(tcx, simd_raw)?;
            let lane_ir = ty(tcx, *lane_raw)?;
            let ir::Ty::Simd { elem, lanes, align_log2 } = &simd_ir else {
                return Err(format!("unsupported SIMD return type {simd_ir:?} in {path}"));
            };
            if !ir::simd_admitted(*elem, *lanes, *align_log2) || lane_ir != elem.to_ty() {
                return Err(format!(
                    "mismatched lane type {lane_ir:?} for {simd_ir:?} in {path}"
                ));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, simd_raw, &simd_ir, "simd")?;
            Ok(ir::CoreCallOp::SimdSplat { ty: simd_ir })
        }
        "core::core_simd::vector::Simd::<T, N>::from_array"
        | "core::simd::Simd::<T, N>::from_array" => {
            let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
            let sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| format!("failed to normalize `{path}` signature"))?;
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            let [arr_raw] = sig.inputs() else {
                return Err(format!("unexpected arity in {path}"));
            };
            let simd_raw = sig.output();
            let simd_ir = ty(tcx, simd_raw)?;
            let arr_ir = ty(tcx, *arr_raw)?;
            let ir::Ty::Simd { elem, lanes, align_log2 } = &simd_ir else {
                return Err(format!("unsupported SIMD return type {simd_ir:?} in {path}"));
            };
            let expected_arr = ir::Ty::Array {
                elem: Box::new(elem.to_ty()),
                len: *lanes,
            };
            if !ir::simd_admitted(*elem, *lanes, *align_log2) || arr_ir != expected_arr {
                return Err(format!(
                    "mismatched array type {arr_ir:?} for {simd_ir:?} in {path}"
                ));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, simd_raw, &simd_ir, "simd")?;
            verify_v2_layout_matches(tcx, typing_env, &path, *arr_raw, &arr_ir, "array")?;
            Ok(ir::CoreCallOp::SimdFromArray { ty: simd_ir })
        }
        "core::core_simd::vector::Simd::<T, N>::to_array"
        | "core::simd::Simd::<T, N>::to_array" => {
            let bound_sig = tcx.fn_sig(def_id).instantiate(tcx, fn_args);
            let sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| format!("failed to normalize `{path}` signature"))?;
            let sig = tcx.instantiate_bound_regions_with_erased(sig);
            let [simd_raw] = sig.inputs() else {
                return Err(format!("unexpected arity in {path}"));
            };
            let arr_raw = sig.output();
            let simd_ir = ty(tcx, *simd_raw)?;
            let arr_ir = ty(tcx, arr_raw)?;
            let ir::Ty::Simd { elem, lanes, align_log2 } = &simd_ir else {
                return Err(format!("unsupported SIMD input type {simd_ir:?} in {path}"));
            };
            let expected_arr = ir::Ty::Array {
                elem: Box::new(elem.to_ty()),
                len: *lanes,
            };
            if !ir::simd_admitted(*elem, *lanes, *align_log2) || arr_ir != expected_arr {
                return Err(format!(
                    "mismatched array type {arr_ir:?} for {simd_ir:?} in {path}"
                ));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, *simd_raw, &simd_ir, "simd")?;
            verify_v2_layout_matches(tcx, typing_env, &path, arr_raw, &arr_ir, "array")?;
            Ok(ir::CoreCallOp::SimdToArray { ty: simd_ir })
        }
        "core::ptr::const_ptr::<impl *const T>::cast" => Ok(ir::CoreCallOp::PtrCast {
            mutability: ir::Mutability::Shared,
        }),
        "core::ptr::mut_ptr::<impl *mut T>::cast" => Ok(ir::CoreCallOp::PtrCast {
            mutability: ir::Mutability::Mut,
        }),
        "core::option::Option::<T>::is_some" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionIsSome {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::option::Option::<T>::is_none" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionIsNone {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::option::Option::<T>::take" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionTake {
                inner: ty(tcx, inner_ty)?,
            })
        }
        // `?`: `Try::branch` and `FromResidual::from_residual` on `Result` and
        // `Option`, resolved to their `core` impls, whose generic arguments
        // are the impls' (`[T, E]` for `impl<T, E> Try for Result<T, E>`;
        // `[T, E, F]` with `F: From<E>` for the impl of
        // `FromResidual<Result<Infallible, E>>` on `Result<T, F>`; and `[T]`
        // for the `Option<T>` impls).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L2167-L2198
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L2769-L2798
        "<core::result::Result<T, E> as core::ops::try_trait::Try>::branch" => {
            let arg = |i: usize| {
                fn_args
                    .get(i)
                    .and_then(|a| a.as_type())
                    .ok_or_else(|| format!("missing type argument {i} in {path}"))
            };
            Ok(ir::CoreCallOp::TryBranchResult {
                ok: ty(tcx, arg(0)?)?,
                err: ty(tcx, arg(1)?)?,
            })
        }
        "<core::option::Option<T> as core::ops::try_trait::Try>::branch" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::TryBranchOption {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "<core::result::Result<T, F> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, E>>>::from_residual" => {
            let arg = |i: usize| {
                fn_args
                    .get(i)
                    .and_then(|a| a.as_type())
                    .ok_or_else(|| format!("missing type argument {i} in {path}"))
            };
            let (ok_raw, err_raw, out_err_raw) = (arg(0)?, arg(1)?, arg(2)?);
            // `Err(From::from(e))` is modeled only for the identity `From`
            // (`impl<T> From<T> for T`), when both error types are the same.
            if err_raw != out_err_raw {
                return Err(format!(
                    "`?` converting `{err_raw:?}` into `{out_err_raw:?}` with `From` is unsupported"
                ));
            }
            Ok(ir::CoreCallOp::FromResidualResult {
                ok: ty(tcx, ok_raw)?,
                err: ty(tcx, err_raw)?,
            })
        }
        "<core::option::Option<T> as core::ops::try_trait::FromResidual<core::option::Option<core::convert::Infallible>>>::from_residual" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::FromResidualOption {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::num::nonzero::NonZero::<T>::get" | "core::num::NonZero::<T>::get" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing NonZero element type in {path}"))?;
            match ty(tcx, elem_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::NonZeroGet(ity)),
                other => Err(format!("unsupported NonZero element type {other:?} in {path}")),
            }
        }
        "core::num::nonzero::NonZero::<T>::new" | "core::num::NonZero::<T>::new" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing NonZero element type in {path}"))?;
            match ty(tcx, elem_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::NonZeroNew(ity)),
                other => Err(format!("unsupported NonZero element type {other:?} in {path}")),
            }
        }
        "core::num::nonzero::NonZero::<T>::new_unchecked"
        | "core::num::NonZero::<T>::new_unchecked" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing NonZero element type in {path}"))?;
            match ty(tcx, elem_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::NonZeroNewUnchecked(ity)),
                other => Err(format!("unsupported NonZero element type {other:?} in {path}")),
            }
        }
        "core::option::Option::<T>::unwrap" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionUnwrap {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::option::Option::<T>::unwrap_or" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionUnwrapOr {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::option::Option::<T>::ok_or" => {
            let ok_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option ok type in {path}"))?;
            let err_ty = fn_args
                .get(1)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option err type in {path}"))?;
            Ok(ir::CoreCallOp::OptionOkOr {
                ok: ty(tcx, ok_ty)?,
                err: ty(tcx, err_ty)?,
            })
        }
        p if p.starts_with("core::convert::num::<impl core::convert::From<")
            || p == "core::convert::<impl core::convert::From<T> for T>::from"
            || p == "core::convert::<impl core::convert::Into<U> for T>::into"
            || p == "<T as core::convert::Into<U>>::into" =>
        {
            let sig = tcx.instantiate_bound_regions_with_erased(tcx.normalize_erasing_regions(
                typing_env,
                tcx.fn_sig(def_id).instantiate(tcx, fn_args),
            ));
            let [src_raw] = sig.inputs() else {
                return Err(format!("unexpected arity in {path}"));
            };
            let src_ir = ty(tcx, *src_raw)?;
            let dst_ir = ty(tcx, sig.output())?;
            match (src_ir, dst_ir) {
                (ir::Ty::Int(src), ir::Ty::Int(dst)) => {
                    Ok(ir::CoreCallOp::IntFromInt { src, dst })
                }
                (ir::Ty::Bool, ir::Ty::Int(dst)) => Ok(ir::CoreCallOp::IntFromBool { dst }),
                (src, dst) => Err(format!(
                    "unsupported core/alloc call `{path}` ({src:?} -> {dst:?})"
                )),
            }
        }
        "core::f32::<impl f32>::abs" => Ok(ir::CoreCallOp::FloatAbs { width: ir::FloatWidth::F32 }),
        "core::f64::<impl f64>::abs" => Ok(ir::CoreCallOp::FloatAbs { width: ir::FloatWidth::F64 }),
        "core::f32::<impl f32>::to_bits" => {
            Ok(ir::CoreCallOp::FloatToBits { width: ir::FloatWidth::F32 })
        }
        "core::f64::<impl f64>::to_bits" => {
            Ok(ir::CoreCallOp::FloatToBits { width: ir::FloatWidth::F64 })
        }
        "core::f32::<impl f32>::from_bits" => {
            Ok(ir::CoreCallOp::FloatFromBits { width: ir::FloatWidth::F32 })
        }
        "core::f64::<impl f64>::from_bits" => {
            Ok(ir::CoreCallOp::FloatFromBits { width: ir::FloatWidth::F64 })
        }
        "core::f32::<impl f32>::min" => Ok(ir::CoreCallOp::FloatMin { width: ir::FloatWidth::F32 }),
        "core::f64::<impl f64>::min" => Ok(ir::CoreCallOp::FloatMin { width: ir::FloatWidth::F64 }),
        "core::f32::<impl f32>::max" => Ok(ir::CoreCallOp::FloatMax { width: ir::FloatWidth::F32 }),
        "core::f64::<impl f64>::max" => Ok(ir::CoreCallOp::FloatMax { width: ir::FloatWidth::F64 }),
        "core::f32::<impl f32>::clamp" => {
            Ok(ir::CoreCallOp::FloatClamp { width: ir::FloatWidth::F32 })
        }
        "core::f64::<impl f64>::clamp" => {
            Ok(ir::CoreCallOp::FloatClamp { width: ir::FloatWidth::F64 })
        }
        "core::f32::<impl f32>::next_down" => {
            Ok(ir::CoreCallOp::FloatNextDown { width: ir::FloatWidth::F32 })
        }
        "core::f64::<impl f64>::next_down" => {
            Ok(ir::CoreCallOp::FloatNextDown { width: ir::FloatWidth::F64 })
        }
        "core::f32::<impl f32>::next_up" => {
            Ok(ir::CoreCallOp::FloatNextUp { width: ir::FloatWidth::F32 })
        }
        "core::f64::<impl f64>::next_up" => {
            Ok(ir::CoreCallOp::FloatNextUp { width: ir::FloatWidth::F64 })
        }
        "core::f32::<impl f32>::copysign" => {
            Ok(ir::CoreCallOp::FloatCopysign { width: ir::FloatWidth::F32 })
        }
        "core::f64::<impl f64>::copysign" => {
            Ok(ir::CoreCallOp::FloatCopysign { width: ir::FloatWidth::F64 })
        }
        "core::ptr::const_ptr::<impl *const T>::add" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrAdd {
                mutability: ir::Mutability::Shared,
                pointee: ty(tcx, pt)?,
            })
        }
        "core::ptr::mut_ptr::<impl *mut T>::add" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrAdd {
                mutability: ir::Mutability::Mut,
                pointee: ty(tcx, pt)?,
            })
        }
        "core::ptr::const_ptr::<impl *const T>::offset"
        | "core::ptr::mut_ptr::<impl *mut T>::offset"
        | "core::ptr::const_ptr::<impl *const T>::sub"
        | "core::ptr::mut_ptr::<impl *mut T>::sub"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_offset"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_offset"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_add"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_add"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_sub"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_sub" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            let pointee = ty(tcx, pt)?;
            verify_v2_layout_matches(tcx, typing_env, &path, pt, &pointee, "pointee")?;
            let method = path.rsplit("::").next().unwrap_or("");
            match method {
                "offset" => Ok(ir::CoreCallOp::PtrOffset { mutability, pointee }),
                "sub" => Ok(ir::CoreCallOp::PtrSub { mutability, pointee }),
                "wrapping_offset" => {
                    Ok(ir::CoreCallOp::PtrWrappingOffset { mutability, pointee })
                }
                "wrapping_add" => Ok(ir::CoreCallOp::PtrWrappingAdd { mutability, pointee }),
                "wrapping_sub" => Ok(ir::CoreCallOp::PtrWrappingSub { mutability, pointee }),
                _ => unreachable!("matched exact ptr element-arithmetic paths"),
            }
        }
        "core::ptr::const_ptr::<impl *const T>::byte_offset"
        | "core::ptr::mut_ptr::<impl *mut T>::byte_offset"
        | "core::ptr::const_ptr::<impl *const T>::byte_add"
        | "core::ptr::mut_ptr::<impl *mut T>::byte_add"
        | "core::ptr::const_ptr::<impl *const T>::byte_sub"
        | "core::ptr::mut_ptr::<impl *mut T>::byte_sub"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_byte_offset"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_byte_offset"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_byte_add"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_byte_add"
        | "core::ptr::const_ptr::<impl *const T>::wrapping_byte_sub"
        | "core::ptr::mut_ptr::<impl *mut T>::wrapping_byte_sub" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            let pointee = ty(tcx, pt)?;
            let method = path.rsplit("::").next().unwrap_or("");
            match method {
                "byte_offset" => Ok(ir::CoreCallOp::PtrByteOffset { mutability, pointee }),
                "byte_add" => Ok(ir::CoreCallOp::PtrByteAdd { mutability, pointee }),
                "byte_sub" => Ok(ir::CoreCallOp::PtrByteSub { mutability, pointee }),
                "wrapping_byte_offset" => {
                    Ok(ir::CoreCallOp::PtrWrappingByteOffset { mutability, pointee })
                }
                "wrapping_byte_add" => {
                    Ok(ir::CoreCallOp::PtrWrappingByteAdd { mutability, pointee })
                }
                "wrapping_byte_sub" => {
                    Ok(ir::CoreCallOp::PtrWrappingByteSub { mutability, pointee })
                }
                _ => unreachable!("matched exact ptr byte-arithmetic paths"),
            }
        }
        "core::ptr::const_ptr::<impl *const T>::is_null"
        | "core::ptr::mut_ptr::<impl *mut T>::is_null" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrIsNull {
                mutability,
                pointee: ty(tcx, pt)?,
            })
        }
        "core::ptr::null" | "core::ptr::null_mut" => {
            let mutability = if path == "core::ptr::null_mut" {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let Some(pt) = fn_args.first().and_then(|a| a.as_type()).filter(|_| fn_args.len() == 1)
            else {
                return Err(format!("unexpected type arguments in {path}"));
            };
            let pointee = ty_in(tcx, pt, &mut Vec::new())?;
            if !pointee.is_sized() || !pointee.is_supported_v2_pointee() {
                return Err(format!("unsupported {path} pointee type {pointee:?}"));
            }
            Ok(ir::CoreCallOp::PtrNull { mutability, pointee })
        }
        "core::ptr::slice_from_raw_parts" | "core::ptr::slice_from_raw_parts_mut" => {
            let mutability = if path == "core::ptr::slice_from_raw_parts_mut" {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let Some(elem_raw) =
                fn_args.first().and_then(|a| a.as_type()).filter(|_| fn_args.len() == 1)
            else {
                return Err(format!("unexpected type arguments in {path}"));
            };
            let elem = ty_in(tcx, elem_raw, &mut Vec::new())?;
            if !elem.is_sized_no_ref() {
                return Err(format!("unsupported {path} slice element type {elem:?}"));
            }
            Ok(ir::CoreCallOp::PtrSliceFromRawParts { mutability, elem })
        }
        "core::ptr::const_ptr::<impl *const T>::is_aligned"
        | "core::ptr::mut_ptr::<impl *mut T>::is_aligned" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrIsAligned {
                mutability,
                pointee: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::read_unaligned"
        | "core::ptr::const_ptr::<impl *const T>::read_unaligned"
        | "core::ptr::mut_ptr::<impl *mut T>::read_unaligned" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrReadUnaligned {
                mutability,
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::write_unaligned" | "core::ptr::mut_ptr::<impl *mut T>::write_unaligned" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrWriteUnaligned {
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::copy_nonoverlapping"
        | "core::ptr::const_ptr::<impl *const T>::copy_to_nonoverlapping"
        | "core::ptr::mut_ptr::<impl *mut T>::copy_to_nonoverlapping" => {
            let src_mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopyNonoverlapping {
                src_mutability,
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
            })
        }
        "core::ptr::mut_ptr::<impl *mut T>::copy_from_nonoverlapping" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopyFromNonoverlapping {
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
            })
        }
        "core::ptr::read"
        | "core::ptr::const_ptr::<impl *const T>::read"
        | "core::ptr::mut_ptr::<impl *mut T>::read" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrRead {
                mutability,
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::write" | "core::ptr::mut_ptr::<impl *mut T>::write" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrWrite {
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::copy"
        | "core::ptr::const_ptr::<impl *const T>::copy_to"
        | "core::ptr::mut_ptr::<impl *mut T>::copy_to" => {
            let src_mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopy {
                src_mutability,
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
            })
        }
        "core::ptr::mut_ptr::<impl *mut T>::copy_from" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopyFrom {
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
            })
        }
        "core::ptr::swap" | "core::ptr::mut_ptr::<impl *mut T>::swap" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrSwap {
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::cmp::PartialEq::eq" => {
            if fn_args.len() != 2 {
                return Err(format!(
                    "unexpected type argument count {} in {path}",
                    fn_args.len()
                ));
            }
            let self_raw = fn_args[0]
                .as_type()
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let rhs_raw = fn_args[1]
                .as_type()
                .ok_or_else(|| format!("missing Rhs type argument in {path}"))?;
            let self_ty = ty(tcx, self_raw)?;
            let rhs_ty = ty(tcx, rhs_raw)?;
            if self_raw == rhs_raw
                && let ty::Adt(adt_def, adt_args) = self_raw.kind()
                && tcx.is_lang_item(adt_def.did(), rustc_hir::LangItem::Option)
                && let Some(elem_raw) = adt_args.first().and_then(|a| a.as_type())
                && let Ok(elem_ty) = ty(tcx, elem_raw)
                && elem_ty.is_array_eq_elem_supported()
                && matches!(self_ty, ir::Ty::AdtEnum(_))
            {
                return Ok(ir::CoreCallOp::OptionPartialEq {
                    opt_ty: self_ty,
                    elem: elem_ty,
                    is_ne: false,
                });
            }
            match (self_ty, rhs_ty) {
                (
                    ir::Ty::Array { elem: e1, len: n1 },
                    ir::Ty::Array { elem: e2, len: n2 },
                ) if e1 == e2 && n1 == n2 && e1.is_array_eq_elem_supported() => {
                    Ok(ir::CoreCallOp::ArrayEq {
                        elem: *e1,
                        len: n1,
                    })
                }
                (
                    ir::Ty::Array { elem: e1, len: n1 },
                    ir::Ty::Array { elem: e2, len: n2 },
                ) if e1 == e2
                    && n1 == n2
                    && e1.is_structural_array_eq_elem()
                    && let ty::Array(elem_raw, _) = *self_raw.kind()
                    && super::verify_structural_partial_eq_ty(tcx, typing_env, elem_raw).is_ok() =>
                {
                    Ok(ir::CoreCallOp::StructuralArrayEq {
                        elem: *e1,
                        len: n1,
                    })
                }
                (s, r) => Err(format!(
                    "unsupported PartialEq::eq types ({s:?}, {r:?})"
                )),
            }
        }
        "alloc::vec::Vec::<T>::new" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Vec element type in {path}"))?;
            Ok(ir::CoreCallOp::VecNew {
                elem: ty(tcx, elem_ty)?,
            })
        }
        "alloc::vec::Vec::<T>::with_capacity" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Vec element type in {path}"))?;
            Ok(ir::CoreCallOp::VecWithCapacity {
                elem: ty(tcx, elem_ty)?,
            })
        }
        "alloc::vec::Vec::<T, A>::len" | "alloc::vec::Vec::<T>::len" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecLen)
        }
        "alloc::vec::Vec::<T, A>::push" | "alloc::vec::Vec::<T>::push" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecPush)
        }
        "alloc::vec::Vec::<T, A>::resize" | "alloc::vec::Vec::<T>::resize" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            check_trivial_clone_arg(tcx, fn_args, &path)?;
            Ok(ir::CoreCallOp::VecResize)
        }
        "alloc::vec::Vec::<T, A>::extend_from_slice"
        | "alloc::vec::Vec::<T>::extend_from_slice" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            check_trivial_clone_arg(tcx, fn_args, &path)?;
            Ok(ir::CoreCallOp::VecExtendFromSlice)
        }
        "alloc::vec::Vec::<T, A>::reserve" | "alloc::vec::Vec::<T>::reserve" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecReserve)
        }
        "<alloc::vec::Vec<T, A> as core::ops::index::Index<I>>::index"
        | "<alloc::vec::Vec<T, A> as core::ops::Index<I>>::index" => {
            check_vec_index_usize_arg(fn_args, &path)?;
            check_alloc_global_arg(tcx, fn_args, 2, &path)?;
            Ok(ir::CoreCallOp::VecIndex)
        }
        "<alloc::vec::Vec<T, A> as core::ops::index::IndexMut<I>>::index_mut"
        | "<alloc::vec::Vec<T, A> as core::ops::IndexMut<I>>::index_mut" => {
            check_vec_index_usize_arg(fn_args, &path)?;
            check_alloc_global_arg(tcx, fn_args, 2, &path)?;
            Ok(ir::CoreCallOp::VecIndexMut)
        }
        "<alloc::vec::Vec<T, A> as core::ops::deref::Deref>::deref"
        | "<alloc::vec::Vec<T, A> as core::ops::Deref>::deref" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecDeref)
        }
        "<alloc::vec::Vec<T, A> as core::ops::deref::DerefMut>::deref_mut"
        | "<alloc::vec::Vec<T, A> as core::ops::DerefMut>::deref_mut" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecDerefMut)
        }
        "<alloc::boxed::Box<[T], A> as core::convert::From<alloc::vec::Vec<T, A>>>::from"
        | concat!(
            "alloc::vec::<impl core::convert::From<alloc::vec::Vec<T, A>> ",
            "for alloc::boxed::Box<[T], A>>::from"
        ) => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::BoxFromVec)
        }
        "<alloc::boxed::Box<T, A> as core::ops::deref::Deref>::deref"
        | "<alloc::boxed::Box<T, A> as core::ops::Deref>::deref" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::BoxDeref)
        }
        "<alloc::boxed::Box<T, A> as core::ops::deref::DerefMut>::deref_mut"
        | "<alloc::boxed::Box<T, A> as core::ops::DerefMut>::deref_mut" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::BoxDerefMut)
        }
        "<core::mem::manually_drop::ManuallyDrop<T> as core::ops::deref::Deref>::deref"
        | "<core::mem::ManuallyDrop<T> as core::ops::deref::Deref>::deref"
        | "<core::mem::manually_drop::ManuallyDrop<T> as core::ops::Deref>::deref"
        | "<core::mem::ManuallyDrop<T> as core::ops::Deref>::deref" => {
            let inner_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing ManuallyDrop inner type in {path}"))?;
            let inner_raw = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
                .map_err(|_| format!("unnormalizable ManuallyDrop Deref inner type {inner_raw:?}"))?;
            let inner_ty = ty_nested(tcx, inner_raw)?;
            if !inner_ty.is_sized() || !inner_ty.is_owned_data() {
                return Err(format!("unsupported {path} inner type {inner_ty:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner_ty, "inner")?;
            Ok(ir::CoreCallOp::ManuallyDropDeref {
                mutability: ir::Mutability::Shared,
                ty: inner_ty,
            })
        }
        "<core::mem::manually_drop::ManuallyDrop<T> as core::ops::deref::DerefMut>::deref_mut"
        | "<core::mem::ManuallyDrop<T> as core::ops::deref::DerefMut>::deref_mut"
        | "<core::mem::manually_drop::ManuallyDrop<T> as core::ops::DerefMut>::deref_mut"
        | "<core::mem::ManuallyDrop<T> as core::ops::DerefMut>::deref_mut" => {
            let inner_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing ManuallyDrop inner type in {path}"))?;
            let inner_raw = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
                .map_err(|_| {
                    format!("unnormalizable ManuallyDrop DerefMut inner type {inner_raw:?}")
                })?;
            let inner_ty = ty_nested(tcx, inner_raw)?;
            if !inner_ty.is_sized() || !inner_ty.is_owned_data() {
                return Err(format!("unsupported {path} inner type {inner_ty:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner_ty, "inner")?;
            Ok(ir::CoreCallOp::ManuallyDropDeref {
                mutability: ir::Mutability::Mut,
                ty: inner_ty,
            })
        }
        "<alloc::boxed::Box<T, A> as core::clone::Clone>::clone"
        | "<alloc::boxed::Box<[T], A> as core::clone::Clone>::clone" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            check_trivial_clone_arg(tcx, fn_args, &path)?;
            Ok(ir::CoreCallOp::BoxClone)
        }
        "alloc::boxed::Box::<T>::new" => {
            let pt_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Box pointee type in {path}"))?;
            Ok(ir::CoreCallOp::BoxNew {
                pointee: ty(tcx, pt_ty)?,
            })
        }
        // `ne` with `Self == Rhs` on the structural primitive/array
        // fragment executes core's `!self.eq(other)` over that fragment.
        "core::cmp::PartialEq::ne" => {
            let self_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let rhs_raw = fn_args.get(1).and_then(|a| a.as_type()).unwrap_or(self_raw);
            let self_ty = ty(tcx, self_raw)?;
            let rhs_ty = ty(tcx, rhs_raw)?;
            if self_ty == rhs_ty && self_ty.is_array_eq_elem_supported() {
                Ok(ir::CoreCallOp::PartialEqNe { ty: self_ty })
            } else {
                Err(format!("unsupported PartialEq::ne types ({self_ty:?}, {rhs_ty:?})"))
            }
        }
        "core::clone::impls::<impl core::clone::Clone for bool>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone { ty: ir::Ty::Bool })
        }
        "core::clone::impls::<impl core::clone::Clone for char>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone { ty: ir::Ty::Char })
        }
        "core::clone::impls::<impl core::clone::Clone for i8>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I8, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i16>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I16, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i32>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I32, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i64>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I64, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i128>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I128, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for isize>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u8>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I8, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u16>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I16, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u32>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I32, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u64>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I64, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u128>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I128, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for usize>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: false }),
            })
        }
        "core::marker::<impl core::clone::Clone for core::marker::PhantomData<T>>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone { ty: ir::Ty::Unit })
        }
        "core::marker::<impl core::cmp::PartialEq for core::marker::PhantomData<T>>::eq" => {
            Ok(ir::CoreCallOp::UnitPartialEq { is_ne: false })
        }
        "core::marker::<impl core::cmp::PartialEq for core::marker::PhantomData<T>>::ne" => {
            Ok(ir::CoreCallOp::UnitPartialEq { is_ne: true })
        }
        "core::clone::Clone::clone" => {
            let self_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let self_ty = ty(tcx, self_raw)?;
            if matches!(self_ty, ir::Ty::Unit | ir::Ty::Bool | ir::Ty::Char | ir::Ty::Int(_)) {
                Ok(ir::CoreCallOp::ScalarClone { ty: self_ty })
            } else {
                Err(format!("unsupported core::clone::Clone::clone type {self_ty:?}"))
            }
        }
        "core::cell::UnsafeCell::<T>::new"
        | "core::cell::UnsafeCell::<T>::get"
        | "core::cell::UnsafeCell::<T>::raw_get"
        | "core::cell::UnsafeCell::<T>::get_mut"
        | "core::cell::UnsafeCell::<T>::into_inner" => {
            if !matches!(
                current_aliasing_mode(),
                ir::AliasingMode::TreeBorrowsV3 | ir::AliasingMode::ConcurrentV2
            ) {
                return Err(format!(
                    "`{path}` requires `--concurrent` or `--experimental-tree-borrows`"
                ));
            }
            let inner_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing inner type argument in {path}"))?;
            let inner = ty(tcx, inner_raw)?;
            if !inner.is_sized() {
                return Err(format!("unsized inner type in `{path}` is unsupported: {inner_raw:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner, "inner")?;
            match path.as_str() {
                "core::cell::UnsafeCell::<T>::new" => Ok(ir::CoreCallOp::UnsafeCellNew { inner }),
                "core::cell::UnsafeCell::<T>::get" => Ok(ir::CoreCallOp::UnsafeCellGet { inner }),
                "core::cell::UnsafeCell::<T>::raw_get" => {
                    Ok(ir::CoreCallOp::UnsafeCellRawGet { inner })
                }
                "core::cell::UnsafeCell::<T>::get_mut" => {
                    Ok(ir::CoreCallOp::UnsafeCellGetMut { inner })
                }
                "core::cell::UnsafeCell::<T>::into_inner" => {
                    Ok(ir::CoreCallOp::UnsafeCellIntoInner { inner })
                }
                _ => unreachable!(),
            }
        }
        "core::cell::Cell::<T>::new"
        | "core::cell::Cell::<T>::as_ptr"
        | "core::cell::Cell::<T>::get"
        | "core::cell::Cell::<T>::set"
        | "core::cell::Cell::<T>::replace"
        | "core::cell::Cell::<T>::get_mut"
        | "core::cell::Cell::<T>::into_inner" => {
            if current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3 {
                return Err(format!(
                    "`{path}` requires experimental Profile v3 Tree Borrows \
                     (--experimental-tree-borrows)"
                ));
            }
            let inner_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing inner type argument in {path}"))?;
            let inner = ty(tcx, inner_raw)?;
            if !inner.is_sized() {
                return Err(format!("unsized inner type in `{path}` is unsupported: {inner_raw:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, inner_raw, &inner, "inner")?;
            match path.as_str() {
                "core::cell::Cell::<T>::new" => Ok(ir::CoreCallOp::CellNew { inner }),
                "core::cell::Cell::<T>::as_ptr" => Ok(ir::CoreCallOp::CellAsPtr { inner }),
                "core::cell::Cell::<T>::get_mut" => Ok(ir::CoreCallOp::CellGetMut { inner }),
                "core::cell::Cell::<T>::into_inner" => Ok(ir::CoreCallOp::CellIntoInner { inner }),
                "core::cell::Cell::<T>::get" => {
                    if inner_raw.needs_drop(tcx, typing_env)
                        || inner.has_ref_v2()
                        || inner.has_heap_handle_v2()
                    {
                        return Err(format!(
                            "unsupported `{path}` inner type {inner_raw:?} (must be ref-free, \
                             heap-handle-free, and drop-free)"
                        ));
                    }
                    Ok(ir::CoreCallOp::CellGet { inner })
                }
                "core::cell::Cell::<T>::set" => {
                    if inner_raw.needs_drop(tcx, typing_env)
                        || inner.has_ref_v2()
                        || inner.has_heap_handle_v2()
                    {
                        return Err(format!(
                            "unsupported `{path}` inner type {inner_raw:?} (must be ref-free, \
                             heap-handle-free, and drop-free)"
                        ));
                    }
                    Ok(ir::CoreCallOp::CellSet { inner })
                }
                "core::cell::Cell::<T>::replace" => {
                    if inner_raw.needs_drop(tcx, typing_env)
                        || inner.has_ref_v2()
                        || inner.has_heap_handle_v2()
                    {
                        return Err(format!(
                            "unsupported `{path}` inner type {inner_raw:?} (must be ref-free, \
                             heap-handle-free, and drop-free)"
                        ));
                    }
                    Ok(ir::CoreCallOp::CellReplace { inner })
                }
                _ => unreachable!(),
            }
        }
        _ => Err(format!("unsupported core/alloc call `{path}`")),
    }
}

/// `<Vec<T, A> as Index<I>>` is generic over every `I: SliceIndex<[T]>`
/// (`impl<T, I: SliceIndex<[T]>, A: Allocator> Index<I> for Vec<T, A>`), but
/// `CoreCallOp::VecIndex`/`VecIndexMut` model only `I = usize`, which returns
/// a single element. Ranges and other `SliceIndex` types are refused here
/// rather than relying on the later IR type check.
pub(in crate::extract) fn check_vec_index_usize_arg(fn_args: ty::GenericArgsRef<'_>, path: &str) -> Result<()> {
    match fn_args.get(1).and_then(|a| a.as_type()).map(|t| t.kind()) {
        Some(ty::Uint(ty::UintTy::Usize)) => Ok(()),
        _ => Err(format!("non-`usize` index type in `{path}` is unsupported")),
    }
}

/// `Vec::extend_from_slice`, `Vec::resize`, and `Box::clone` are modeled as
/// bitwise copies of the element (`CoreCallOp::VecExtendFromSlice`,
/// `VecResize`, and `BoxClone`), but they call `T::clone` unless `T` is
/// `TrivialClone`. Only then does the library copy bytes, and only then is
/// `T::clone` guaranteed to equal a copy. `resize` clones `n - 1` times
/// (`ptr::write(ptr, value.clone())`), while `extend_from_slice` (through
/// `append_elements`) and `Box::clone` (through `ConvertVec` and `CopySpec`)
/// copy bytes only in their `TrivialClone` specializations. `TrivialClone` is
/// unsafe and documented as: "`Clone::clone` must be equivalent to copying
/// the value, otherwise calling functions such as `slice::clone_from_slice`
/// can have undefined behaviour." It is "automatically implemented when using
/// `#[derive(Clone, Copy)]`" and by every primitive the element fragment
/// admits, so a hand-written `Clone` (which may, say, return a different enum
/// variant) is refused here. The trait is resolved as the `trivial_clone`
/// lang item, never by path.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/clone.rs#L253-L283
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/spec_extend.rs#L40-L58
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L3655-L3670
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/slice.rs#L408-L460
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/clone/uninit.rs#L12-L82
pub(in crate::extract) fn check_trivial_clone_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    fn_args: ty::GenericArgsRef<'tcx>,
    path: &str,
) -> Result<()> {
    let elem = fn_args
        .first()
        .and_then(|a| a.as_type())
        .ok_or_else(|| format!("missing element type in `{path}`"))?;
    let Some(trivial_clone) = tcx.lang_items().get(rustc_hir::LangItem::TrivialClone) else {
        return Err(format!("missing `TrivialClone` lang item for `{path}`"));
    };
    if !implements_trivial_clone(tcx, trivial_clone, elem) {
        return Err(format!(
            "`{path}` on element type {elem:?}, which is not `TrivialClone`, \
             is unsupported"
        ));
    }
    Ok(())
}

/// Whether `elem` implements `TrivialClone`, the lang item `trivial_clone`
/// ([`check_trivial_clone_arg`]).
pub(in crate::extract) fn implements_trivial_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    trivial_clone: DefId,
    elem: ty::Ty<'tcx>,
) -> bool {
    use rustc_trait_selection::infer::{InferCtxtExt as _, TyCtxtInferExt as _};
    let (infcx, param_env) =
        tcx.infer_ctxt().build_with_typing_env(TypingEnv::fully_monomorphized());
    infcx
        .type_implements_trait(trivial_clone, [elem], param_env)
        .must_apply_modulo_regions()
}

pub(in crate::extract) fn check_alloc_global_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    fn_args: ty::GenericArgsRef<'tcx>,
    alloc_idx: usize,
    path: &str,
) -> Result<()> {
    if let Some(alloc_ty) = fn_args.get(alloc_idx).and_then(|a| a.as_type())
        && !is_global_allocator(tcx, alloc_ty)
    {
        return Err(format!("non-Global allocator in `{path}` is unsupported"));
    }
    Ok(())
}
