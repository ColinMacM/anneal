// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Monomorphic extraction of allowlisted sysroot `core` function bodies.
//!
//! Most sysroot `core` calls lower to the closed `ir::CoreCallOp` table, whose
//! contracts restate each function's behavior. Stateful library code, such as
//! the slice iterators, is instead captured from its own MIR: a call to an
//! admitted function becomes a call of a captured body, exactly like a call of
//! a generic crate-local function.
//!
//! # Which MIR
//!
//! A downstream crate can read a sysroot function's MIR only from the
//! distributed `core` rlib, through `instance_mir`. That MIR is the
//! `Runtime(Optimized)` body that the standard library build produced, after
//! MIR inlining and the other optimization passes; it is not the
//! `Runtime(PostCleanup)` MIR that capture takes from the local crate under
//! `-Zmir-opt-level=0`. The two phases share one grammar: `RuntimePhase`
//! documents no construct that `Optimized` admits beyond `PostCleanup`
//! ("Beginning with this phase, the following variant is disallowed: ...
//! `PostCleanup = 1, Optimized = 2`"), so extraction applies the same rules.
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L138-L141
//!
//! Optimization preserves the behavior of executions without undefined
//! behavior, but it may remove undefined behavior that is internal to the
//! library body (for example a dead load). Capture therefore treats these
//! bodies as trusted library code: undefined behavior that depends on the
//! arguments a caller passes is still modeled, since the captured body still
//! dereferences, offsets, and retags what it is given, but a proof does not
//! establish that the unoptimized library body is free of undefined behavior
//! on its own. Every body captured this way keeps its `core` path in its
//! `ir::Body` identity, and the admitted set is the closed allowlist in
//! [`admitted_sysroot_core_fn`].
//!
//! # Constant branches
//!
//! Optimized library MIR still branches on constants that only take a value
//! once the body is monomorphized:
//!
//! - `switchInt(const <T as SizedTypeProperties>::IS_ZST)` in the slice
//!   iterators (`if T::IS_ZST { let len = end_or_len.addr(); ... }`), whose
//!   zero-sized arm reads pointer addresses (`*const T` to `usize`), which
//!   the model refuses (`OFFSET_IS_ADDR = false`).
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter/macros.rs#L157-L175
//! - `switchInt(UbChecks)`, whose taken arm calls a `precondition_check`
//!   function that reaches `panic_nounwind_fmt`.
//!
//! [`instantiate_sysroot_instance`] evaluates each such discriminant exactly as
//! `rustc` does when it monomorphizes the body (the constant through const
//! evaluation, `RuntimeChecks` through the session flag that
//! `rvalues::operand` also uses), replaces the switch with a `Goto` to the
//! selected target, and replaces every block that is then unreachable from the
//! entry block with an empty `Unreachable` block. Block and local indices are
//! unchanged, and no reachable statement changes, so the captured body has the
//! behavior of the monomorphized library body. A slice iterator over a
//! zero-sized element type, whose live arm is the address-reading one, is
//! refused explicitly.

use rustc_hir::def::DefKind;
use rustc_middle::{
    mir::{self, MirPhase, RuntimePhase},
    ty::{
        self, EarlyBinder, GenericArgsRef, Instance, InstanceKind, TyCtxt, TypeVisitableExt,
        TypingEnv,
    },
};
use rustc_span::def_id::DefId;

use crate::mir_shared::{canonical_def_path_with_args, core_def_path, is_nonnull_ptr_ty};

/// An allowlisted sysroot `core` function whose MIR capture extracts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SysrootCoreFn {
    /// `<[T]>::iter` and `<[T]>::iter_mut`.
    SliceIter,
    /// `core::slice::Iter::<'_, T>::new` and `IterMut::<'_, T>::new`.
    SliceIterNew,
    /// `<core::slice::Iter<'_, T> as Iterator>::next` and the `IterMut`
    /// counterpart.
    SliceIterNext,
    /// The blanket `impl<I: Iterator> IntoIterator for I`, whose `into_iter`
    /// returns its argument; admitted only for an admitted iterator type.
    IntoIterIdentity,
    /// `<&[T] as IntoIterator>::into_iter` and `<&mut [T] as
    /// IntoIterator>::into_iter`, which call `iter` and `iter_mut` (`for x in
    /// slice`).
    SliceRefIntoIter,
}

/// The authenticated `core` slice iterator struct `def` names, if any:
/// `Some(false)` for `core::slice::Iter`, `Some(true)` for `IterMut`.
pub(crate) fn core_slice_iter_struct(tcx: TyCtxt<'_>, def: DefId) -> Option<bool> {
    match core_def_path(tcx, def).as_deref() {
        Some("core::slice::iter::Iter") => Some(false),
        Some("core::slice::iter::IterMut") => Some(true),
        _ => None,
    }
}

/// Whether `t` is an authenticated `core::slice::{Iter, IterMut}` type.
fn is_core_slice_iter_ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    matches!(*t.kind(), ty::Adt(adt, _) if core_slice_iter_struct(tcx, adt.did()).is_some())
}

/// Classify the resolved sysroot `core` function `def` (instantiated with
/// `args`) against the closed allowlist of functions whose MIR capture
/// extracts.
///
/// Every function is identified structurally inside the authenticated sysroot
/// `core` crate ([`core_def_path`]): by its name, its impl's self type, and
/// its impl's trait, never by printed path alone, so a look-alike crate-local
/// item is never admitted.
pub(crate) fn admitted_sysroot_core_fn<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: GenericArgsRef<'tcx>,
) -> Option<SysrootCoreFn> {
    core_def_path(tcx, def)?;
    if tcx.def_kind(def) != DefKind::AssocFn {
        return None;
    }
    let impl_def = tcx.impl_of_assoc(def)?;
    let self_ty = tcx.type_of(impl_def).instantiate_identity().skip_norm_wip();
    let name = tcx.item_name(def);
    let lang = tcx.lang_items();
    match tcx.impl_opt_trait_id(impl_def) {
        None => match *self_ty.kind() {
            ty::Slice(_) if matches!(name.as_str(), "iter" | "iter_mut") => {
                Some(SysrootCoreFn::SliceIter)
            }
            ty::Adt(adt, _)
                if core_slice_iter_struct(tcx, adt.did()).is_some() && name.as_str() == "new" =>
            {
                Some(SysrootCoreFn::SliceIterNew)
            }
            _ => None,
        },
        Some(trait_def) if Some(trait_def) == lang.iterator_trait() => match *self_ty.kind() {
            ty::Adt(adt, _)
                if core_slice_iter_struct(tcx, adt.did()).is_some() && name.as_str() == "next" =>
            {
                Some(SysrootCoreFn::SliceIterNext)
            }
            _ => None,
        },
        Some(_)
            if tcx.trait_item_of(def).is_some_and(|item| {
                tcx.is_lang_item(item, rustc_hir::LangItem::IntoIterIntoIter)
            }) =>
        {
            match *self_ty.kind() {
                // The blanket impl's only type parameter is the iterator.
                ty::Param(_) => {
                    let iter_ty = args.types().next()?;
                    (args.len() == 1 && is_core_slice_iter_ty(tcx, iter_ty))
                        .then_some(SysrootCoreFn::IntoIterIdentity)
                }
                ty::Ref(_, pointee, _) if matches!(pointee.kind(), ty::Slice(_)) => {
                    Some(SysrootCoreFn::SliceRefIntoIter)
                }
                _ => None,
            }
        }
        Some(_) => None,
    }
}

/// Resolve a call of the sysroot `core` function `callee_did` with the
/// concrete arguments `generic_args` to the instance it runs, if that instance
/// is an allowlisted function ([`admitted_sysroot_core_fn`]) whose body capture
/// extracts.
///
/// Returns `Ok(None)` for any callee outside the allowlist, so such a call
/// keeps its existing lowering (or refusal).
pub(crate) fn resolve_sysroot_core_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee_did: DefId,
    generic_args: GenericArgsRef<'tcx>,
) -> Result<Option<Instance<'tcx>>, String> {
    if core_def_path(tcx, callee_did).is_none()
        || generic_args.has_non_region_param()
        || generic_args.has_non_region_infer()
        || generic_args.references_error()
    {
        return Ok(None);
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let args = crate::mono::replace_erased_regions_with_static(tcx, generic_args);
    let Ok(Some(instance)) = Instance::try_resolve(tcx, typing_env, callee_did, args) else {
        return Ok(None);
    };
    let InstanceKind::Item(def) = instance.def else {
        return Ok(None);
    };
    if admitted_sysroot_core_fn(tcx, def, instance.args).is_none() {
        return Ok(None);
    }
    Ok(Some(instance))
}

/// A monomorphized, constant-folded sysroot `core` body
/// ([`instantiate_sysroot_instance`]).
pub(crate) struct SysrootMonoBody<'tcx> {
    pub(crate) instance: Instance<'tcx>,
    pub(crate) body: mir::Body<'tcx>,
    pub(crate) typing_env: TypingEnv<'tcx>,
}

/// Monomorphize the distributed `Runtime(Optimized)` MIR of the allowlisted
/// sysroot `core` instance `instance`, then fold its constant branches and
/// empty the blocks they make unreachable (see the module documentation).
pub(crate) fn instantiate_sysroot_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> Result<SysrootMonoBody<'tcx>, String> {
    let typing_env = TypingEnv::fully_monomorphized();
    let path = canonical_def_path_with_args(tcx, instance.def_id(), instance.args);
    let InstanceKind::Item(def) = instance.def else {
        return Err(format!("sysroot instance `{path}` is not an item: {:?}", instance.def));
    };
    if admitted_sysroot_core_fn(tcx, def, instance.args).is_none() {
        return Err(format!("sysroot function `{path}` is outside the extraction allowlist"));
    }
    if tcx.intrinsic(def).is_some() {
        return Err(format!("sysroot intrinsic `{path}` has no extractable body"));
    }
    if !tcx.is_mir_available(def) {
        return Err(format!("MIR is unavailable for sysroot function `{path}`"));
    }
    let raw = tcx.instance_mir(instance.def);
    if raw.phase != MirPhase::Runtime(RuntimePhase::Optimized) {
        return Err(format!(
            "sysroot function `{path}` has MIR phase {:?}, expected Runtime(Optimized)",
            raw.phase
        ));
    }
    let mut body = instance
        .try_instantiate_mir_and_normalize_erasing_regions(
            tcx,
            typing_env,
            EarlyBinder::bind(raw.clone()),
        )
        .map_err(|_| format!("failed to instantiate and normalize MIR body for `{path}`"))?;
    if body.has_non_region_param() || body.has_non_region_infer() || body.references_error() {
        return Err(format!(
            "monomorphized MIR body for `{path}` still contains uninstantiated generics or errors"
        ));
    }
    fold_constant_switches(tcx, typing_env, &mut body)
        .map_err(|reason| format!("sysroot function `{path}`: {reason}"))?;
    empty_unreachable_blocks(&mut body);
    rewrite_null_option_constants(tcx, typing_env, &mut body)
        .map_err(|reason| format!("sysroot function `{path}`: {reason}"))?;
    Ok(SysrootMonoBody { instance, body, typing_env })
}

/// Whether `c` is `<T as core::mem::SizedTypeProperties>::IS_ZST`.
fn is_is_zst_const(tcx: TyCtxt<'_>, c: &mir::Const<'_>) -> bool {
    let mir::Const::Unevaluated(uv, _) = c else {
        return false;
    };
    core_def_path(tcx, uv.def).as_deref() == Some("core::mem::SizedTypeProperties::IS_ZST")
}

/// Replace every `SwitchInt` whose discriminant is a constant or a
/// `RuntimeChecks` operand by a `Goto` to the target `rustc` selects for its
/// monomorphic value.
///
/// A discriminant that does not evaluate to a scalar integer is an error. A
/// `<T as SizedTypeProperties>::IS_ZST` discriminant that is `true` is refused:
/// the live arm of the slice iterators then reads pointer addresses.
fn fold_constant_switches<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mut mir::Body<'tcx>,
) -> Result<(), String> {
    for (bb, data) in body.basic_blocks_mut().iter_enumerated_mut() {
        let Some(term) = data.terminator.as_mut() else {
            continue;
        };
        let mir::TerminatorKind::SwitchInt { discr, targets } = &term.kind else {
            continue;
        };
        let value: u128 = match discr {
            mir::Operand::Constant(c) => {
                let scalar = c.const_.try_eval_scalar_int(tcx, typing_env).ok_or_else(|| {
                    format!("{bb:?}: constant switch discriminant {:?} does not evaluate", c.const_)
                })?;
                let bits = scalar.to_bits_unchecked();
                if is_is_zst_const(tcx, &c.const_) && bits != 0 {
                    return Err(
                        "zero-sized element types are unsupported: the live `IS_ZST` arm reads \
                         pointer addresses"
                            .into(),
                    );
                }
                bits
            }
            mir::Operand::RuntimeChecks(checks) => u128::from(checks.value(tcx.sess)),
            mir::Operand::Copy(_) | mir::Operand::Move(_) => continue,
        };
        let target = targets.target_for_value(value);
        term.kind = mir::TerminatorKind::Goto { target };
    }
    Ok(())
}

/// Whether `t` is `Option<U>` for a `U` whose `None` `core::option`
/// guarantees to be all-zero bytes, as `rewrite_null_option_constants` relies
/// on: `&V`, `&mut V`, or `NonNull<V>` with `V: Sized`.
fn is_null_niche_option<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> bool {
    let ty::Adt(adt, args) = *t.kind() else {
        return false;
    };
    if !tcx.is_lang_item(adt.did(), rustc_hir::LangItem::Option) || args.len() != 1 {
        return false;
    }
    let Some(inner) = args[0].as_type() else {
        return false;
    };
    let pointee = match *inner.kind() {
        ty::Ref(_, pointee, _) => pointee,
        ty::Adt(_, inner_args) if is_nonnull_ptr_ty(tcx, inner) && inner_args.len() == 1 => {
            let Some(pointee) = inner_args[0].as_type() else {
                return false;
            };
            pointee
        }
        _ => return false,
    };
    pointee.is_sized(tcx, typing_env)
}

/// Rewrite each `place = const C` whose constant `C` is the `None` of an
/// `Option<&T>`, `Option<&mut T>`, or `Option<NonNull<T>>` (`T: Sized`) into
/// the equivalent `place = Option::None` aggregate.
///
/// Optimized library MIR spells `None` of these types as the all-zero scalar
/// (`const {transmute(0x0)}: Option<&T>`), which capture has no constant form
/// for. `core::option` guarantees that this is `None`: for `&U`, `&mut U`, and
/// `ptr::NonNull<U>` "when `U: Sized`",
/// "`transmute::<_, Option<T>>([0u8; size_of::<T>()])` is sound and produces
/// `Option::<T>::None`". Any other constant of these types is left for operand
/// lowering, which refuses it.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L116-L141
fn rewrite_null_option_constants<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mut mir::Body<'tcx>,
) -> Result<(), String> {
    let none_variant = tcx
        .lang_items()
        .get(rustc_hir::LangItem::OptionNone)
        .ok_or("missing `Option::None` language item")?;
    for data in body.basic_blocks.as_mut_preserves_cfg().iter_mut() {
        for stmt in &mut data.statements {
            let mir::StatementKind::Assign(assign) = &mut stmt.kind else {
                continue;
            };
            let mir::Rvalue::Use(mir::Operand::Constant(c), _) = &assign.1 else {
                continue;
            };
            let const_ty = c.const_.ty();
            if !is_null_niche_option(tcx, typing_env, const_ty) {
                continue;
            }
            let value = c
                .const_
                .eval(tcx, typing_env, c.span)
                .map_err(|_| format!("constant {:?} does not evaluate", c.const_))?;
            let is_null = matches!(
                value,
                mir::ConstValue::Scalar(mir::interpret::Scalar::Int(int)) if int.is_null()
            );
            if !is_null {
                continue;
            }
            let ty::Adt(adt, args) = *const_ty.kind() else {
                unreachable!("checked by is_null_niche_option");
            };
            let variant = adt.variant_index_with_id(none_variant);
            assign.1 = mir::Rvalue::Aggregate(
                Box::new(mir::AggregateKind::Adt(adt.did(), variant, args, None, None)),
                rustc_index::IndexVec::new(),
            );
        }
    }
    Ok(())
}

/// Replace every block unreachable from the entry block with an empty block
/// whose terminator is `Unreachable`, keeping all block indices.
fn empty_unreachable_blocks(body: &mut mir::Body<'_>) {
    let reachable = mir::traversal::reachable_as_bitset(body);
    for (bb, data) in body.basic_blocks_mut().iter_enumerated_mut() {
        if reachable.contains(bb) {
            continue;
        }
        data.statements.clear();
        if let Some(term) = data.terminator.as_mut() {
            term.kind = mir::TerminatorKind::Unreachable;
        }
    }
}
