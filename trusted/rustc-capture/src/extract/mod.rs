// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Direct translation of the admitted MIR syntax: the Profile v1 scalar
//! fragment plus the Profile v2 borrowed-slice and raw-pointer fragment
//! (single-level references and raw pointers, `Deref`/`Field` place
//! projections, and the closed [`ir::CoreCallOp`] call table). Unsupported
//! variants remain errors; this adapter performs no control-flow or expression
//! simplification.

mod atomic;
mod calls;
mod closures;
mod drops;
mod generics;
mod places;
mod rvalues;
mod tb_meta;
mod types;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};

use rustc_abi::ExternAbi;
use rustc_middle::mir::{self, MirPhase, RuntimePhase};
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::ir;

pub(crate) use crate::mir_shared::{
    CoreRange, canonical_def_path, canonical_def_path_with_args, check_nested_mut_ref_copies,
    codegen_attrs, codegen_attrs_for_def, codegen_attrs_for_def_with_options, core_def_path,
    core_range, find_shadowed_impl_header_component, find_shadowed_local_def_in_args,
    instance_path, is_core_range, is_uninstantiated_callable, item_identity,
    local_def_shadowed_external_crate, sysroot_core_crate,
};
pub(crate) use types::{BodyDynInfo, check_trait_def_flags};
pub use crate::mir_shared::{enum_id, struct_id};

pub(crate) use atomic::mentions_core_atomic;
pub(crate) use closures::check_static_closure_def;
pub(crate) use generics::{
    alpha_callable_owner_tag, alpha_normalized_def_paths, shadowed_external_crate_prefix,
    untrimmed_visible_def_path,
};
pub(crate) use calls::compute_panic_format_erasure;
pub(crate) use drops::{UnwindMode, validate_dead_cleanup_blocks};
pub(crate) use types::{ty_nested, with_aliasing_mode};
pub use types::ty;

use calls::{collect_block_callees, terminator};
use generics::instance_identity;
use places::{collect_mir_fake_ptr_metadata_locals, mentioned_locals, promote_box_as_ref};
use rvalues::{eval_required_consts, statement_with_fn_ptrs};

pub type Result<T> = std::result::Result<T, String>;

/// Target of a [`RawTerminator::LocalCallNe`] or
/// [`RawTerminator::LocalCallVia`]: either a non-generic crate-local
/// definition keyed in `body_indices` or a monomorphic instance slot in
/// [`ExtractedBody::instances`].
#[derive(Clone, Copy, Debug)]
pub(crate) enum CalleeRef {
    Local(LocalDefId),
    Instance(usize),
}

pub(super) struct FnPtrCollector<'a, 'tcx> {
    pub(super) instances: &'a mut Vec<ty::Instance<'tcx>>,
    pub(super) fn_ptr_refs: &'a mut Vec<CalleeRef>,
}

impl<'a, 'tcx> FnPtrCollector<'a, 'tcx> {
    pub(super) fn push_callee(&mut self, callee: CalleeRef) -> usize {
        let slot = self.fn_ptr_refs.len();
        self.fn_ptr_refs.push(callee);
        slot
    }
}

#[derive(Clone, Debug)]
pub(crate) enum RawTerminator {
    Resolved(ir::Terminator),
    LocalCall {
        callee: LocalDefId,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// A call of a monomorphic instance of a generic crate-local function,
    /// the body's `slot`-th entry of [`ExtractedBody::instances`], which
    /// capture extracts as its own body (transitive instantiation).
    InstanceCall {
        slot: usize,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// The provided `PartialEq::ne`, executed as a call to the crate-local
    /// `eq` item or monomorphic instance `eq_callee`
    /// ([`calls::default_partial_eq_ne`]).
    LocalCallNe {
        eq_callee: CalleeRef,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// A sysroot call executed as its call of the crate-local `callee` item
    /// or monomorphic instance ([`ir::Terminator::CallVia`]).
    LocalCallVia {
        via: ir::CallVia,
        callee: CalleeRef,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct ExtractedBody<'tcx> {
    arg_count: usize,
    is_unsafe: bool,
    local_tys: Vec<ir::Ty>,
    blocks: Vec<(Vec<ir::Statement>, RawTerminator, bool)>,
    identity: String,
    is_external: bool,
    abi: ir::AbiKind,
    local_callees: Vec<LocalDefId>,
    /// The distinct generic-function instances this body calls, indexed by
    /// [`RawTerminator::InstanceCall::slot`] and [`CalleeRef::Instance`].
    instances: Vec<ty::Instance<'tcx>>,
    /// Function-pointer callees referenced by `Rvalue::ReifyFnPtr` or
    /// `ConstLit::FnPtr`, indexed by their placeholder `callee` slot before
    /// resolution in [`Self::resolve_with_vtables`].
    fn_ptr_refs: Vec<CalleeRef>,
    callees: BTreeSet<String>,
    ffi_export: Option<crate::ffi_exports::ExtractedFfiExport>,
    aliasing_mode: ir::AliasingMode,
    tb_local_facts: Vec<(usize, ir::TbLocalFacts)>,
    tb_struct_field_facts: Vec<((u32, usize), ir::TbLocalFacts)>,
}

impl<'tcx> ExtractedBody<'tcx> {
    pub(crate) fn is_external(&self) -> bool {
        self.is_external
    }

    pub(crate) fn local_callees(&self) -> &[LocalDefId] {
        &self.local_callees
    }

    pub(crate) fn instances(&self) -> &[ty::Instance<'tcx>] {
        &self.instances
    }

    /// Resolve calls to body indices: definition-keyed calls
    /// ([`RawTerminator::LocalCall`] and [`CalleeRef::Local`] targets of
    /// `LocalCallNe`/`LocalCallVia`) through `body_indices`, and instance
    /// calls ([`RawTerminator::InstanceCall`] and [`CalleeRef::Instance`])
    /// through `instance_indices`, the body index of each entry of
    /// [`Self::instances`].
    pub(crate) fn resolve(
        self,
        body_indices: &BTreeMap<u32, usize>,
        instance_indices: &[usize],
    ) -> Result<(ir::Body, Option<crate::ffi_exports::ExtractedFfiExport>)> {
        self.resolve_with_vtables(body_indices, instance_indices, Vec::new())
    }

    pub(crate) fn resolve_with_vtables(
        self,
        body_indices: &BTreeMap<u32, usize>,
        instance_indices: &[usize],
        vtables: Vec<ir::VTableDesc>,
    ) -> Result<(ir::Body, Option<crate::ffi_exports::ExtractedFfiExport>)> {
        if self.is_external {
            if !self.blocks.is_empty() {
                return Err("external stub body must not contain basic blocks".into());
            }
            return ir::Body::try_new_external_stub_with_abi_mode_and_vtables(
                self.arg_count,
                self.is_unsafe,
                self.local_tys,
                self.identity,
                self.abi,
                self.aliasing_mode,
                vtables,
            )
            .map(|body| (body, None));
        }
        let fn_ptr_body_indices = self
            .fn_ptr_refs
            .iter()
            .map(|&callee_ref| resolve_callee_ref(callee_ref, body_indices, instance_indices))
            .collect::<Result<Vec<_>>>()?;
        let blocks = self
            .blocks
            .into_iter()
            .map(|(mut statements, terminator, cleanup)| {
                for stmt in &mut statements {
                    stmt.try_visit_fn_ptr_callees_mut(&mut |slot| {
                        *slot = *fn_ptr_body_indices.get(*slot).ok_or_else(|| {
                            format!("resolved body index missing for fn-ptr slot {}", *slot)
                        })?;
                        Ok::<(), String>(())
                    })?;
                }
                let mut terminator = match terminator {
                    RawTerminator::Resolved(term) => term,
                    RawTerminator::LocalCall {
                        callee,
                        args,
                        dst,
                        target,
                        unwind,
                    } => {
                        let key = callee.local_def_index.as_u32();
                        let body_index = *body_indices.get(&key).ok_or_else(|| {
                            format!("resolved body index missing for local callee {callee:?}")
                        })?;
                        ir::Terminator::Call {
                            callee: body_index,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                    RawTerminator::InstanceCall {
                        slot,
                        args,
                        dst,
                        target,
                        unwind,
                    } => {
                        let body_index = *instance_indices.get(slot).ok_or_else(|| {
                            format!("resolved body index missing for instance callee {slot}")
                        })?;
                        ir::Terminator::Call {
                            callee: body_index,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                    RawTerminator::LocalCallNe {
                        eq_callee,
                        args,
                        dst,
                        target,
                        unwind,
                    } => {
                        let body_index = resolve_callee_ref(
                            eq_callee,
                            body_indices,
                            instance_indices,
                        )?;
                        ir::Terminator::CallNe {
                            eq_callee: body_index,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                    RawTerminator::LocalCallVia {
                        via,
                        callee,
                        args,
                        dst,
                        target,
                        unwind,
                    } => {
                        let body_index = resolve_callee_ref(
                            callee,
                            body_indices,
                            instance_indices,
                        )?;
                        ir::Terminator::CallVia {
                            via,
                            callee: body_index,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                };
                terminator.try_visit_fn_ptr_callees_mut(&mut |slot| {
                    *slot = *fn_ptr_body_indices.get(*slot).ok_or_else(|| {
                        format!("resolved body index missing for fn-ptr slot {}", *slot)
                    })?;
                    Ok::<(), String>(())
                })?;
                Ok(ir::Block {
                    statements,
                    terminator,
                    cleanup,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let body = ir::Body::try_new_with_callees_abi_mode_and_vtables(
            self.arg_count,
            self.is_unsafe,
            self.local_tys,
            blocks,
            self.identity,
            self.callees,
            self.abi,
            self.aliasing_mode,
            vtables,
        )?
        .with_tb_local_facts(self.tb_local_facts)?
        .with_tb_struct_field_facts(self.tb_struct_field_facts)?;
        Ok((body, self.ffi_export))
    }
}

fn resolve_callee_ref(
    callee: CalleeRef,
    body_indices: &BTreeMap<u32, usize>,
    instance_indices: &[usize],
) -> Result<usize> {
    match callee {
        CalleeRef::Local(local) => {
            let key = local.local_def_index.as_u32();
            body_indices
                .get(&key)
                .copied()
                .ok_or_else(|| format!("resolved body index missing for local callee {local:?}"))
        }
        CalleeRef::Instance(slot) => instance_indices
            .get(slot)
            .copied()
            .ok_or_else(|| format!("resolved body index missing for instance callee {slot}")),
    }
}

pub(crate) fn admitted_abi_kind<'tcx>(
    tcx: TyCtxt<'tcx>,
    signature: ty::FnSig<'tcx>,
    allow_foreign: bool,
) -> Result<ir::AbiKind> {
    if !allow_foreign {
        if signature.abi() != ExternAbi::Rust || signature.c_variadic() {
            return Err("only non-variadic Rust ABI functions are admitted".into());
        }
    } else if signature.c_variadic() {
        return Err("C-variadic functions are unsupported".into());
    }
    match signature.abi() {
        ExternAbi::Rust => Ok(ir::AbiKind::Rust),
        ExternAbi::C { unwind: false } => Ok(ir::AbiKind::C { unwind: false }),
        ExternAbi::System { unwind: false }
            if tcx.sess.target.os == rustc_target::spec::Os::Linux =>
        {
            Ok(ir::AbiKind::System { unwind: false })
        }
        other => Err(format!(
            "ABI {other:?} is unsupported: only non-variadic Rust and \
             non-unwinding `extern \"C\"` / `extern \"system\"` (Linux) \
             functions are admitted"
        )),
    }
}

/// Validate a function-pointer calling convention (`ExternAbi`) for
/// reification, `UnsafeFnPointer` widening, pure `const` function pointers, and
/// `Terminator::CallIndirect`. Admits non-variadic `extern "Rust"`,
/// non-unwinding `extern "C"`, and Linux non-unwinding `extern "system"`;
/// refuses `c_variadic`, unwinding foreign ABIs (`C-unwind`, `system-unwind`),
/// and all exotic ABIs fail-closed.
pub(crate) fn admitted_fn_ptr_abi<'tcx>(
    tcx: TyCtxt<'tcx>,
    abi: ExternAbi,
    c_variadic: bool,
) -> Result<ir::AbiKind> {
    if c_variadic {
        return Err("C-variadic function pointers are unsupported".into());
    }
    match abi {
        ExternAbi::Rust => Ok(ir::AbiKind::Rust),
        ExternAbi::C { unwind: false } => Ok(ir::AbiKind::C { unwind: false }),
        ExternAbi::System { unwind: false }
            if tcx.sess.target.os == rustc_target::spec::Os::Linux =>
        {
            Ok(ir::AbiKind::System { unwind: false })
        }
        other => Err(format!(
            "fn-pointer ABI {other:?} is unsupported: only non-variadic Rust and \
             non-unwinding `extern \"C\"` / `extern \"system\"` (Linux) ABIs are admitted"
        )),
    }
}

/// Extract a signature-only stub body under default Profile v2 aliasing.
#[allow(dead_code)]
pub(crate) fn extract_stub_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    features: crate::capture::FeaturePolicy<'_>,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    extract_stub_body_with_aliasing(tcx, def, features, ir::AliasingMode::NoAliasingV2)
}

/// Extract only the signature (`is_external = true`, `blocks = []`) of an
/// explicitly stubbed `Fn`, `AssocFn`, or `ForeignMod` `extern "Rust"`,
/// non-unwinding `extern "C"`, or Linux `extern "system"` function item under
/// `aliasing_mode`.
///
/// Fails closed on intrinsics, non-lifetime generics, predicates that are not
/// closed ([`crate::mono::check_closed_definition_bounds`]), variadic or
/// unmodeled ABIs, unmodeled codegen attributes (admitting
/// `#[target_feature]`), and any parameter or return type outside the modeled
/// fragment.
pub(crate) fn extract_stub_body_with_aliasing<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    features: crate::capture::FeaturePolicy<'_>,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    if let Some(intrinsic) = tcx.intrinsic(def) {
        return Err(format!(
            "intrinsic `{}` is unsupported: intrinsics cannot be stubbed",
            intrinsic.name
        ));
    }
    if !tcx.sess.opts.unstable_opts.mir_preserve_ub {
        return Err(
            "capture requires -Zmir-preserve-ub so PlaceMention and SwitchInt \
             UB checks survive Runtime(PostCleanup)"
                .into(),
        );
    }
    crate::capture::check_allowed_features(tcx, features)?;
    if tcx.features().ergonomic_clones() {
        return Err(
            "#![feature(ergonomic_clones)] is unsupported during capture: \
             post-capture optimize_use_clone can diverge from captured MIR"
                .into(),
        );
    }
    let mut cur_gen = Some(def.to_def_id());
    while let Some(did) = cur_gen {
        let gens = tcx.generics_of(did);
        for param in &gens.own_params {
            if !matches!(param.kind, ty::GenericParamDefKind::Lifetime) {
                return Err(
                    "generic functions require quantified instantiation obligations".into(),
                );
            }
        }
        cur_gen = gens.parent;
    }
    crate::mono::check_closed_definition_bounds(tcx, def.to_def_id())?;
    let bound_sig = tcx.fn_sig(def).instantiate_identity();
    let normalized_sig = tcx
        .try_normalize_erasing_regions(TypingEnv::fully_monomorphized(), bound_sig)
        .map_err(|_| "failed to normalize stubbed function signature".to_owned())?;
    // Instantiate late-bound lifetime parameters with `ReErased` before
    // querying `tcx.layout_of` inside `ty(...)`; calling `skip_binder()`
    // directly would leak escaping `ReBound` regions into `check_vec_layout`
    // / `verify_addressable_option_layout` and ICE.
    let signature = tcx.instantiate_bound_regions_with_erased(normalized_sig);
    if signature.has_non_region_param()
        || signature.has_non_region_infer()
        || signature.references_error()
    {
        return Err("stubbed function signature remains generic or erroneous".into());
    }
    let abi = admitted_abi_kind(tcx, signature, true)?;
    codegen_attrs_for_def_with_options(tcx, def.to_def_id(), false, true, false)?;
    let (ret_ty, local_tys) = types::with_aliasing_mode(aliasing_mode, || {
        let ret_ty = ty(tcx, signature.output())?;
        let mut local_tys = Vec::with_capacity(1 + signature.inputs().len());
        local_tys.push(ret_ty.clone());
        for &input in signature.inputs() {
            local_tys.push(ty(tcx, input)?);
        }
        Ok::<_, String>((ret_ty, local_tys))
    })?;
    let _ = ret_ty;
    let arg_count = signature.inputs().len();
    let identity = item_identity(tcx, def.to_def_id());
    let extracted = ExtractedBody {
        arg_count,
        is_unsafe: signature.safety().is_unsafe(),
        local_tys,
        blocks: Vec::new(),
        identity,
        is_external: true,
        abi,
        local_callees: Vec::new(),
        instances: Vec::new(),
        fn_ptr_refs: Vec::new(),
        callees: BTreeSet::new(),
        ffi_export: None,
        aliasing_mode,
        tb_local_facts: Vec::new(),
        tb_struct_field_facts: Vec::new(),
    };
    let _ = extracted.clone().resolve(&BTreeMap::new(), &[])?;
    let mut dyn_info = BodyDynInfo::default();
    types::collect_dyn_in_ty(tcx, signature.output(), &mut dyn_info.dyn_traits);
    for &input in signature.inputs() {
        types::collect_dyn_in_ty(tcx, input, &mut dyn_info.dyn_traits);
    }
    Ok((extracted, dyn_info))
}

/// Translate the provider's exact body under `aliasing_mode`, evaluating all
/// `required_consts` compile-time obligations before admitting the body.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L265-L271
pub(crate) fn extract_body_with_aliasing<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &mir::Body<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    body_inner(
        tcx,
        def.to_def_id(),
        None,
        body,
        TypingEnv::fully_monomorphized(),
        features,
        allow_foreign_exports,
        aliasing_mode,
    )
}

/// Translate an explicitly monomorphized body validated by [`crate::mono`]
/// under default Profile v2 aliasing.
#[allow(dead_code)]
pub(crate) fn extract_instantiated_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    resolved: &crate::mono::ResolvedMonoBody<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    extract_instantiated_body_with_aliasing(
        tcx,
        resolved,
        features,
        allow_foreign_exports,
        ir::AliasingMode::NoAliasingV2,
    )
}

/// Translate an explicitly monomorphized body validated by [`crate::mono`]
/// under `aliasing_mode`.
pub(crate) fn extract_instantiated_body_with_aliasing<'tcx>(
    tcx: TyCtxt<'tcx>,
    resolved: &crate::mono::ResolvedMonoBody<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    body_inner(
        tcx,
        resolved.resolved_local.to_def_id(),
        Some(resolved.instance),
        &resolved.body,
        resolved.typing_env,
        features,
        allow_foreign_exports,
        aliasing_mode,
    )
}

/// Translate a monomorphized allowlisted sysroot `core` body
/// ([`crate::sysroot_mono::instantiate_sysroot_instance`]) under
/// `aliasing_mode`.
///
/// The body is the distributed `Runtime(Optimized)` MIR rather than local
/// `Runtime(PostCleanup)` MIR (see [`crate::sysroot_mono`]); every other
/// admission rule is the same as for a local instance body. Sysroot functions
/// have the Rust ABI, so `allow_foreign_exports` never applies.
pub(crate) fn extract_sysroot_body_with_aliasing<'tcx>(
    tcx: TyCtxt<'tcx>,
    sysroot: &crate::sysroot_mono::SysrootMonoBody<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    body_inner(
        tcx,
        sysroot.instance.def_id(),
        Some(sysroot.instance),
        &sysroot.body,
        sysroot.typing_env,
        features,
        false,
        aliasing_mode,
    )
}

fn body_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    instance: Option<ty::Instance<'tcx>>,
    body: &mir::Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    types::with_aliasing_mode(aliasing_mode, || {
        body_inner_in_mode(
            tcx,
            def,
            instance,
            body,
            typing_env,
            features,
            allow_foreign_exports,
            aliasing_mode,
        )
    })
}

fn body_inner_in_mode<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    instance: Option<ty::Instance<'tcx>>,
    body: &mir::Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
    aliasing_mode: ir::AliasingMode,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    // Refuse intrinsics before reading the body: calls to an intrinsic need
    // not execute its fallback body. Once `#![feature(intrinsics)]` is
    // enabled, `intrinsic_raw` "Determines whether an item is an intrinsic"
    // from the `#[rustc_intrinsic]` attribute, even when the function has a
    // fallback body. Calls resolve to `ty::InstanceKind::Intrinsic(def_id)`,
    // and `LowerIntrinsics`, which runs before `Runtime(PostCleanup)`,
    // rewrites calls by intrinsic name in this crate and downstream: a call
    // to `unreachable` becomes `TerminatorKind::Unreachable` even when the
    // fallback body is a benign loop. A contract verified for the fallback
    // body therefore need not describe what callers execute.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/context.rs#L2667-L2673
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L1669-L1689
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/instance.rs#L35-L37
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L649-L663
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lower_intrinsics.rs#L17-L25
    if let Some(intrinsic) = tcx.intrinsic(def) {
        return Err(format!(
            "intrinsic `{}` is unsupported: calls need not execute its fallback body",
            intrinsic.name
        ));
    }
    // RUSTC-WORKAROUND(#4365): MIR UB checks survive only under this flag.
    // Defense in depth: `-Zmir-preserve-ub` disables `RemovePlaceMention` and
    // trivial `SwitchInt` read erasure before `Runtime(PostCleanup)`.
    if !tcx.sess.opts.unstable_opts.mir_preserve_ub {
        return Err(
            "capture requires -Zmir-preserve-ub so PlaceMention and SwitchInt \
             UB checks survive Runtime(PostCleanup)"
                .into(),
        );
    }
    // RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls after capture.
    // Defense in depth: re-enforce the closed positive `#![feature(...)]`
    // allowlist and explicitly refuse `#![feature(ergonomic_clones)]` before
    // per-body translation. Post-capture `optimize_use_clone` in
    // `rustc_codegen_ssa` ("Replace `clone` calls that come from `use`
    // statements with direct copies if possible", guarded by
    // `if tcx.features().ergonomic_clones()`) rewrites `CallSource::Use` calls
    // on `&T` (`T: Copy`) to bitwise copies after `Runtime(PostCleanup)`.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L217-L224
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L350-L407
    crate::capture::check_allowed_features(tcx, features)?;
    if tcx.features().ergonomic_clones() {
        return Err(
            "#![feature(ergonomic_clones)] is unsupported during capture: \
             post-capture optimize_use_clone can diverge from captured MIR"
                .into(),
        );
    }
    // The phase determines the meaning and allowed grammar of MIR. The
    // compiler's phase field records progress through "desugaring and
    // optimization". Refuse another phase instead of guessing how to normalize
    // it into the syntax modeled here.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L211-L216
    // A non-local body is an allowlisted sysroot `core` body, which
    // `sysroot_mono` reads as distributed `Runtime(Optimized)` MIR, checks
    // against its allowlist, and constant-folds before translation.
    let expected_phase = if def.is_local() {
        MirPhase::Runtime(RuntimePhase::PostCleanup)
    } else {
        MirPhase::Runtime(RuntimePhase::Optimized)
    };
    if body.phase != expected_phase {
        return Err(format!("unexpected MIR phase: {:?}", body.phase));
    }
    if !def.is_local()
        && !instance.is_some_and(|inst| {
            crate::sysroot_mono::admitted_sysroot_core_fn(tcx, def, inst.args).is_some()
        })
    {
        return Err(format!(
            "non-local body `{}` is not an allowlisted sysroot core function",
            canonical_def_path(tcx, def)
        ));
    }
    // For injected bodies, "Everything that comes before this `MirPhase`
    // should be skipped." The phase alone cannot establish ordinary lowering.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L302-L309
    if body.injection_phase.is_some() {
        return Err("compiler-injected MIR is unsupported".into());
    }
    // An error-tainted body is not compiler approval. Coroutine state and
    // rust-call tuple spreading need entry/continuation rules absent from this
    // IR. `spread_arg` passes "its individual components at the LLVM level";
    // treating that as ordinary flat arguments would change the call contract.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L227-L257
    if body.tainted_by_errors.is_some() || body.coroutine.is_some() || body.spread_arg.is_some() {
        return Err("tainted, coroutine or spread-argument body is unsupported".into());
    }
    eval_required_consts(tcx, typing_env, body)?;
    // Unrequested generic entry points would require quantified instantiation
    // obligations; compiler completion alone does not prove every future
    // instantiation. Explicit concrete instantiations are admitted only after
    // `mono::instantiate_body` resolves and validates concrete args and trait
    // obligations.
    // `Generics` describes "the formal type/lifetime parameters associated
    // with an item or method", optionally starting with `Self`, and `count`
    // is `self.parent_count + self.own_params.len()`. A method therefore also
    // counts its parent's parameters, including a trait's implicit `Self`.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L112-L116
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L153-L156
    let (signature, identity) = match instance {
        // A static closure body has the untupled signature that its lowered
        // calls use ([`closures::closure_call`]); its synthetic generic
        // parameters are fixed by its non-generic parent.
        None if let Some(local) = def.as_local()
            && tcx.def_kind(def) == rustc_hir::def::DefKind::Closure =>
        {
            (
                closures::closure_body_signature(tcx, local, body, typing_env)?,
                item_identity(tcx, def),
            )
        }
        None => {
            // Admit uninstantiated bodies whose own and parent generics are
            // all `GenericParamDefKind::Lifetime` (of `Lifetime`, `Type`, and
            // `Const`) and whose predicates (`predicates_of` returns "the
            // (elaborated) *predicates* of the definition ... that must be
            // proven true at usage sites") are closed facts
            // ([`crate::mono::check_closed_definition_bounds`]). Walking
            // `parent` covers impl and trait parameters, including a trait's
            // implicit `Self` (a `Type` parameter). Lifetime parameters select
            // no runtime value or layout: [`ty`] ignores the region of
            // `ty::Ref`, so every instantiation of such a body captures to the
            // same IR. Other bounds (including `'a: 'b`) are refused because
            // they would be unrecorded entry assumptions.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L12-L17
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L112-L121
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L416-L423
            let mut cur_gen = Some(def);
            while let Some(did) = cur_gen {
                let gens = tcx.generics_of(did);
                for param in &gens.own_params {
                    if !matches!(param.kind, ty::GenericParamDefKind::Lifetime) {
                        return Err(
                            "generic functions require quantified instantiation obligations".into(),
                        );
                    }
                }
                cur_gen = gens.parent;
            }
            crate::mono::check_closed_definition_bounds(tcx, def)?;
            // With non-lifetime generics refused and bounds closed, the
            // identity instantiation is the only one. Normalize projections and
            // instantiate late-bound regions with `ReErased` so signature types
            // forwarded to `ffi_exports::extract_export` never retain
            // unnormalized aliases or escaping `ReBound` regions.
            let bound_sig = tcx.fn_sig(def).instantiate_identity();
            let normalized_sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| "failed to normalize function signature".to_owned())?;
            let sig = tcx.instantiate_bound_regions_with_erased(normalized_sig);
            (sig, item_identity(tcx, def))
        }
        Some(inst) => {
            let bound_sig = tcx.fn_sig(def).instantiate(tcx, inst.args);
            let normalized_sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| "failed to normalize instantiated function signature".to_owned())?;
            let sig = tcx.instantiate_bound_regions_with_erased(normalized_sig);
            if sig.has_non_region_param() || sig.has_non_region_infer() || sig.references_error() {
                return Err("instantiated function signature remains generic or erroneous".into());
            }
            (sig, instance_identity(tcx, inst))
        }
    };
    // Admit non-variadic `extern "Rust"`, `extern "C"` (`unwind: false`), and
    // Linux `extern "system"` (`unwind: false`, identical to `extern "C"` on
    // Linux). Keep C-variadic functions, every `unwind: true` ABI, and all
    // other calling conventions refused fail-closed.
    // `abi` returns the ABI "including the unwind flag", `c_variadic` answers
    // "Do the function arguments end with a C-style variadic argument?", and
    // `ExternAbi::Rust` is the native Rust ABI ("that's us!").
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L871-L890
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L929-L935
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/extern_abi.rs#L31-L32
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/abi_map.rs#L108-L117
    let abi = admitted_abi_kind(tcx, signature, allow_foreign_exports)?;
    closures::check_closure_escapes(tcx, def, instance, body)?;
    if aliasing_mode != ir::AliasingMode::ConcurrentV2 {
        atomic::check_body(tcx, body)?;
    }
    // Codegen attributes can make calls execute another definition or add
    // entry and link-time obligations that the signature does not record.
    // Foreign-ABI export definitions additionally admit `#[no_mangle]` and
    // `#[export_name = ...]` (recorded in `ffi_exports.json`), while refusing
    // `#[track_caller]` (whose implicit caller-location ABI parameter C callers
    // do not supply) and keeping every other codegen attribute refused.
    codegen_attrs_for_def_with_options(tcx, def, abi.is_rust(), false, !abi.is_rust())?;
    // A cleanup block "lies on an unwind path", and "Unwind blocks must only
    // branch to other unwind blocks." On non-Rust ABIs (`!abi.is_rust()`),
    // refuse every cleanup block before translating locals (preserving
    // diagnostic precedence when a droppable local also has an unsupported
    // type). Under `-Cpanic=abort` for Rust-ABI bodies
    // (`PanicStrategy::Abort`), non-foreign Rust/sysroot calls, `Assert`s, and
    // `Drop`s cannot unwind, so after verifying that no normal edge enters any
    // cleanup block ([`drops::validate_dead_cleanup_blocks`]), cleanup blocks
    // are erased to empty `Terminator::Unsupported` (`cleanup: false`) blocks
    // while preserving all basic-block indices, and `UnwindAction::Cleanup(_)`
    // edges targeting them lower to `ir::UnwindAction::Unreachable`. Under
    // `-Cpanic=unwind` for Rust-ABI bodies (`PanicStrategy::Unwind`), validate
    // cleanup-boundary invariants ([`drops::validate_unwind_cleanup_blocks`])
    // and capture cleanup blocks, `UnwindAction::Cleanup`, `UnwindResume`, and
    // `UnwindTerminate` live into Profile v2.
    let elide_dead_cleanup_blocks =
        abi.is_rust() && tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort;
    let cleanup_blocks_owned = if elide_dead_cleanup_blocks {
        Some(drops::validate_dead_cleanup_blocks(&body.basic_blocks)?)
    } else if abi.is_rust() && tcx.sess.panic_strategy().unwinds() {
        Some(drops::validate_unwind_cleanup_blocks(&body.basic_blocks)?)
    } else {
        if let Some((id, _)) = body
            .basic_blocks
            .iter_enumerated()
            .find(|(_, block)| block.is_cleanup)
        {
            return Err(format!(
                "cleanup block {id:?} is unsupported: export has a local with drop glue; \
                 `Drop::drop` may unwind, so rustc emits cleanup blocks"
            ));
        }
        None
    };
    let unwind_mode = match (elide_dead_cleanup_blocks, cleanup_blocks_owned.as_deref()) {
        (true, Some(blocks)) => drops::UnwindMode::EraseDeadCleanup(blocks),
        (false, Some(blocks)) => drops::UnwindMode::LiveCleanup(blocks),
        _ => drops::UnwindMode::RefuseCleanup,
    };
    // Preserve all compiler local indices and block indices, including unused
    // locals and unreachable blocks. The compiler places arguments "Starting
    // at local 1" and block references index its basic-block vector. Filtering
    // or renumbering would change the subject and require a separate proof.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L207-L209
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L235-L251
    // A dead local whose type the model cannot express is kept with type `()`
    // ([`ir::dead_local_ty`]), so it does not refuse the body. For
    // unconditionally diverging panic-formatting tails and `-Cpanic=abort`
    // dead cleanup blocks ([`compute_panic_format_erasure`]), erased blocks
    // keep their indices as empty `Terminator::Unsupported` blocks and
    // erased-only locals keep their indices retyped to `()` (with remaining
    // live-block storage markers lowered to `Nop`), which is sound because
    // erased blocks fault `.unsupported` if reachable and erased locals have
    // no non-storage use outside them. Under `-Cpanic=abort`, erased blocks
    // leading to an admitted literal-message panic instead become empty
    // `PanicAbort` blocks, and the `!` locals they write keep type `!`.
    let panic_erasure =
        compute_panic_format_erasure(tcx, typing_env, body, unwind_mode)?;
    check_nested_mut_ref_copies(body, &panic_erasure.erased_blocks)?;
    let mentioned = mentioned_locals(body, &panic_erasure);
    let mut local_tys = body
        .local_decls
        .iter_enumerated()
        .map(|(local, decl)| {
            let idx = local.as_usize();
            if panic_erasure.never_locals[idx] {
                Ok(ir::Ty::Never)
            } else if panic_erasure.erased_locals[idx] {
                Ok(ir::Ty::Unit)
            } else {
                ir::dead_local_ty(idx, body.arg_count, mentioned[idx], ty(tcx, decl.ty))
            }
        })
        .collect::<Result<Vec<_>>>()?;
    // Enforce the Profile v2 local type fragment before lowering statements so
    // disallowed local types (e.g. `&&T` or `*const &T`) report the type
    // boundary error rather than secondary statement errors inside the body.
    // The full mixed ref/raw-pointer check (`validate_local_tys`) runs after
    // promoting single-purpose shared `Box<P>` deref temps to `BoxAsRef`.
    // Only non-argument `*const P` locals can be promoted, so if the other
    // locals already mix, the body is refused here, before secondary
    // statement or call errors. Such a local is checked here as the `&P` it
    // may be promoted to, since `&P` admits owned pointees (such as `[S]`
    // for a struct `S`) that `*const P` does not; `ir::Body::try_new`
    // re-checks every local after promotion, so an unpromoted one is still
    // refused. A raw pointer to a `Vec` or `Box` handle is never a promotion
    // candidate (the temporary points at the box's pointee), so it is
    // checked as itself.
    // `FakeForPtrMetadata` temporaries are pre-classified here, exempted from
    // the mixing check, and independently re-validated on the lowered
    // `ir::Body` in `ir::Body::try_new_with_callees`.
    let fake_meta_locals =
        collect_mir_fake_ptr_metadata_locals(body, &local_tys, &panic_erasure.erased_blocks);
    let promotable_view: Vec<ir::Ty> = local_tys
        .iter()
        .enumerate()
        .map(|(i, t)| match t {
            ir::Ty::RawPtr {
                mutability: ir::Mutability::Shared,
                pointee,
            } if i > body.arg_count
                && !matches!(&**pointee, ir::Ty::Vec { .. } | ir::Ty::Box { .. }) =>
            {
                ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: pointee.clone(),
                }
            }
            _ => t.clone(),
        })
        .collect();
    match aliasing_mode {
        ir::AliasingMode::NoAliasingV2 | ir::AliasingMode::ConcurrentV2 => {
            ir::validate_local_ty_fragment(&promotable_view)?
        }
        ir::AliasingMode::TreeBorrowsV3 => ir::validate_local_tb_fragment(&promotable_view)?,
    }
    let mut local_callees = Vec::new();
    let mut seen_callees = BTreeSet::new();
    let mut callees = BTreeSet::new();
    // RUSTC-WORKAROUND(#4367): `Box` deref temporaries are promoted after
    // lowering, so only the unpromotable locals are checked here.
    let mut instances = Vec::new();
    let mut fn_ptr_refs = Vec::new();
    let unpromotable_tys: Vec<ir::Ty> = local_tys
        .iter()
        .enumerate()
        .map(|(i, t)| match t {
            ir::Ty::RawPtr {
                mutability: ir::Mutability::Shared,
                ..
            } if i > body.arg_count => ir::Ty::Unit,
            _ => t.clone(),
        })
        .collect();
    ir::validate_local_tys_for_mode(&unpromotable_tys, &fake_meta_locals, aliasing_mode)?;
    let mut closure_temps = closures::ClosureTemps::new(local_tys.len(), body.basic_blocks.len());
    let mut blocks = body
        .basic_blocks
        .iter_enumerated()
        .map(|(id, block)| {
            let block_cleanup = if elide_dead_cleanup_blocks {
                false
            } else {
                block.is_cleanup
            };
            if panic_erasure.erased_blocks[id.as_usize()] {
                let abort = panic_erasure.abort_terminators[id.as_usize()].clone();
                return Ok((
                    Vec::new(),
                    RawTerminator::Resolved(abort.unwrap_or(ir::Terminator::Unsupported)),
                    block_cleanup,
                ));
            }
            collect_block_callees(tcx, typing_env, body, block, &mut callees);
            let mut statements = block
                .statements
                .iter()
                .enumerate()
                .map(|(index, stmt)| {
                    if panic_erasure.is_erased_storage_stmt(&stmt.kind) {
                        return Ok(ir::Statement::Nop);
                    }
                    let mut fn_ptrs = FnPtrCollector {
                        instances: &mut instances,
                        fn_ptr_refs: &mut fn_ptr_refs,
                    };
                    statement_with_fn_ptrs(
                        tcx,
                        typing_env,
                        &body.local_decls,
                        &stmt.kind,
                        Some(&mut fn_ptrs),
                    )
                    .map_err(|error| format!("{id:?} statement {index}: {error}"))
                })
                .collect::<Result<Vec<_>>>()?;
            // The terminator "should generally ONLY be `None` during
            // construction"; a provided body without one is malformed.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L1327-L1335
            let term = block.terminator.as_ref().ok_or("missing terminator")?;
            let terminator = terminator(
                tcx,
                typing_env,
                body,
                id,
                block_cleanup,
                &term.kind,
                &mut instances,
                &mut fn_ptr_refs,
                unwind_mode,
                &mut closure_temps,
            )
            .map_err(|error| format!("{id:?} terminator: {error}"))?;
            // Untupled closure arguments and elaborated drop preludes are
            // emitted before the lowered terminator (`ClosureTemps`).
            statements.extend(closure_temps.take_prelude());
            Ok((statements, terminator, block_cleanup))
        })
        .collect::<Result<Vec<_>>>()?;
    let (extra_tys, extra_raw_tys, extra_blocks) = closure_temps.into_parts();
    blocks.extend(extra_blocks);
    for (_, term, _) in &blocks {
        if let RawTerminator::LocalCall { callee, .. }
        | RawTerminator::LocalCallNe {
            eq_callee: CalleeRef::Local(callee),
            ..
        }
        | RawTerminator::LocalCallVia {
            callee: CalleeRef::Local(callee),
            ..
        } = term
            && seen_callees.insert(callee.local_def_index.as_u32())
        {
            local_callees.push(*callee);
            // A `CallNe`, `CallVia`, or synthesized user `Drop::drop` callee is
            // reached through a path that `collect_block_callees` does not see,
            // so record its identity here too: sharding orders bodies and
            // computes callee shards from `callees`. An uninstantiated callee's
            // identity is `item_identity`, as for a `Body`; monomorphic
            // `CalleeRef::Instance` targets come from `instances` below.
            callees.insert(item_identity(tcx, callee.to_def_id()));
        }
    }
    local_tys.extend(extra_tys);
    promote_box_as_ref(body.arg_count, &mut local_tys, &mut blocks);
    let (tb_local_facts, tb_struct_field_facts) = tb_meta::extract_body_tb_local_facts(
        tcx,
        typing_env,
        body,
        &panic_erasure.erased_locals,
        &panic_erasure.never_locals,
        &local_tys,
        &extra_raw_tys,
        aliasing_mode,
    )?;
    // fn_sig lowers ordinary declarations with "sig.header.safety()";
    // lower_fn_ty preserves it with ".set_safety(safety)". FnSig::safety
    // delegates to the getter documented as "Returns the safety mode."
    // hir::Safety::is_unsafe is "!self.is_safe()", with Unsafe/Safe mapped
    // to false/true by is_safe. Read declaration safety from that signature,
    // not from whether this scalar MIR happens to contain unsafe operations.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/collect.rs#L1066-L1084
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/hir_ty_lowering/mod.rs#L3434-L3458
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L882-L885
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L925-L927
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L4610-L4621
    //
    // The model uses this bit to decide whether reviewed caller requirements
    // apply. `codegen_attrs_for_def_with_options` above excludes
    // `#[target_feature]` and section attributes on all definitions, and
    // excludes unsafe symbol attributes on Rust-ABI definitions; for opt-in
    // foreign-ABI definitions (`--allow-foreign-exports`), non-reserved
    // `#[no_mangle]`/`#[export_name]` bindings are recorded in
    // `ffi_exports.json` alongside the residual `ambient.symbol_binding`
    // obligation. Pointer-free syntax alone does not authorize treating an
    // unsafe declaration as an unrestricted safe entry point.
    let ffi_export = if !abi.is_rust() {
        let Some(local) = def.as_local() else {
            return Err("a non-local body cannot be a foreign-ABI export".into());
        };
        Some(crate::ffi_exports::extract_export(
            tcx, local, instance, signature, &identity, abi, typing_env,
        )?)
    } else {
        None
    };
    for &callee_ref in &fn_ptr_refs {
        if let CalleeRef::Local(callee) = callee_ref
            && seen_callees.insert(callee.local_def_index.as_u32())
        {
            local_callees.push(callee);
            callees.insert(item_identity(tcx, callee.to_def_id()));
        }
    }
    // A generic callee is recorded under its instance identity
    // (`collect_local_callee_identities`), the identity its captured body
    // gets, so sharding sees the edge.
    for &instance in &instances {
        callees.insert(instance_identity(tcx, instance));
    }
    let extracted = ExtractedBody {
        arg_count: body.arg_count,
        is_unsafe: signature.safety().is_unsafe(),
        local_tys,
        blocks,
        identity,
        is_external: false,
        abi,
        local_callees,
        instances,
        fn_ptr_refs,
        callees,
        ffi_export,
        aliasing_mode,
        tb_local_facts,
        tb_struct_field_facts,
    };
    // Run single-body structural and type validation immediately so an
    // unsupported body reports its diagnostic even before cross-body
    // resolution.
    let mut dummy_indices = BTreeMap::new();
    for callee in &extracted.local_callees {
        dummy_indices.insert(callee.local_def_index.as_u32(), 0);
    }
    let dummy_instance_indices = vec![0; extracted.instances.len()];
    let _ = extracted.clone().resolve(&dummy_indices, &dummy_instance_indices)?;
    let dyn_info = types::collect_dyn_uses_from_body(
        tcx,
        typing_env,
        body,
        &mentioned,
        &panic_erasure.erased_blocks,
    );
    Ok((extracted, dyn_info))
}
