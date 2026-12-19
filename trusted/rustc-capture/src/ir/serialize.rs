// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use serde::ser::SerializeSeq;
use serde::{Serialize, Serializer};

use super::body::Body;
use super::rvalues::{AliasingMode, Operand};
use super::terminators::{Terminator, VTableDesc, check_call_via_callee};
use super::types::{Mutability, Ty, check_rec_tys};

pub(super) fn serialize_u128_decimal<S: Serializer>(val: &u128, serializer: S) -> Result<S::Ok, S::Error> {
    serializer.serialize_str(&val.to_string())
}

pub(super) fn serialize_u128_slice_decimal<S: Serializer>(
    vals: &[u128],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut seq = serializer.serialize_seq(Some(vals.len()))?;
    for val in vals {
        seq.serialize_element(&val.to_string())?;
    }
    seq.end()
}

pub(super) fn serialize_switch_targets_decimal<S: Serializer>(
    targets: &[(u128, u32)],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let mut seq = serializer.serialize_seq(Some(targets.len()))?;
    for (val, block) in targets {
        seq.serialize_element(&(val.to_string(), *block))?;
    }
    seq.end()
}

pub(super) fn serialize_boxed_ty<S: Serializer>(val: &Ty, serializer: S) -> Result<S::Ok, S::Error> {
    let v = serde_json::to_value(val).map_err(serde::ser::Error::custom)?;
    v.serialize(serializer)
}

pub(super) fn serialize_ty_slice<S: Serializer>(vals: &[Ty], serializer: S) -> Result<S::Ok, S::Error> {
    let mut seq = serializer.serialize_seq(Some(vals.len()))?;
    for val in vals {
        let v = serde_json::to_value(val).map_err(serde::ser::Error::custom)?;
        seq.serialize_element(&v)?;
    }
    seq.end()
}

/// Compilation crate type explicitly authorized for capture.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CrateType {
    #[default]
    Lib,
    Bin,
}

impl CrateType {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Lib => "lib",
            Self::Bin => "bin",
        }
    }
}

/// Panic unwinding strategy explicitly configured for capture.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum PanicStrategy {
    #[default]
    Unwind,
    Abort,
}

impl PanicStrategy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unwind => "unwind",
            Self::Abort => "abort",
        }
    }
}

/// Single authoritative capture scope recorded on [`Program`] and matching
/// the `scope` schema of `cargo-anneal verify`.
///
/// `lean::render` inspects only the enum variant (`SelectedUnit` vs `Crate`)
/// when emitting `Trusted.MirAst.VerificationScope`, so raw selector strings
/// never enter the emitted Lean subject while remaining available in
/// `capture.json` for receipt authentication.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub struct Instantiation {
    pub path: String,
    pub args: Vec<String>,
}
/// Closed allowlist of formatting and diagnostic traits whose crate-local
/// impls may be excluded from `--scope crate` capture once proven unreachable
/// from every verified body.
///
/// Variant order matches lexicographical canonical path order so
/// `BTreeSet<ExcludedTrait>` serializes deterministically.
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Deserialize, serde::Serialize,
)]
pub enum ExcludedTrait {
    #[serde(rename = "core::error::Error")]
    Error,
    #[serde(rename = "core::fmt::Debug")]
    Debug,
    #[serde(rename = "core::fmt::Display")]
    Display,
}

impl ExcludedTrait {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "core::error::Error",
            Self::Debug => "core::fmt::Debug",
            Self::Display => "core::fmt::Display",
        }
    }

    pub fn parse_canonical(raw: &str) -> Result<Self, String> {
        match raw {
            "core::error::Error" => Ok(Self::Error),
            "core::fmt::Debug" => Ok(Self::Debug),
            "core::fmt::Display" => Ok(Self::Display),
            _ => Err(format!(
                "trait `{raw}` is not in the closed --exclude-trait allowlist \
                 (allowed: core::error::Error, core::fmt::Debug, core::fmt::Display)"
            )),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Scope {
    SelectedUnit {
        roots: BTreeSet<String>,
        #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
        instantiations: BTreeSet<Instantiation>,
    },
    Crate {
        #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
        excluded_traits: BTreeSet<ExcludedTrait>,
    },
}

/// Validated captured program enforcing non-empty selected-unit targets,
/// non-empty bodies, and pairwise-distinct function identities
/// (`Trusted.MirSemantics.bodiesHaveUniqueIdentities`).
#[derive(Debug, Serialize)]
pub struct Program {
    pub(super) scope: Scope,
    pub(super) overflow_checks: bool,
    pub(super) panic: PanicStrategy,
    pub(super) has_local_panic_handler: bool,
    pub(super) mir_profile_version: u32,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(super) vtables: Vec<VTableDesc>,
    pub(super) bodies: Vec<Body>,
}

fn validate_vtable_desc(vt: &VTableDesc, bodies: &[Body]) -> Result<(), String> {
    if !vt.concrete_ty.is_dyn_v2_concrete_ty() {
        return Err(format!(
            "vtable concrete receiver type {:?} is not an admissible Profile v2 dyn receiver",
            vt.concrete_ty
        ));
    }
    if vt.concrete_ty.v2_layout() != Some((vt.size, vt.align_log2)) {
        return Err(format!(
            "vtable layout ({}, {}) disagrees with concrete receiver type {:?}",
            vt.size, vt.align_log2, vt.concrete_ty
        ));
    }
    let mut seen_slots = BTreeSet::new();
    for entry in &vt.methods {
        if !seen_slots.insert(entry.slot_idx) {
            return Err(format!(
                "duplicate vtable method slot index {} on trait {}",
                entry.slot_idx, vt.trait_id
            ));
        }
        let callee_body = bodies.get(entry.callee).ok_or_else(|| {
            format!(
                "vtable method callee index {} out of bounds for {} bodies",
                entry.callee,
                bodies.len()
            )
        })?;
        if callee_body.is_external || callee_body.is_unsafe {
            return Err(format!(
                "vtable method callee {} must be non-external and safe",
                callee_body.identity
            ));
        }
        if callee_body.arg_count == 0 || callee_body.arg_count >= callee_body.local_tys.len() {
            return Err(format!(
                "vtable method callee {} has invalid argument count {}",
                callee_body.identity, callee_body.arg_count
            ));
        }
        let expected_self = Ty::Ref {
            mutability: if entry.requires_mut {
                Mutability::Mut
            } else {
                Mutability::Shared
            },
            pointee: Box::new(vt.concrete_ty.clone()),
        };
        if callee_body.local_tys.get(1) != Some(&expected_self) {
            return Err(format!(
                "vtable method callee {} self parameter {:?} disagrees with expected {expected_self:?}",
                callee_body.identity,
                callee_body.local_tys.get(1)
            ));
        }
    }
    Ok(())
}

impl Program {
    #[cfg(test)]
    pub fn try_new(scope: Scope, bodies: Vec<Body>) -> Result<Self, String> {
        Self::try_new_with_options(scope, false, PanicStrategy::Unwind, false, bodies)
    }

    #[cfg(test)]
    pub fn try_new_with_options(
        scope: Scope,
        overflow_checks: bool,
        panic: PanicStrategy,
        has_local_panic_handler: bool,
        bodies: Vec<Body>,
    ) -> Result<Self, String> {
        Self::try_new_with_options_mode_and_vtables(
            scope,
            overflow_checks,
            panic,
            has_local_panic_handler,
            AliasingMode::NoAliasingV2,
            bodies,
            Vec::new(),
        )
    }

    #[allow(dead_code)]
    pub fn try_new_with_aliasing_mode(
        scope: Scope,
        overflow_checks: bool,
        panic: PanicStrategy,
        has_local_panic_handler: bool,
        aliasing_mode: AliasingMode,
        bodies: Vec<Body>,
    ) -> Result<Self, String> {
        Self::try_new_with_options_mode_and_vtables(
            scope,
            overflow_checks,
            panic,
            has_local_panic_handler,
            aliasing_mode,
            bodies,
            Vec::new(),
        )
    }

    #[allow(dead_code)]
    pub fn try_new_with_options_and_vtables(
        scope: Scope,
        overflow_checks: bool,
        panic: PanicStrategy,
        has_local_panic_handler: bool,
        bodies: Vec<Body>,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        Self::try_new_with_options_mode_and_vtables(
            scope,
            overflow_checks,
            panic,
            has_local_panic_handler,
            AliasingMode::NoAliasingV2,
            bodies,
            vtables,
        )
    }

    pub fn try_new_with_options_mode_and_vtables(
        scope: Scope,
        overflow_checks: bool,
        panic: PanicStrategy,
        has_local_panic_handler: bool,
        aliasing_mode: AliasingMode,
        bodies: Vec<Body>,
        vtables: Vec<VTableDesc>,
    ) -> Result<Self, String> {
        if let Scope::SelectedUnit { roots, instantiations } = &scope
            && roots.is_empty()
            && instantiations.is_empty()
        {
            return Err("selected-unit scope must contain at least one root or instantiation".into());
        }
        if bodies.is_empty() {
            return Err("captured program contains no executable bodies".into());
        }
        if aliasing_mode == AliasingMode::NoAliasingV2
            && let Some(body) = bodies
                .iter()
                .find(|b| b.aliasing_mode != AliasingMode::NoAliasingV2)
        {
            return Err(format!(
                "body `{}` was validated under {:?} and cannot be included in a \
                 NoAliasingV2 (mirProfileVersion = 2) program",
                body.identity, body.aliasing_mode
            ));
        }
        if aliasing_mode == AliasingMode::ConcurrentV2
            && let Some(body) = bodies
                .iter()
                .find(|b| b.aliasing_mode == AliasingMode::TreeBorrowsV3)
        {
            return Err(format!(
                "body `{}` was validated under TreeBorrowsV3 and cannot be included in a \
                 ConcurrentV2 (mirProfileVersion = 2) program",
                body.identity
            ));
        }
        let mut identities = BTreeSet::new();
        for body in &bodies {
            if !identities.insert(body.identity.as_str()) {
                return Err(format!(
                    "ambiguous captured function identity: {}",
                    body.identity
                ));
            }
        }
        check_rec_tys(
            bodies
                .iter()
                .flat_map(|b| b.local_tys.iter())
                .chain(vtables.iter().map(|vt| &vt.concrete_ty)),
        )?;
        let mut seen_vtable_keys: Vec<(u32, &Ty)> = Vec::with_capacity(vtables.len());
        for vt in &vtables {
            validate_vtable_desc(vt, &bodies)?;
            if seen_vtable_keys
                .iter()
                .any(|(tid, cty)| *tid == vt.trait_id && **cty == vt.concrete_ty)
            {
                return Err(format!(
                    "duplicate vtable entry for trait {} and concrete type {:?}",
                    vt.trait_id, vt.concrete_ty
                ));
            }
            seen_vtable_keys.push((vt.trait_id, &vt.concrete_ty));
        }
        let vtable_trait_ids: BTreeSet<u32> = vtables
            .iter()
            .filter(|vt| vt.concrete_ty.is_inhabited_v2())
            .map(|vt| vt.trait_id)
            .collect();
        for body in &bodies {
            if body.vtables != vtables {
                return Err(format!(
                    "body {} vtables disagree with program vtables",
                    body.identity
                ));
            }
            let mut referenced_traits = BTreeSet::new();
            body.collect_dyn_trait_ids(&mut referenced_traits);
            for trait_id in referenced_traits {
                if !vtable_trait_ids.contains(&trait_id) {
                    return Err(format!(
                        "body {} references dyn trait {trait_id} with zero matching vtable descriptors",
                        body.identity
                    ));
                }
            }
            for block in &body.blocks {
                if let Terminator::VtableCall {
                    trait_id,
                    slot_idx,
                    args,
                    dst,
                    ..
                } = &block.terminator
                {
                    let Some(Operand::Copy { local: recv_local } | Operand::Move { local: recv_local }) =
                        args.first()
                    else {
                        return Err("VtableCall self receiver must be a local operand".into());
                    };
                    let Ty::Ref { mutability: recv_mut, .. } = &body.local_tys[*recv_local as usize]
                    else {
                        return Err("VtableCall self receiver must be &dyn Trait".into());
                    };
                    let mut matched_vtable = false;
                    for vt in vtables.iter().filter(|vt| vt.trait_id == *trait_id) {
                        matched_vtable = true;
                        let Some(entry) = vt.methods.iter().find(|e| e.slot_idx == *slot_idx)
                        else {
                            return Err(format!(
                                "vtable for trait {} concrete type {:?} is missing method slot {}",
                                vt.trait_id, vt.concrete_ty, slot_idx
                            ));
                        };
                        let callee_body = &bodies[entry.callee];
                        if entry.requires_mut && *recv_mut != Mutability::Mut {
                            return Err(format!(
                                "VtableCall on shared &dyn Trait invokes &mut method {}",
                                callee_body.identity
                            ));
                        }
                        if args.len() != callee_body.arg_count {
                            return Err(format!(
                                "vtable call argument count {} disagrees with callee {} arity {}",
                                args.len(),
                                callee_body.identity,
                                callee_body.arg_count
                            ));
                        }
                        let dst_ty = &body.local_tys[*dst as usize];
                        if *dst_ty != callee_body.local_tys[0] {
                            return Err(format!(
                                "vtable call destination {dst_ty:?} disagrees with callee {} return type {:?}",
                                callee_body.identity,
                                callee_body.local_tys[0]
                            ));
                        }
                        for (idx, arg) in args.iter().enumerate().skip(1) {
                            let arg_ty = match arg {
                                Operand::Copy { local } | Operand::Move { local } => {
                                    &body.local_tys[*local as usize]
                                }
                                Operand::Constant { ty, .. } => ty,
                                Operand::CopyPlace { .. } | Operand::MovePlace { .. } => {
                                    return Err(format!(
                                        "vtable call argument {idx} must be unprojected"
                                    ));
                                }
                            };
                            let param_ty = &callee_body.local_tys[1 + idx];
                            if arg_ty != param_ty {
                                return Err(format!(
                                    "vtable call argument {idx} type {arg_ty:?} disagrees with callee {} parameter {param_ty:?}",
                                    callee_body.identity
                                ));
                            }
                        }
                    }
                    if !matched_vtable {
                        return Err(format!(
                            "VtableCall for trait {trait_id} in {} has zero matching vtable descriptors",
                            body.identity
                        ));
                    }
                }
                if let Terminator::CallVia {
                    via,
                    callee,
                    args,
                    dst,
                    ..
                } = &block.terminator
                {
                    let callee_body = bodies.get(*callee).ok_or_else(|| {
                        format!(
                            "call target body index {callee} out of bounds for {} bodies",
                            bodies.len()
                        )
                    })?;
                    check_call_via_callee(&body.local_tys, via, args, *dst, callee_body)?;
                }
                for stmt in &block.statements {
                    let mut out_of_bounds = None;
                    stmt.for_each_fn_ptr_callee(&mut |callee| {
                        if callee >= bodies.len() && out_of_bounds.is_none() {
                            out_of_bounds = Some(callee);
                        }
                    });
                    if let Some(callee) = out_of_bounds {
                        return Err(format!(
                            "fn pointer callee body index {callee} out of bounds for {} bodies",
                            bodies.len()
                        ));
                    }
                }
                {
                    let mut out_of_bounds = None;
                    block.terminator.for_each_fn_ptr_callee(&mut |callee| {
                        if callee >= bodies.len() && out_of_bounds.is_none() {
                            out_of_bounds = Some(callee);
                        }
                    });
                    if let Some(callee) = out_of_bounds {
                        return Err(format!(
                            "fn pointer callee body index {callee} out of bounds for {} bodies",
                            bodies.len()
                        ));
                    }
                }
                if let Terminator::Call {
                    callee, args, dst, ..
                }
                | Terminator::CallNe {
                    eq_callee: callee,
                    args,
                    dst,
                    ..
                } = &block.terminator
                {
                    let callee_body = bodies.get(*callee).ok_or_else(|| {
                        format!(
                            "call target body index {callee} out of bounds for {} bodies",
                            bodies.len()
                        )
                    })?;
                    if args.len() != callee_body.arg_count {
                        return Err(format!(
                            "call argument count {} disagrees with callee {} arity {}",
                            args.len(),
                            callee_body.identity,
                            callee_body.arg_count
                        ));
                    }
                    let dst_ty = &body.local_tys[*dst as usize];
                    if *dst_ty != callee_body.local_tys[0] {
                        return Err(format!(
                            "call destination type {dst_ty:?} disagrees with callee {} return type {:?}",
                            callee_body.identity,
                            callee_body.local_tys[0]
                        ));
                    }
                    for (idx, arg) in args.iter().enumerate() {
                        let arg_ty = match arg {
                            Operand::Copy { local } | Operand::Move { local } => {
                                &body.local_tys[*local as usize]
                            }
                            Operand::Constant { ty, .. } => ty,
                            Operand::CopyPlace { .. } | Operand::MovePlace { .. } => {
                                return Err(format!(
                                    "call argument {idx} must be an unprojected local or constant"
                                ));
                            }
                        };
                        let param_ty = &callee_body.local_tys[1 + idx];
                        if arg_ty != param_ty {
                            return Err(format!(
                                "call argument {idx} type {arg_ty:?} disagrees with callee {} parameter type {param_ty:?}",
                                callee_body.identity
                            ));
                        }
                    }
                }
            }
        }
        // Profile v1 (`callsAdmitted`) refuses every `Call` whose callee is an
        // `unsafe fn`, while Profile v2 (`bodyCallAdmittedV2` + call-site
        // `CallSiteSafetyV2` discharge in `ProgramVerifiedV2`/`MirProfileV2`)
        // and Profile v3 (`bodyCallAdmittedTb` + `CallSiteSafetyTbWith`) admit
        // them. Route any program containing such a call to Profile v2 when
        // Tree Borrows Profile v3 is not already selected.
        let calls_unsafe_callee = bodies.iter().any(|body| {
            body.blocks.iter().any(|block| {
                matches!(
                    &block.terminator,
                    Terminator::Call { callee, .. }
                        if bodies.get(*callee).is_some_and(|c| c.is_unsafe)
                )
            })
        });
        let uses_profile_v2 = !vtables.is_empty()
            || calls_unsafe_callee
            || bodies.iter().any(|body| body.profile_v2_trigger().is_some());
        let mir_profile_version = if aliasing_mode == AliasingMode::TreeBorrowsV3 {
            3
        } else if aliasing_mode == AliasingMode::ConcurrentV2 || uses_profile_v2 {
            2
        } else {
            1
        };
        Ok(Self {
            scope,
            overflow_checks,
            panic,
            has_local_panic_handler,
            mir_profile_version,
            vtables,
            bodies,
        })
    }

    pub fn scope(&self) -> &Scope {
        &self.scope
    }

    pub fn overflow_checks(&self) -> bool {
        self.overflow_checks
    }

    pub fn panic(&self) -> PanicStrategy {
        self.panic
    }

    pub fn has_local_panic_handler(&self) -> bool {
        self.has_local_panic_handler
    }

    pub fn mir_profile_version(&self) -> u32 {
        self.mir_profile_version
    }

    pub fn vtables(&self) -> &[VTableDesc] {
        &self.vtables
    }

    pub fn bodies(&self) -> &[Body] {
        &self.bodies
    }
}

/// Linkage mode observed for `rustc_driver::run_compiler` in the live process.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DriverLinkage {
    /// `rustc_driver::run_compiler` lives in a dynamically loaded
    /// `librustc_driver-*.so` verified against the sysroot.
    DynamicDso,
    /// `rustc_driver::run_compiler` is statically linked into the capture
    /// executable itself (zero `librustc_driver-*.so` mapped).
    StaticExe,
}

/// Authenticated compiler driver identity returned by Linux residency checks
/// and recorded in the capture manifest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DriverIdentity {
    pub linkage: DriverLinkage,
    pub driver_sha256: String,
    pub dso_digests: BTreeMap<String, String>,
}

#[derive(Debug, Serialize)]
pub struct Compiler {
    pub commit: &'static str,
    pub version: &'static str,
    pub sysroot: PathBuf,
    pub rustc_sha256: String,
    pub driver: DriverIdentity,
}

/// Standard-library crate admitted by the explicit `--stdlib-crate`
/// capability. Only `core` is modeled: it links no other crate, so all of its
/// language items are its own definitions. `alloc` and `std` additionally
/// need hashed `--extern` admission and are not representable here yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum StdlibCrate {
    Core,
}

impl StdlibCrate {
    pub const fn crate_name(self) -> &'static str {
        match self {
            Self::Core => "core",
        }
    }
}

#[derive(Debug, Serialize)]
pub struct Configuration {
    pub crate_root: PathBuf,
    pub crate_name: String,
    pub crate_type: CrateType,
    pub panic: PanicStrategy,
    pub edition: String,
    pub target: String,
    pub cfg: Vec<String>,
    pub env: BTreeMap<String, String>,
    pub opt_level: u8,
    pub debug_assertions: bool,
    pub overflow_checks: bool,
    pub mir_preserve_ub: bool,
    pub pointer_bits: u64,
    pub endian: &'static str,
    pub declared_source_files: Vec<PathBuf>,
    /// Present only under the explicit `--stdlib-crate` capability, which
    /// admits crate-local language items and selection-only metadata
    /// emission (see `capture::check_stdlib_capability`). Omitted otherwise
    /// so default captures keep their exact manifest bytes, and so a receipt
    /// that embeds this configuration discloses every relaxation in effect.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stdlib_crate: Option<StdlibCrate>,
    /// Unstable features the operator admitted on a normal crate with
    /// `--allow-unstable-feature` (sorted). This and the following feature
    /// lists are omitted when empty, so default captures keep their exact
    /// manifest bytes.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub allowed_unstable_features: Vec<String>,
    /// Unstable features that `tcx.features()` reports the crate enabled
    /// (sorted), each a member of `allowed_unstable_features`.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub observed_unstable_features: Vec<String>,
    /// The subset of `observed_unstable_features` that `rustc` marks
    /// incomplete (sorted).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub incomplete_observed_unstable_features: Vec<String>,
    /// Language features the crate enables with `#![feature(...)]` that the
    /// pinned compiler has already stabilized (sorted). They activate no
    /// unstable behavior and do not taint.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub stabilized_features_present: Vec<String>,
    /// Canonical paths explicitly stubbed via `--assume-stub` or
    /// `#[anneal::assume_stub(reason = "...")]` (sorted and deduplicated).
    /// Omitted when empty so default captures keep their exact manifest bytes.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub assumed_stubs: Vec<String>,
    /// True only when `--allow-foreign-exports` was explicitly passed to
    /// `anneal-rustc-capture` to admit non-variadic, non-unwinding foreign-ABI
    /// export definitions and emit `ffi_exports.json`. Omitted when false so
    /// default Rust-only captures keep their exact manifest bytes.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub allow_foreign_exports: bool,
    /// SHA-256 digest of each `--extern` artifact loaded by the compilation
    /// (`name -> sha256`). Omitted when empty so captures without `--extern`
    /// keep their exact manifest bytes.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub externs: BTreeMap<String, String>,
    /// True only when `--allow-pruned-native-libraries` admitted crate-local
    /// or `--extern` `#[link]` native-library directives. Omitted when false.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub pruned_native_libraries: bool,
    /// True only when `--experimental-tree-borrows` was explicitly passed to
    /// `anneal-rustc-capture` to emit MIR Profile v3
    /// (`mir_profile_version = 3`). Omitted when false so default captures
    /// keep their exact manifest bytes.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub experimental_tree_borrows: bool,
    /// True only when `--concurrent` was explicitly passed to
    /// `anneal-rustc-capture` to admit `UnsafeCell<T>`, `Atomic<T>`,
    /// `Ordering`, and confined raw pointers under Profile v2. Omitted when
    /// false so default captures keep their exact manifest bytes.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub concurrent: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct SourceFile {
    pub path: PathBuf,
    pub sha256: String,
    pub read_kind: &'static str,
}

/// Inventory every compiler definition independently of successful translation.
/// Separate required/selected flags expose unsupported unselected items without
/// implying that a selected-unit proof covers them.
#[derive(Debug, Serialize)]
pub struct CensusItem {
    pub def_id: u32,
    pub path: String,
    pub kind: String,
    pub has_body: bool,
    pub selected: bool,
    pub required: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub excluded_by: Option<ExcludedTrait>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub assumed_stub_reason: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct SelectedBody {
    pub def_id: u32,
    pub path: String,
    pub body_index: usize,
}

#[derive(Debug, Serialize)]
pub struct SelectedFamily {
    pub def_id: u32,
    pub path: String,
    pub slug: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct FamilyShardEntry {
    pub module: String,
    pub path: String,
    pub sha256: String,
}

#[derive(Debug, Serialize)]
pub struct Unsupported {
    pub def_id: u32,
    pub path: String,
    pub reason: String,
}

/// Bind the proof subject to the compilation and observed input evidence.
/// JSON metadata supports host authentication and coverage checks, with
/// `program.scope` serving as the single authoritative scope for both receipt
/// authentication and `lean::render`; only the owned `program` constructors
/// are rendered into the Lean subject.
#[derive(Debug, Serialize)]
pub struct Manifest {
    pub schema_version: u32,
    pub compiler: Compiler,
    pub configuration: Configuration,
    pub source_files: Vec<SourceFile>,
    pub census: Vec<CensusItem>,
    pub selected: Vec<SelectedBody>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub selected_families: Vec<SelectedFamily>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub families_lean_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub families_shards: Vec<FamilyShardEntry>,
    pub unsupported: Vec<Unsupported>,
    pub program: Program,
}

impl Manifest {
    /// Permute `program.bodies` into canonical callee-first shard order
    /// (`new_bodies[new_idx] = old_bodies[permutation[new_idx]]`) while
    /// remapping every `selected[i].body_index` to its new `DefId`.
    pub fn reorder_bodies(&mut self, permutation: &[usize]) -> Result<(), String> {
        let n = self.program.bodies.len();
        if permutation.len() != n {
            return Err(format!(
                "body permutation length {} disagrees with body count {n}",
                permutation.len()
            ));
        }
        let mut old_to_new = vec![None; n];
        for (new_idx, &old_idx) in permutation.iter().enumerate() {
            let Some(slot) = old_to_new.get_mut(old_idx) else {
                return Err(format!("body permutation index {old_idx} out of bounds for {n}"));
            };
            if slot.is_some() {
                return Err(format!("duplicate body index {old_idx} in permutation"));
            }
            *slot = Some(new_idx);
        }
        let mut old_opts: Vec<Option<Body>> =
            std::mem::take(&mut self.program.bodies).into_iter().map(Some).collect();
        let mut new_bodies = Vec::with_capacity(n);
        for &old_idx in permutation {
            let mut body = old_opts[old_idx]
                .take()
                .ok_or_else(|| format!("missing body at {old_idx}"))?;
            // Remap every intra-crate callee body index into the new
            // canonical callee-first body numbering so call targets stay bound
            // to the exact same `Body` after sharding. The match is exhaustive
            // so that a new terminator with a body index cannot be missed.
            for block in &mut body.blocks {
                for stmt in &mut block.statements {
                    stmt.try_visit_fn_ptr_callees_mut(&mut |callee| {
                        *callee = old_to_new
                            .get(*callee)
                            .and_then(|opt| *opt)
                            .ok_or_else(|| {
                                format!("fn pointer callee index {} out of bounds", *callee)
                            })?;
                        Ok::<(), String>(())
                    })?;
                }
                block.terminator.try_visit_fn_ptr_callees_mut(&mut |callee| {
                    *callee = old_to_new
                        .get(*callee)
                        .and_then(|opt| *opt)
                        .ok_or_else(|| {
                            format!("fn pointer callee index {} out of bounds", *callee)
                        })?;
                    Ok::<(), String>(())
                })?;
                let callee = match &mut block.terminator {
                    Terminator::Call { callee, .. }
                    | Terminator::CallNe {
                        eq_callee: callee, ..
                    }
                    | Terminator::CallVia { callee, .. } => callee,
                    Terminator::Goto { .. }
                    | Terminator::SwitchInt { .. }
                    | Terminator::Assert { .. }
                    | Terminator::CoreCall { .. }
                    | Terminator::SysrootCall { .. }
                    | Terminator::VtableCall { .. }
                    | Terminator::CallIndirect { .. }
                    | Terminator::OsSync { .. }
                    | Terminator::Drop { .. }
                    | Terminator::Ret
                    | Terminator::UnwindResume
                    | Terminator::Unreachable
                    | Terminator::Unsupported => continue,
                };
                *callee = old_to_new
                    .get(*callee)
                    .and_then(|opt| *opt)
                    .ok_or_else(|| format!("call callee index {} out of bounds", *callee))?;
            }
            for vt in &mut body.vtables {
                for entry in &mut vt.methods {
                    entry.callee = old_to_new
                        .get(entry.callee)
                        .and_then(|opt| *opt)
                        .ok_or_else(|| {
                            format!("vtable callee index {} out of bounds", entry.callee)
                        })?;
                }
            }
            new_bodies.push(body);
        }
        let aliasing_mode = if self.program.mir_profile_version == 3 {
            AliasingMode::TreeBorrowsV3
        } else if self.configuration.concurrent {
            AliasingMode::ConcurrentV2
        } else {
            AliasingMode::NoAliasingV2
        };
        let mut new_vtables = std::mem::take(&mut self.program.vtables);
        for vt in &mut new_vtables {
            for entry in &mut vt.methods {
                entry.callee = old_to_new
                    .get(entry.callee)
                    .and_then(|opt| *opt)
                    .ok_or_else(|| format!("vtable callee index {} out of bounds", entry.callee))?;
            }
        }
        self.program = Program::try_new_with_options_mode_and_vtables(
            self.program.scope.clone(),
            self.program.overflow_checks,
            self.program.panic,
            self.program.has_local_panic_handler,
            aliasing_mode,
            new_bodies,
            new_vtables,
        )?;
        for sel in &mut self.selected {
            sel.body_index = old_to_new
                .get(sel.body_index)
                .and_then(|opt| *opt)
                .ok_or_else(|| format!("selected body_index {} out of bounds", sel.body_index))?;
        }
        Ok(())
    }
}
