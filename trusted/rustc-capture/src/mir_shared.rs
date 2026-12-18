// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure, MIR-phase-agnostic helpers shared between concrete monomorphic
//! extraction ([`crate::extract`]) and generic family lowering
//! ([`crate::family`]).
//!
//! Concrete extraction lowers monomorphized bodies
//! (`TypingEnv::fully_monomorphized`) into [`crate::ir`], while family
//! lowering lowers unmonomorphized generic bodies
//! (`TypingEnv::non_body_analysis`) into [`crate::family::ir`]. Both phases
//! stay strictly separate; this module collects only the pure compiler-query,
//! path, identity, sysroot-classification, codegen-attribute, MIR-body
//! validation, rodata/scalar constant decoding, and MIR operator mapping
//! helpers shared by both pipelines.

use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    ops::ControlFlow,
};

use rustc_abi::{BackendRepr, Endian, HasDataLayout, Scalar, Size};
use rustc_ast::Mutability;
use rustc_hir::{
    attrs::{InlineAttr, OptimizeAttr},
    def::DefKind,
    intravisit,
};
use rustc_middle::{
    middle::codegen_fn_attrs::{CodegenFnAttrFlags, CodegenFnAttrs, SanitizerFnAttrs},
    mir,
    mir::interpret::{AllocRange, Allocation, GlobalAlloc, Provenance},
    ty::{self, TyCtxt, TypeFoldable, TypeSuperFoldable, TypingEnv},
};
use rustc_span::def_id::{CrateNum, DefId, LocalDefId};
use sha2::{Digest, Sha256};

use crate::ir::{self, ConstLit};

type Result<T> = std::result::Result<T, String>;

// ============================================================================
// Canonical Paths, Identities, Nominal IDs, and External-Crate Shadowing
// ============================================================================

/// Whether the crate-local callable `def` is captured as its own definition,
/// without instantiation, as `body_inner` does for a body with no instance:
/// every generic parameter of `def` and its parents is a lifetime, and their
/// predicates are closed facts
/// ([`crate::mono::check_closed_definition_bounds`]). Lifetimes select no
/// runtime value or layout, so every instantiation of such a definition
/// captures to the same body, and a call to it is a local call keyed by the
/// definition rather than an instance with its own (equal) identity.
pub(crate) fn is_uninstantiated_callable(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let mut cur = Some(def);
    while let Some(did) = cur {
        let gens = tcx.generics_of(did);
        if gens
            .own_params
            .iter()
            .any(|param| !matches!(param.kind, ty::GenericParamDefKind::Lifetime))
        {
            return false;
        }
        cur = gens.parent;
    }
    crate::mono::check_closed_definition_bounds(tcx, def).is_ok()
}

/// Print `def`'s semantic path with path trimming and visible-reexport
/// shortcuts disabled, shared across selection, stubs, census, monomorphization
/// lookup, family lowering, and [`item_identity`].
// FIXME: Interim band-aid guarding against `def_path_str` path-printing
// truncation and visible-reexport aliasing until capture migrates to
// crate-qualified structural `DefId` identities.
pub(crate) fn canonical_def_path(tcx: TyCtxt<'_>, def: impl Into<DefId>) -> String {
    let def = def.into();
    rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(tcx.def_path_str(def))
    )
}

/// Replace every `ty::Closure` inside generic arguments with a synthetic type
/// parameter printed as `{closure@<canonical_def_path>}` so
/// [`canonical_def_path_with_args`] never embeds local filesystem paths or
/// source line/column spans into monomorphized instance identities.
///
/// Upstream `PrettyPrinter::pretty_print_type` formats local closures via
/// `span_to_diagnostic_string(def_span)` unless `-Zspan-free-formats` is set,
/// while printing external or span-free closures via `print_def_path`
/// (`default_print_def_path` ignores the closure's own three synthetic capture
/// parameters and forwards only its `parent_count` parent arguments):
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L954-L988
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/mod.rs#L170-L194
struct SpanFreeClosureFolder<'tcx> {
    tcx: TyCtxt<'tcx>,
}

impl<'tcx> ty::TypeFolder<TyCtxt<'tcx>> for SpanFreeClosureFolder<'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn fold_ty(&mut self, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
        if let ty::Closure(did, closure_args) = *t.kind() {
            let generics = self.tcx.generics_of(did);
            let parent_args = &closure_args[..generics.parent_count.min(closure_args.len())];
            let path = if parent_args.is_empty() {
                canonical_def_path(self.tcx, did)
            } else {
                let folded_parent =
                    self.tcx.mk_args_from_iter(parent_args.iter().map(|a| a.fold_with(self)));
                canonical_def_path_with_args(self.tcx, did, folded_parent)
            };
            let sym = rustc_span::Symbol::intern(&format!("{{closure@{path}}}"));
            return ty::Ty::new_param(self.tcx, u32::MAX, sym);
        }
        t.super_fold_with(self)
    }
}

/// Print `def` applied to `args` with path trimming and visible-reexport
/// shortcuts disabled, shared across monomorphized instance identities and
/// instantiation diagnostics.
// FIXME: Interim band-aid guarding against `def_path_str_with_args`
// path-printing truncation and visible-reexport aliasing until capture
// migrates to crate-qualified structural `DefId` identities.
pub(crate) fn canonical_def_path_with_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: impl Into<DefId>,
    args: ty::GenericArgsRef<'tcx>,
) -> String {
    let def = def.into();
    let has_closure = args.iter().any(|arg| {
        arg.walk().any(|sub| sub.as_type().is_some_and(|t| matches!(t.kind(), ty::Closure(..))))
    });
    let printed_args =
        if has_closure { args.fold_with(&mut SpanFreeClosureFolder { tcx }) } else { args };
    rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(
            tcx.def_path_str_with_args(def, printed_args)
        )
    )
}

/// Print `instance`'s canonical semantic path with generic arguments applied.
pub(crate) fn instance_path<'tcx>(tcx: TyCtxt<'tcx>, instance: ty::Instance<'tcx>) -> String {
    canonical_def_path_with_args(tcx, instance.def_id(), instance.args)
}

/// Bind an item to an owned, versioned source identity for this compiler.
///
/// The pinned compiler calls `def_path_str` a string "suitable for user
/// output"; it is not a stable identifier contract. Anneal's v1 scheme fixes
/// that pinned semantic path printer with trimming and visible reexports
/// disabled. Thus a public alias cannot replace the defining path. In this
/// phase impl paths use their self/trait types rather than file positions.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L115-L124
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2191-L2210
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2266-L2306
///
/// Raw compiler indices cannot identify a contract across source edits. Even a
/// raw DefPath disambiguator has "some artificial ordering dependency", notably
/// for impl blocks, so v1 uses the pinned semantic owner/type path instead.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/definitions.rs#L103-L109
///
/// Identities are crate-relative and tied to this scheme and compiler pin.
/// Item renames and owner changes change the key. Toolchain changes require
/// reviewing the scheme and its specifications; this is an Anneal format, not
/// an assumption that Rust's diagnostic formatter remains stable forever.
///
/// Anonymous-owner components can still depend on source order. Such functions
/// are admitted only through selected scope today, whose reviewed roots already
/// expose selectors such as `outer::{closure#0}::inner`. This v1 key exposes
/// the same selector; persistent identity across anonymous-owner edits needs a
/// reviewed stable anchor or a separate binding protocol. It is not established
/// by prefixing a diagnostic path with a version number.
///
/// `ir::Program::try_new` separately refuses duplicate function identities
/// before publishing a subject, so a printer collision cannot share one
/// contract between distinct functions. `capture.rs` performs the
/// corresponding check for the enum keys that [`enum_id`] derives from
/// this identity.
pub(crate) fn item_identity(tcx: TyCtxt<'_>, def: DefId) -> String {
    format!("rust-path-v1::{}", canonical_def_path(tcx, def))
}

/// Key a crate-local enum for `Trusted.MirAst.EnumTy.id`.
///
/// Lean compares this key when deciding enum type equality, and a reviewed
/// specification may name it as a literal. A `DefIndex` would silently select
/// another type once unrelated items are inserted before the enum. The key is
/// instead the first four bytes, read big-endian, of the SHA-256 digest of
/// `anneal:enum:v1:` followed by the enum's `item_identity`. The key thus
/// follows that identity, including its anonymous-owner caveat: renaming or
/// moving the enum changes the key, while inserting or reordering unrelated
/// items does not.
///
/// Truncation to the `u32` width of `ir::EnumTy`'s key can collide, and
/// distinct definitions can print the same path (for example, same-named enums
/// in sibling blocks of one function or repeated anonymous `const _` blocks).
/// `capture.rs` therefore refuses any admitted or captured enum key that two
/// local enum definitions in the crate share, while ignoring collisions among
/// unreferenced enums outside the captured scope.
pub fn enum_id(tcx: TyCtxt<'_>, def: DefId) -> u32 {
    let digest = Sha256::digest(format!("anneal:enum:v1:{}", item_identity(tcx, def)));
    u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]])
}

/// Key a crate-local struct for `Trusted.MirAst.StructLayout.id`, exactly as
/// [`enum_id`] keys enums but with the `anneal:struct:v1:` prefix. The same
/// caveats apply, and `capture.rs` likewise refuses any admitted or captured
/// struct key that two local struct definitions share.
pub fn struct_id(tcx: TyCtxt<'_>, def: DefId) -> u32 {
    let digest = Sha256::digest(format!("anneal:struct:v1:{}", item_identity(tcx, def)));
    u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]])
}

/// Canonical pre-hash instantiation key for a crate-local generic struct or
/// enum (`kind` is `"struct"` or `"enum"`): `anneal:{kind}-inst:v1:` followed
/// by `rust-path-v1::` and the definition's path applied to the region-erased
/// `args` ([`canonical_def_path_with_args`]). Shared between concrete
/// extraction and generic family lowering so both derive identical
/// `StructLayout.id` and enum instantiation digests.
pub(crate) fn local_adt_instance_key<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
    kind: &str,
) -> String {
    let args = tcx.erase_and_anonymize_regions(args);
    format!("anneal:{kind}-inst:v1:rust-path-v1::{}", canonical_def_path_with_args(tcx, def, args))
}

/// Return the shadowed external crate name if `local_def` resides under a
/// top-level crate-local module or item whose name equals any loaded external
/// crate in `tcx.crates(())` (including transitive sysroot/dependency crates),
/// skipping namespace-transparent `DefKind::ForeignMod` parents so crate-root
/// `extern` items (`unsafe extern "C" { pub type/fn core; }`) are checked by
/// their own name just as `pretty.rs` prints them:
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2418-L2421
// FIXME: Interim band-aid guarding against crate-local items/modules shadowing
// external crate paths (including inside `<Self as Trait>` impl headers) until
// capture migrates to crate-qualified structural `DefId` identities.
pub(crate) fn local_def_shadowed_external_crate(
    tcx: TyCtxt<'_>,
    local_def: LocalDefId,
) -> Option<String> {
    if local_def == rustc_span::def_id::CRATE_DEF_ID {
        return None;
    }
    let mut cur = local_def;
    let mut top_named = None;
    loop {
        if cur == rustc_span::def_id::CRATE_DEF_ID {
            break;
        }
        if tcx.def_kind(cur) != DefKind::ForeignMod {
            top_named = Some(cur);
        }
        let Some(parent) = tcx.opt_local_parent(cur) else {
            break;
        };
        cur = parent;
    }
    let top = top_named?;
    let name = tcx.opt_item_name(top.to_def_id())?;
    tcx.crates(())
        .iter()
        .any(|&cnum| tcx.crate_name(cnum) == name)
        .then(|| name.as_str().to_owned())
}

pub(crate) fn check_shadowed_def_id<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    let local_did = did.as_local()?;
    if !visited.insert(local_did) {
        return None;
    }
    if let Some(ext) = local_def_shadowed_external_crate(tcx, local_did) {
        return Some((ext, canonical_def_path(tcx, local_did)));
    }
    find_shadowed_impl_header_component_visited(tcx, local_did, visited)
}

struct ShadowedConstHirVisitor<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: Option<&'tcx ty::TypeckResults<'tcx>>,
    visited: &'a mut HashSet<LocalDefId>,
    visited_bodies: HashSet<rustc_hir::BodyId>,
}

impl<'tcx> intravisit::Visitor<'tcx> for ShadowedConstHirVisitor<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    type Result = ControlFlow<(String, String)>;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_nested_item(&mut self, id: rustc_hir::ItemId) -> Self::Result {
        let prev_typeck = self.typeck;
        self.typeck = None;
        let item = self.tcx.hir_item(id);
        let res = self.visit_item(item);
        self.typeck = prev_typeck;
        res
    }

    fn visit_nested_trait_item(&mut self, id: rustc_hir::TraitItemId) -> Self::Result {
        let prev_typeck = self.typeck;
        self.typeck = None;
        let item = self.tcx.hir_trait_item(id);
        let res = self.visit_trait_item(item);
        self.typeck = prev_typeck;
        res
    }

    fn visit_nested_impl_item(&mut self, id: rustc_hir::ImplItemId) -> Self::Result {
        let prev_typeck = self.typeck;
        self.typeck = None;
        let item = self.tcx.hir_impl_item(id);
        let res = self.visit_impl_item(item);
        self.typeck = prev_typeck;
        res
    }

    fn visit_nested_foreign_item(&mut self, id: rustc_hir::ForeignItemId) -> Self::Result {
        let prev_typeck = self.typeck;
        self.typeck = None;
        let item = self.tcx.hir_foreign_item(id);
        let res = self.visit_foreign_item(item);
        self.typeck = prev_typeck;
        res
    }

    fn visit_nested_body(&mut self, id: rustc_hir::BodyId) -> Self::Result {
        if !self.visited_bodies.insert(id) {
            return ControlFlow::Continue(());
        }
        let owner = self.tcx.hir_body_owner_def_id(id);
        let typeck_root = self.tcx.typeck_root_def_id_local(owner);
        let prev_typeck = self.typeck;
        self.typeck =
            self.tcx.has_typeck_results(typeck_root).then(|| self.tcx.typeck(typeck_root));
        let body = self.tcx.hir_body(id);
        let res = self.visit_body(body);
        self.typeck = prev_typeck;
        res
    }

    fn visit_path(&mut self, path: &rustc_hir::Path<'tcx>, _id: rustc_hir::HirId) -> Self::Result {
        if let Some(did) = path.res.opt_def_id()
            && let Some(hit) = check_shadowed_def_id(self.tcx, did, self.visited)
        {
            return ControlFlow::Break(hit);
        }
        intravisit::walk_path(self, path)
    }

    fn visit_expr(&mut self, ex: &'tcx rustc_hir::Expr<'tcx>) -> Self::Result {
        if let Some(typeck) = self.typeck
            && typeck.hir_owner == ex.hir_id.owner
        {
            if let Some(ty) = typeck.expr_ty_opt(ex)
                && let Some(hit) =
                    find_shadowed_local_def_in_arg_visited(self.tcx, ty.into(), self.visited)
            {
                return ControlFlow::Break(hit);
            }
            if let Some(args) = typeck.node_args_opt(ex.hir_id)
                && let Some(hit) =
                    find_shadowed_local_def_in_args_visited(self.tcx, args, self.visited)
            {
                return ControlFlow::Break(hit);
            }
            if let Some(did) = typeck.type_dependent_def_id(ex.hir_id)
                && let Some(hit) = check_shadowed_def_id(self.tcx, did, self.visited)
            {
                return ControlFlow::Break(hit);
            }
        }
        intravisit::walk_expr(self, ex)
    }
}

fn find_shadowed_local_def_in_local_const_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_const: LocalDefId,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    if let Some(hit) = find_shadowed_local_def_in_arg_visited(
        tcx,
        tcx.type_of(local_const).instantiate_identity().skip_norm_wip().into(),
        visited,
    ) {
        return Some(hit);
    }
    let has_body = matches!(
        tcx.def_kind(local_const),
        DefKind::AnonConst
            | DefKind::InlineConst
            | DefKind::Const { .. }
            | DefKind::AssocConst { .. }
    ) && tcx.hir_node_by_def_id(local_const).body_id().is_some();
    if !has_body {
        return None;
    }
    let typeck_root = tcx.typeck_root_def_id_local(local_const);
    let typeck = tcx.has_typeck_results(typeck_root).then(|| tcx.typeck(typeck_root));
    let body = tcx.hir_body_owned_by(local_const);
    let mut visited_bodies = HashSet::new();
    visited_bodies.insert(body.id());
    let mut visitor = ShadowedConstHirVisitor { tcx, typeck, visited, visited_bodies };
    if let ControlFlow::Break(hit) = intravisit::Visitor::visit_body(&mut visitor, body) {
        return Some(hit);
    }
    None
}

fn find_shadowed_local_def_in_arg_visited<'tcx>(
    tcx: TyCtxt<'tcx>,
    root_arg: ty::GenericArg<'tcx>,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    // `GenericArg::walk` traverses `ty::ConstKind::Unevaluated` generic args
    // and `ty::ConstKind::Expr` sub-arguments alongside nested types.
    for arg in root_arg.walk() {
        match arg.kind() {
            ty::GenericArgKind::Type(inner) => match *inner.kind() {
                ty::Adt(adt, _) => {
                    if let Some(hit) = check_shadowed_def_id(tcx, adt.did(), visited) {
                        return Some(hit);
                    }
                }
                ty::Foreign(did)
                | ty::FnDef(did, _)
                | ty::Closure(did, _)
                | ty::CoroutineClosure(did, _)
                | ty::Coroutine(did, _)
                | ty::CoroutineWitness(did, _) => {
                    if let Some(hit) = check_shadowed_def_id(tcx, did, visited) {
                        return Some(hit);
                    }
                }
                ty::Alias(alias) => {
                    if let Some(hit) = check_shadowed_def_id(tcx, alias.kind.def_id(), visited) {
                        return Some(hit);
                    }
                }
                ty::Dynamic(preds, _) => {
                    if let Some(principal) = preds.principal_def_id()
                        && let Some(hit) = check_shadowed_def_id(tcx, principal, visited)
                    {
                        return Some(hit);
                    }
                    for auto_did in preds.auto_traits() {
                        if let Some(hit) = check_shadowed_def_id(tcx, auto_did, visited) {
                            return Some(hit);
                        }
                    }
                    for pred in preds.iter() {
                        if let ty::ExistentialPredicate::Projection(proj) = pred.skip_binder()
                            && let Some(hit) = check_shadowed_def_id(tcx, proj.def_id, visited)
                        {
                            return Some(hit);
                        }
                    }
                }
                _ => {}
            },
            ty::GenericArgKind::Const(ct) => match ct.kind() {
                ty::ConstKind::Unevaluated(uv) => {
                    if let Some(hit) = check_shadowed_def_id(tcx, uv.def, visited) {
                        return Some(hit);
                    }
                    if let Some(local_const) = uv.def.as_local()
                        && let Some(hit) =
                            find_shadowed_local_def_in_local_const_body(tcx, local_const, visited)
                    {
                        return Some(hit);
                    }
                }
                ty::ConstKind::Value(val) => {
                    if let Some(hit) =
                        find_shadowed_local_def_in_arg_visited(tcx, val.ty.into(), visited)
                    {
                        return Some(hit);
                    }
                }
                _ => {}
            },
            ty::GenericArgKind::Lifetime(_) => {}
        }
    }
    None
}

pub(crate) fn find_shadowed_local_def_in_args_visited<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    for arg in args.iter() {
        if let Some(hit) = find_shadowed_local_def_in_arg_visited(tcx, arg, visited) {
            return Some(hit);
        }
    }
    None
}

/// Walk `args` (such as a monomorphized `ty::Instance`'s generic arguments) and
/// return `(external_crate, local_def_path)` if any type or const argument
/// references a crate-local definition under a top-level module shadowing an
/// external crate (including nested items inside shadowed impls and anonymous
/// const expressions).
// FIXME: Interim band-aid guarding instantiated generic/trait arguments against
// emitting spoofed external-crate `Body.identity` paths until capture migrates
// to crate-qualified structural `DefId` identities.
pub(crate) fn find_shadowed_local_def_in_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<(String, String)> {
    let mut visited = HashSet::new();
    find_shadowed_local_def_in_args_visited(tcx, args, &mut visited)
}

fn find_shadowed_impl_header_component_visited<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    let mut cur = Some(def);
    while let Some(anc) = cur {
        if let DefKind::Impl { of_trait } = tcx.def_kind(anc)
            && visited.insert(anc)
        {
            if let Some(hit) = find_shadowed_local_def_in_arg_visited(
                tcx,
                tcx.type_of(anc).instantiate_identity().skip_norm_wip().into(),
                visited,
            ) {
                return Some(hit);
            }
            if of_trait {
                let trait_ref =
                    tcx.impl_trait_header(anc).trait_ref.instantiate_identity().skip_norm_wip();
                if let Some(hit) = check_shadowed_def_id(tcx, trait_ref.def_id, visited) {
                    return Some(hit);
                }
                if let Some(hit) =
                    find_shadowed_local_def_in_args_visited(tcx, trait_ref.args, visited)
                {
                    return Some(hit);
                }
            }
        }
        cur = tcx.opt_local_parent(anc);
    }
    None
}

/// If `def` is a local `impl` block—or any item nested inside one at any
/// depth—whose `Self` type, implemented trait, or trait generic/const arguments
/// reference a local definition inside a top-level module shadowing an external
/// crate (for example local `mod core` or `mod std`), return
/// `(external_crate, local_def_path)`.
// FIXME: Interim band-aid catching `<Self as Trait>` impl-header shadowing of
// external crates (even when no real local impl counterpart exists or when
// items are nested inside impl methods) until capture migrates to
// crate-qualified structural `DefId` identities.
pub(crate) fn find_shadowed_impl_header_component(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
) -> Option<(String, String)> {
    let mut visited = HashSet::new();
    find_shadowed_impl_header_component_visited(tcx, def, &mut visited)
}

// ============================================================================
// Authenticated Sysroot `core`/`alloc` Path & Type Classifiers
// ============================================================================

/// The crate that defines the `Sized` lang item, when that crate is the
/// sysroot `core`.
///
/// `Sized` is a `core` lang item (`LangItem::Sized`, `sym::sized`, a
/// `Target::Trait`) that every crate linking `core` resolves. The crate
/// defining it must be external (`!is_local()`) and named `core`:
/// `capture.rs` refuses crate-local lang items before extraction (`"Defined
/// lang items can come from the current crate or its dependencies"`), and
/// `verify_sysroot_only_crates` admits only external crates whose artifacts
/// match the authenticated target sysroot by `(st_dev, st_ino)`, with no
/// `--extern` flags or search paths. The returned crate is therefore the
/// authenticated sysroot `core`, and a `#![no_core]` crate (which must define
/// `Sized` itself) yields `None`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L155
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L20-L29
pub(crate) fn sysroot_core_crate(tcx: TyCtxt<'_>) -> Option<CrateNum> {
    let sized = tcx.lang_items().get(rustc_hir::LangItem::Sized)?;
    if sized.is_local() || tcx.crate_name(sized.krate) != rustc_span::sym::core {
        return None;
    }
    Some(sized.krate)
}

/// The semantic path of `def` if, and only if, `def` belongs to the
/// authenticated sysroot `core` crate.
///
/// Capture identifies the closed [`ir::CoreCallOp`] table by printed path,
/// so the path is trusted only after `def` is pinned to sysroot `core`.
/// Matching on `tcx.crate_name(def.krate) == "core"` alone is unsound: a
/// target crate compiled with `--crate-name=core` is itself named `core`,
/// and `def_path_str` prints crate-local paths without a crate prefix (see
/// [`item_identity`]), so a local `mod core { mod ops { .. } }` would print
/// as `core::ops::..`. This function therefore requires:
///
/// - `!def.is_local()`: `is_local` "Returns whether the item is defined in
///   the crate currently being compiled", which is exactly the spoofing case;
/// - `def.krate == sysroot_core_crate(tcx)`: the crate defining the `Sized`
///   lang item, which [`sysroot_core_crate`] pins to an external,
///   sysroot-authenticated crate named `core`.
///
/// The printed path uses the same trimming- and reexport-free printer as
/// [`item_identity`], so a public reexport cannot stand in for the defining
/// path.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/def_id.rs#L291-L295
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2191-L2210
pub(crate) fn core_def_path(tcx: TyCtxt<'_>, def: DefId) -> Option<String> {
    if def.is_local() || Some(def.krate) != sysroot_core_crate(tcx) {
        return None;
    }
    Some(canonical_def_path(tcx, def))
}

/// The semantic path of `def` if, and only if, `def` belongs to the sysroot
/// `alloc` crate or, via [`core_def_path`], to the authenticated sysroot
/// `core` crate.
///
/// Modeled library items (`Vec`, `Box`, `Global`, and the `Vec`/`Box`
/// methods in `core_call_op`) are matched by these paths. A local item is
/// never accepted, even when the local crate is itself named `core` or
/// `alloc`, because `def_path_str` prints crate-local paths without a crate
/// prefix (see [`core_def_path`]). `verify_sysroot_only_crates` admits only
/// external crates whose artifacts match the authenticated target sysroot,
/// so the external crate named `alloc` is the sysroot `alloc`.
pub(crate) fn core_or_alloc_def_path(tcx: TyCtxt<'_>, def: DefId) -> Option<String> {
    if def.is_local() {
        return None;
    }
    if tcx.crate_name(def.krate).as_str() != "alloc" {
        return core_def_path(tcx, def);
    }
    Some(canonical_def_path(tcx, def))
}

/// Return `true` when `def` is one of the 3 pure, monomorphizable sysroot
/// `core` combinators whose `rustc` `instance_mir` capture directly
/// monomorphizes and extracts as a verified body:
/// - `core::result::Result::<T, E>::map`
/// - `core::result::Result::<T, E>::map_err`
/// - `core::option::Option::<T>::is_some_and`
///
/// Pinned to the authenticated sysroot `core` crate via [`core_def_path`], so
/// neither a local `mod core` nor `--stdlib-crate` (`--crate-name=core`) can
/// match.
/// Return `true` when `def` is an authenticated sysroot `core` function whose
/// `rustc` `instance_mir` can be directly monomorphized and extracted as a
/// Profile v2 verified body (`Program.bodies` / `TraitCalleeLinkedV2`).
///
/// Admits:
/// 1. The 5 core combinators (`Result::map`, `Result::map_err`, `Option::map`,
///    `Option::is_some_and`, `Result::from_residual`), and
/// 2. Any safe, non-intrinsic, non-variadic `extern "Rust"`, non-`#[track_caller]`
///    sysroot `core` function outside low-level/unsafe/panicking/formatting
///    modules whose MIR body contains zero `InlineAsm`, zero `RawPtr` locals/rvalues,
///    zero `Transmute`/pointer-provenance casts, and zero calls to `unsafe fn`,
///    intrinsics, or foreign items.
///
/// Every monomorphized body still passes full Profile v2 extraction and
/// verification (`extract_instantiated_body_with_aliasing`); this predicate
/// only gates whether capture attempts MIR extraction on a sysroot `core` item.
pub(crate) fn is_admitted_core_combinator(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let Some(path) = core_def_path(tcx, def) else {
        return false;
    };
    if matches!(
        path.as_str(),
        "core::result::Result::<T, E>::map"
            | "core::result::Result::<T, E>::map_err"
            | "core::option::Option::<T>::map"
            | "core::option::Option::<T>::is_some_and"
            | "<core::result::Result<T, F> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, E>>>::from_residual"
    ) {
        return true;
    }
    is_pure_safe_core_fn(tcx, def, &path)
}

fn is_pure_safe_core_fn(tcx: TyCtxt<'_>, def: DefId, path: &str) -> bool {
    if def.is_local()
        || !matches!(tcx.def_kind(def), DefKind::Fn | DefKind::AssocFn)
        || tcx.is_foreign_item(def)
        || tcx.intrinsic(def).is_some()
        || !tcx.is_mir_available(def)
        || tcx
            .codegen_fn_attrs(def)
            .flags
            .contains(rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags::TRACK_CALLER)
    {
        return false;
    }
    const EXCLUDED_PREFIXES: &[&str] = &[
        "core::ptr::",
        "core::mem::",
        "core::intrinsics::",
        "core::arch::",
        "core::ffi::",
        "core::panicking::",
        "core::panic::",
        "core::fmt::",
        "core::sync::",
        "core::cell::",
        "core::hint::",
        "core::alloc::",
        "core::task::",
        "core::future::",
        "core::pin::",
        "core::simd::",
        "core::any::",
        "core::marker::",
        "core::ub_checks::",
        "core::str::",
        "core::slice::",
        "core::num::",
        "core::ops::function::",
        "core::ops::deref::",
        "core::ops::index::",
        "core::ops::drop::",
    ];
    if EXCLUDED_PREFIXES.iter().any(|p| path.starts_with(p)) {
        return false;
    }
    // Never hijack trait methods (`Ord::clamp`, `PartialEq::ne`, etc.) — those
    // have dedicated `CoreCallOp` / `CallVia` / `TraitMethod` lowering paths.
    if tcx.trait_of_assoc(def).is_some() {
        return false;
    }
    let sig = tcx.fn_sig(def).skip_binder().skip_binder();
    if sig.abi() != rustc_abi::ExternAbi::Rust || sig.c_variadic() || sig.safety().is_unsafe() {
        return false;
    }
    let body = tcx.optimized_mir(def);
    if body.tainted_by_errors.is_some() || body.coroutine.is_some() || body.spread_arg.is_some() {
        return false;
    }
    for decl in body.local_decls.iter() {
        if decl.ty.walk().any(|arg| {
            arg.as_type().is_some_and(|t| matches!(t.kind(), ty::RawPtr(..)))
        }) {
            return false;
        }
    }
    for bb in body.basic_blocks.iter() {
        for stmt in &bb.statements {
            if let mir::StatementKind::Assign(assign) = &stmt.kind {
                match &assign.1 {
                    mir::Rvalue::RawPtr(..) => return false,
                    mir::Rvalue::Cast(
                        mir::CastKind::Transmute
                        | mir::CastKind::PointerExposeProvenance
                        | mir::CastKind::PointerWithExposedProvenance
                        | mir::CastKind::PtrToPtr
                        | mir::CastKind::FnPtrToPtr,
                        _,
                        _,
                    ) => return false,
                    _ => {}
                }
            }
        }
        if let Some(term) = &bb.terminator {
            match &term.kind {
                mir::TerminatorKind::InlineAsm { .. } => return false,
                mir::TerminatorKind::Call { func, .. } => {
                    let func_ty = func.ty(&body.local_decls, tcx);
                    if let ty::FnDef(callee_did, _) = *func_ty.kind() {
                        if tcx.is_foreign_item(callee_did) || tcx.intrinsic(callee_did).is_some() {
                            return false;
                        }
                        let callee_sig = tcx.fn_sig(callee_did).skip_binder().skip_binder();
                        if callee_sig.safety().is_unsafe() {
                            return false;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    true
}

/// Return `true` when `alloc_ty` is the sysroot `alloc::alloc::Global` ZST.
pub(crate) fn is_global_allocator(tcx: TyCtxt<'_>, alloc_ty: ty::Ty<'_>) -> bool {
    match *alloc_ty.kind() {
        ty::Adt(adt, args) if args.is_empty() => {
            core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::alloc::Global")
        }
        _ => false,
    }
}

/// Return `true` when `t` is the sysroot `core::ptr::NonNull<T>` ADT.
pub(crate) fn is_nonnull_ptr_ty(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Adt(adt, _) => matches!(
            core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("core::ptr::NonNull" | "core::ptr::non_null::NonNull")
        ),
        _ => false,
    }
}

/// The admitted `core::ops::range` structs.
#[derive(Clone, Copy)]
pub(crate) enum CoreRange {
    To,
    From,
    Range,
    Inclusive,
    ToInclusive,
    Full,
}

/// Classify `def` as sysroot `core::ops::range::{RangeTo, RangeFrom, Range,
/// RangeInclusive, RangeToInclusive, RangeFull}`, after pinning `def` to the
/// authenticated sysroot `core` as in [`core_def_path`]. The newer
/// `core::range::{RangeFrom, Range}` (`RangeFromCopy`, `RangeCopy`) are
/// distinct types under `core::range` and stay refused.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L406-L421
pub(crate) fn core_range(tcx: TyCtxt<'_>, def: DefId) -> Option<CoreRange> {
    if def.is_local() || Some(def.krate) != sysroot_core_crate(tcx) {
        return None;
    }
    if tcx.is_lang_item(def, rustc_hir::LangItem::RangeTo) {
        Some(CoreRange::To)
    } else if tcx.is_lang_item(def, rustc_hir::LangItem::RangeFrom) {
        Some(CoreRange::From)
    } else if tcx.is_lang_item(def, rustc_hir::LangItem::Range) {
        Some(CoreRange::Range)
    } else {
        match core_def_path(tcx, def).as_deref() {
            Some("core::ops::range::RangeInclusive") => Some(CoreRange::Inclusive),
            Some("core::ops::range::RangeToInclusive") => Some(CoreRange::ToInclusive),
            Some("core::ops::range::RangeFull") => Some(CoreRange::Full),
            _ => None,
        }
    }
}

/// Return `true` when `def` is one of the admitted sysroot `core::ops::range`
/// structs (`RangeTo`, `RangeFrom`, `Range`, `RangeInclusive`,
/// `RangeToInclusive`, `RangeFull`), pinned to the authenticated sysroot
/// `core` crate ([`core_range`]).
pub(crate) fn is_core_range(tcx: TyCtxt<'_>, def: DefId) -> bool {
    core_range(tcx, def).is_some()
}

/// Return `true` when `adt` is sysroot `core::mem::ManuallyDrop`
/// (`#[lang = "manually_drop"]`), pinned to the authenticated sysroot `core`
/// crate as in [`core_def_path`].
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/manually_drop.rs#L156-L163
pub(crate) fn is_core_manually_drop_adt(tcx: TyCtxt<'_>, adt: ty::AdtDef<'_>) -> bool {
    let def = adt.did();
    !def.is_local() && Some(def.krate) == sysroot_core_crate(tcx) && adt.is_manually_drop()
}

/// Return `true` when `adt` is sysroot `core::slice::iter::Iter`
/// (`#[rustc_diagnostic_item = "SliceIter"]`), pinned to the authenticated
/// sysroot `core` crate via [`core_def_path`].
pub(crate) fn is_core_slice_iter_adt(tcx: TyCtxt<'_>, adt: ty::AdtDef<'_>) -> bool {
    adt.is_struct()
        && matches!(
            core_def_path(tcx, adt.did()).as_deref(),
            Some("core::slice::iter::Iter" | "core::slice::Iter")
        )
}

/// Refuse a `Cast` whose target type is `NonNull`, which would build a
/// `NonNull` other than through the calls `non_null_core_call_op` admits:
/// a `transmute` (which [`cast_kind`] refuses anyway) or an unsizing
/// coercion such as `NonNull<[T; N]>` to `NonNull<[T]>`. Surface Rust cannot
/// build `NonNull` with an `Aggregate` outside `core` (the `pointer` field is
/// private), and rvalue lowering refuses every non-`core` ADT aggregate other
/// than the ranges and `Option` it lists.
pub(crate) fn check_non_null_rvalue<'tcx>(
    tcx: TyCtxt<'tcx>,
    value: &mir::Rvalue<'tcx>,
) -> Result<()> {
    match value {
        mir::Rvalue::Cast(kind, _, target) if is_nonnull_ptr_ty(tcx, *target) => Err(format!(
            "{kind:?} cast to {target:?} is unsupported: only `NonNull::new_unchecked` and \
             `NonNull::cast` may produce a NonNull"
        )),
        _ => Ok(()),
    }
}

// ============================================================================
// Function Codegen Attributes & MIR Body Safety Checks
// ============================================================================

/// The only codegen flags admitted: hints that change neither the captured
/// body nor its entry contract.
///
/// `#[cold]` "suggests that the attributed function is unlikely to be called
/// which may help the compiler produce better code."
/// https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/attributes/codegen.md?plain=1#L91-L92
///
/// `#[track_caller]` "allows code within `f` to get a hint of the `Location`
/// of the "topmost" tracked call", which `core` observes through "the
/// `core::intrinsics::caller_location` intrinsic". `rustc` passes the
/// location "by appending an implicit parameter to the function ABI", outside
/// the MIR locals. Reading it takes a returning call to `caller_location`
/// (returning `&'static Location<'_>`), which is outside the closed
/// [`ir::CoreCallOp`] table and the audited `core::num` sysroot table, so no
/// captured body can observe it. Passing it on to a crate-local
/// `#[track_caller]` callee is admitted for Rust-ABI intra-crate calls
/// (including generic instances and forwarded trait methods) because the
/// callee body is itself captured and therefore also cannot call
/// `caller_location` or construct a `Location`; `UbChecks == 0` sysroot paths
/// skip it. Otherwise the location only reaches panic payloads (of a failed
/// `Assert` or of the `#[track_caller]` `core` functions in the `CoreCallOp`
/// table), never a captured local. Diverging calls to non-exempt
/// `#[track_caller]` callees, foreign-ABI `#[track_caller]` exports, and
/// `#[track_caller]` closures stay refused.
/// The compiler also sets this flag when a trait method inherits the
/// attribute from its declaration.
/// https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/attributes/codegen.md?plain=1#L763-L779
/// https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/attributes/codegen.md?plain=1#L855-L856
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L355-L358
///
/// Every other flag at the pinned revision is refused; see
/// [`codegen_attrs_for_def`].
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L156-L214
const ADMITTED_CODEGEN_FLAGS: CodegenFnAttrFlags = CodegenFnAttrFlags::COLD;

/// Refuse code-generation attributes whose effect the model does not state.
///
/// `codegen_fn_attrs` combines an item's codegen attributes with the settings
/// that the compiler implies for it. Destructuring every field of
/// `CodegenFnAttrs` makes a compiler upgrade that adds a field fail to compile
/// here until the field is classified. Only settings that cannot change what
/// a call executes or what the body may assume are admitted: inlining hints,
/// `#[optimize]` goals, and [`ADMITTED_CODEGEN_FLAGS`] (plus `TRACK_CALLER`
/// when `allow_track_caller` holds). Everything else is a refusal, including
/// attributes that are rare or impossible on an admitted function, so an
/// unclassified case cannot pass silently.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L60-L112
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L551-L577
pub(crate) fn codegen_attrs(tcx: TyCtxt<'_>, def: LocalDefId) -> Result<()> {
    codegen_attrs_for_def(tcx, def.to_def_id(), true)
}

pub(crate) fn codegen_attrs_for_def(
    tcx: TyCtxt<'_>,
    def: DefId,
    allow_track_caller: bool,
) -> Result<()> {
    codegen_attrs_for_def_with_options(tcx, def, allow_track_caller, false, false)
}

pub(crate) fn codegen_attrs_for_def_with_options(
    tcx: TyCtxt<'_>,
    def: DefId,
    allow_track_caller: bool,
    is_stub: bool,
    allow_foreign_export_symbol: bool,
) -> Result<()> {
    let CodegenFnAttrs {
        flags,
        inline,
        optimize,
        symbol_name,
        foreign_item_symbol_aliases,
        link_ordinal,
        target_features,
        safe_target_features,
        linkage,
        import_linkage,
        link_section,
        sanitizers,
        instruction_set,
        alignment,
        patchable_function_entry,
        objc_class,
        objc_selector,
    } = tcx.codegen_fn_attrs(def);
    // Refuse `#[target_feature]` functions unless the caller is explicitly
    // extracting an external stub (`is_stub = true`).
    // `target_features` records "The `#[target_feature(enable = "...")]`
    // attribute and the enabled features", and `safe_target_features` records
    // "Whether the function was declared safe, but has target features". A safe
    // function with target features has `HeaderSafety::SafeTargetFeatures`; the
    // type system "treats this function as an unsafe function", and
    // `FnHeader::safety` maps it to `Safety::Unsafe`. The signature safety read
    // in `body` would therefore report `Unsafe`, capture would emit
    // `isUnsafe := true`, and verification would assume `specs.safety` without
    // modeling the hardware-feature entry obligation.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L82-L87
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L4668-L4673
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L4708-L4713
    if !is_stub && (!target_features.is_empty() || *safe_target_features) {
        return Err("target-feature entry obligations are unsupported".into());
    }
    // `linkage` holds "The `#[linkage = "..."]` attribute on Rust-defined
    // items", whose values are LLVM linkage types. The LLVM that the pinned
    // compiler builds against (its `src/llvm-project` submodule) never emits
    // an `available_externally` definition: "From the linker's perspective,
    // an `available_externally` global is equivalent to an external
    // declaration." `linkonce` globals "are merged with other globals of the
    // same name when linkage occurs", so "the body may be overridden with a
    // more definitive definition later", and `weak` "has the same merging
    // semantics". As with the intrinsics refused in `body`, calls need not
    // execute the captured body. `import_linkage` is the same attribute on a
    // foreign item, which has no body to capture; refuse it too.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L88-L91
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/attrs/data_structures.rs#L282-L298
    // https://github.com/rust-lang/llvm-project/blob/08c84e69a84d95936296dfcab0e38b34100725d5/llvm/docs/LangRef.rst?plain=1#L237-L264
    if let Some(linkage) = linkage.or(*import_linkage) {
        return Err(format!(
            "linkage attribute {linkage:?} is unsupported: calls need not execute the captured body"
        ));
    }
    // Symbol and section attributes impose link-time obligations that neither
    // the captured body nor `isUnsafe`, which `body` reads from the
    // signature alone, records. The Reference requires `unsafe` on each:
    // `export_name` because "a symbol with a custom name may collide with
    // another symbol with the same name (or with a well-known symbol),
    // leading to undefined behavior", `no_mangle` (the `NO_MANGLE` flag
    // below) for the same collision, and `link_section` because "it allows
    // users to place data and code into sections of memory not expecting
    // them". `symbol_name` is "The name this function will be
    // imported/exported under"; weak lang items also receive one.
    // `foreign_item_symbol_aliases` additionally exports this function under
    // the symbol of a foreign item that it should "satisfy", binding calls to
    // that item, whose contract the model does not state, to this body.
    // https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/abi.md?plain=1#L114-L115
    // https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/abi.md?plain=1#L145-L146
    // https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/abi.md?plain=1#L172-L173
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L67-L76
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L92-L94
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L518-L523
    if let Some(name) = symbol_name {
        if !(allow_foreign_export_symbol && !is_stub && !tcx.is_foreign_item(def)) {
            return Err(format!(
                "exported symbol name `{name}` is unsupported: symbol obligations are unmodeled"
            ));
        }
        crate::ffi_exports::check_foreign_export_symbol_name(name.as_str())?;
    }
    if let Some(section) = link_section {
        return Err(format!(
            "link section `{section}` is unsupported: section obligations are unmodeled"
        ));
    }
    if !foreign_item_symbol_aliases.is_empty() {
        return Err("foreign-item symbol aliases are unsupported".into());
    }
    // Refuse every flag outside [`ADMITTED_CODEGEN_FLAGS`]. The others carry
    // obligations or behavior the model lacks: `NO_MANGLE` (admitted only on
    // non-unwinding foreign-ABI export definitions, where the link symbol is
    // recorded in `ffi_exports.json` and `symbol_binding` stays an ambient
    // contract clause), `RUSTC_STD_INTERNAL_SYMBOL` (a "weird symbol" with
    // "slightly different linkage, visibility, and reachability rules"), and
    // `EXTERNALLY_IMPLEMENTABLE_ITEM` bind symbols; `NEVER_UNWIND` asserts
    // that the "function will never unwind"; the allocator flags make claims
    // such as "the pointer returned from this function is never null";
    // `NAKED` omits the prologue; `OFFLOAD_KERNEL` adds "an extra ptr arg";
    // and `NO_BUILTINS` (set for every function of a `#![no_builtins]` crate)
    // is unreviewed. The rest apply to statics or foreign items.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L156-L214
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L348-L353
    let mut allowed_flags = if allow_track_caller {
        ADMITTED_CODEGEN_FLAGS.union(CodegenFnAttrFlags::TRACK_CALLER)
    } else {
        ADMITTED_CODEGEN_FLAGS
    };
    // Foreign function declarations (`extern "C" { fn ...; }`) inherently carry
    // `FOREIGN_ITEM | NO_MANGLE` from rustc. Admit those two flags only for
    // explicitly stubbed foreign declarations; non-foreign `#[no_mangle]`
    // definitions are admitted only for foreign-ABI exports.
    if is_stub && tcx.is_foreign_item(def) {
        allowed_flags = allowed_flags
            .union(CodegenFnAttrFlags::FOREIGN_ITEM)
            .union(CodegenFnAttrFlags::NO_MANGLE);
    } else if allow_foreign_export_symbol && !is_stub && !tcx.is_foreign_item(def) {
        if flags.contains(CodegenFnAttrFlags::NO_MANGLE) {
            let name = tcx.item_name(def);
            crate::ffi_exports::check_foreign_export_symbol_name(name.as_str())?;
        }
        allowed_flags = allowed_flags.union(CodegenFnAttrFlags::NO_MANGLE);
    }
    let unmodeled = flags.difference(allowed_flags);
    if !unmodeled.is_empty() {
        return Err(format!("codegen attribute flags {unmodeled:?} are unsupported"));
    }
    // The Reference documents three inlining modes and says: "In every form
    // the attribute is a hint. The compiler may ignore it." Forced inlining
    // (`#[rustc_force_inline]`) is an internal attribute outside those modes,
    // so it stays refused until reviewed. An `#[optimize]` goal (`none`,
    // `speed` or `size`) selects optimization effort, which must preserve the
    // captured MIR's meaning just as the optimization level must. Matching
    // every variant makes a new mode fail to compile here.
    // https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/attributes/codegen.md?plain=1#L65-L73
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/attrs/data_structures.rs#L108-L150
    match inline {
        InlineAttr::None | InlineAttr::Hint | InlineAttr::Always | InlineAttr::Never => {}
        InlineAttr::Force { .. } => {
            return Err("forced inlining is unsupported".into());
        }
    }
    match optimize {
        OptimizeAttr::Default
        | OptimizeAttr::DoNotOptimize
        | OptimizeAttr::Speed
        | OptimizeAttr::Size => {}
    }
    // The remaining settings have no counterpart in the model: `#[sanitize]`
    // overrides, `#[instruction_set]`, function alignment (from
    // `#[rustc_align]` or `-Zmin-function-alignment`, which capture does not
    // pass), the "nops ... around the function entry" that
    // `#[patchable_function_entry]` reserves for patching, the foreign-only
    // `#[link_ordinal]`, and Objective-C class and selector names.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L77-L81
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L95-L111
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L305-L317
    if *sanitizers != SanitizerFnAttrs::default() {
        return Err(format!("sanitizer settings {sanitizers:?} are unsupported"));
    }
    if let Some(set) = instruction_set {
        return Err(format!("instruction set {set:?} is unsupported"));
    }
    if let Some(align) = alignment {
        return Err(format!("function alignment {align:?} is unsupported"));
    }
    if patchable_function_entry.is_some() {
        return Err("patchable function entries are unsupported".into());
    }
    if link_ordinal.is_some() || objc_class.is_some() || objc_selector.is_some() {
        return Err("link ordinals and Objective-C names are unsupported".into());
    }
    Ok(())
}

/// Refuse every use of a `&mut T` copied out from behind a shared reference
/// other than reading through it.
///
/// A match guard on `&mut self` sees a by-reference binding `b: &mut T`
/// through a shared reference `g = &b` (`& &mut T`). To read through it,
/// the `Derefer` pass copies the `&mut T` out into a temporary,
/// `_k = copy (*g)` ("`deref_copy`"), and the guard then reborrows that copy:
/// `&(*_k)`. `Trusted.MirSemantics.readPlaceV2` admits that copy, but the
/// model has no aliasing semantics, so two `&mut T` values to the same place
/// would be indistinguishable from unique ones. This check keeps the copy
/// read-only: besides its single definition and storage or debuginfo
/// markers, `_k` may appear only as `&(*_k)` or `&((*_k).f...)` (a shared
/// reborrow), as `copy ((*_k).f...)` (a field read), or, when `T` is a `bool`,
/// `char`, or integer, as `copy (*_k)` (a read of `T`). Every other use is
/// refused: a mutable or raw borrow, a write through `*_k`, a move or copy of
/// `_k` itself (into a call, an aggregate, the return place, or another
/// local), and a drop. `rustc`'s borrow checker already forbids writes through
/// `& &mut T` (E0594, E0596); this makes the model depend on that explicitly.
/// A copy of `*g` anywhere other than into a fresh non-argument local, and a
/// move of or write to `*g`, are refused too. Blocks in `erased_blocks` are
/// skipped because they lower to empty `Terminator::Unsupported` blocks and
/// never execute any deref copy in the lowered IR.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/deref_separator.rs#L1-L60
pub(crate) fn check_nested_mut_ref_copies(
    body: &mir::Body<'_>,
    erased_blocks: &[bool],
) -> Result<()> {
    use mir::visit::{
        MutatingUseContext, NonMutatingUseContext, NonUseContext, PlaceContext, Visitor,
    };
    let is_shared_ref_to_mut_ref = |local: mir::Local| {
        matches!(
            body.local_decls[local].ty.kind(),
            ty::Ref(_, inner, Mutability::Not)
                if matches!(inner.kind(), ty::Ref(_, _, Mutability::Mut))
        )
    };
    let mut copies: BTreeMap<mir::Local, mir::Location> = BTreeMap::new();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if erased_blocks[block.as_usize()] {
            continue;
        }
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            let mir::StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (dst, rv) = &**assign;
            let mir::Rvalue::Use(mir::Operand::Copy(src), _) = rv else {
                continue;
            };
            if src.projection.as_slice() != [mir::ProjectionElem::Deref]
                || !is_shared_ref_to_mut_ref(src.local)
            {
                continue;
            }
            let location = mir::Location { block, statement_index };
            if !dst.projection.is_empty()
                || dst.local.as_usize() <= body.arg_count
                || copies.insert(dst.local, location).is_some()
            {
                return Err(format!(
                    "{block:?} statement {statement_index}: a `&mut T` copied out of a \
                     `& &mut T` must be copied into a fresh local exactly once"
                ));
            }
        }
    }
    let nested: Vec<bool> = body.local_decls.indices().map(is_shared_ref_to_mut_ref).collect();
    if !nested.iter().any(|n| *n) {
        return Ok(());
    }
    let copy_sites: BTreeSet<mir::Location> = copies.values().copied().collect();
    // Reading slice length for a bounds check inside a match guard emits
    // `RawPtr(FakeForPtrMetadata, (*_k))`, whose destination is read
    // exclusively by `UnOp::PtrMetadata` (`isFakePtrMetadataLocalV2`). Allow
    // `NonMutatingUse(Inspect)` on `(*_k)` only at those exact statements,
    // leaving other `Inspect` reads (such as `Discriminant(*_k)`) refused.
    let mut fake_ptr_meta_sites: BTreeSet<(mir::Location, mir::Local)> = BTreeSet::new();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if erased_blocks[block.as_usize()] {
            continue;
        }
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            let mir::StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            if let mir::Rvalue::RawPtr(mir::RawPtrKind::FakeForPtrMetadata, src) = &assign.1
                && src.projection.as_slice() == [mir::ProjectionElem::Deref]
                && copies.contains_key(&src.local)
            {
                fake_ptr_meta_sites.insert((mir::Location { block, statement_index }, src.local));
            }
        }
    }
    // A copy `_k: &mut T` of a primitive `T` may also be read whole,
    // `copy (*_k)`, which yields a value that holds no reference.
    let scalar_copies: BTreeSet<mir::Local> = copies
        .keys()
        .copied()
        .filter(|k| {
            matches!(
                body.local_decls[*k].ty.kind(),
                ty::Ref(_, inner, Mutability::Mut)
                    if matches!(inner.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_))
            )
        })
        .collect();
    struct Fence<'a> {
        copies: &'a BTreeMap<mir::Local, mir::Location>,
        copy_sites: &'a BTreeSet<mir::Location>,
        fake_ptr_meta_sites: &'a BTreeSet<(mir::Location, mir::Local)>,
        scalar_copies: &'a BTreeSet<mir::Local>,
        nested: &'a [bool],
        error: Option<String>,
    }
    impl<'tcx> Visitor<'tcx> for Fence<'_> {
        fn visit_place(
            &mut self,
            place: &mir::Place<'tcx>,
            context: PlaceContext,
            location: mir::Location,
        ) {
            // The `&mut T` slot `*g` itself may be copied out only by one of
            // the `copy_sites` collected above, and never moved or written.
            if self.nested[place.local.as_usize()]
                && !place.projection.is_empty()
                && self.error.is_none()
            {
                let allowed = match context {
                    PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy) => {
                        self.copy_sites.contains(&location)
                    }
                    PlaceContext::NonMutatingUse(NonMutatingUseContext::Move)
                    | PlaceContext::MutatingUse(_) => false,
                    _ => true,
                };
                if !allowed {
                    self.error = Some(format!(
                        "{location:?}: the `&mut T` behind a `& &mut T` may only be copied \
                         into a fresh local, not used as {context:?} of `{place:?}`"
                    ));
                }
            }
            let Some(def) = self.copies.get(&place.local) else {
                self.super_place(place, context, location);
                return;
            };
            let read_through = matches!(place.projection.first(), Some(mir::ProjectionElem::Deref))
                && place.projection[1..].iter().all(|elem| {
                    matches!(
                        elem,
                        mir::ProjectionElem::Field(..)
                            | mir::ProjectionElem::Index(..)
                            | mir::ProjectionElem::ConstantIndex { .. }
                    )
                });
            let allowed = match context {
                PlaceContext::MutatingUse(MutatingUseContext::Store) => {
                    place.projection.is_empty() && location == *def
                }
                PlaceContext::NonUse(
                    NonUseContext::StorageLive
                    | NonUseContext::StorageDead
                    | NonUseContext::VarDebugInfo,
                ) => place.projection.is_empty(),
                PlaceContext::NonMutatingUse(NonMutatingUseContext::SharedBorrow) => read_through,
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Inspect)
                    if self.fake_ptr_meta_sites.contains(&(location, place.local)) =>
                {
                    read_through
                }
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy) => {
                    read_through
                        && (place.projection.len() >= 2
                            || self.scalar_copies.contains(&place.local))
                }
                _ => false,
            };
            if !allowed && self.error.is_none() {
                self.error = Some(format!(
                    "{:?}: a `&mut T` copied out of a `& &mut T` may only be reborrowed \
                     shared or read, not used as {context:?} of `{place:?}`",
                    location
                ));
            }
        }
    }
    let mut fence = Fence {
        copies: &copies,
        copy_sites: &copy_sites,
        fake_ptr_meta_sites: &fake_ptr_meta_sites,
        scalar_copies: &scalar_copies,
        nested: &nested,
        error: None,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if erased_blocks[block.as_usize()] {
            continue;
        }
        fence.visit_basic_block_data(block, data);
    }
    match fence.error {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

// ============================================================================
// Pure Rodata, Scalar Constant, and MIR Operator Decoders
// ============================================================================

/// Decode a concrete scalar `ConstValue` (`Scalar::Int` or `Indirect` static
/// constant allocation without pointer provenance) to raw bits.
///
/// Upstream `Scalar` is "Information about one scalar component of a Rust
/// type", and `Allocation::read_scalar` with `read_provenance = false` states
/// "If we can just ignore provenance or there is none, that's easy" (checking
/// `Prov::OFFSET_IS_ADDR || self.provenance.range_empty(range, cx)`), so we
/// independently assert `alloc.provenance().range_empty(range, &tcx)` before
/// reading raw bits.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1539-L1544
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/allocation.rs#L712-L737
pub(crate) fn decode_scalar_bits<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    value: mir::ConstValue,
    raw_ty: ty::Ty<'tcx>,
    width: u32,
) -> Result<u128> {
    if let Some(scalar) = value.try_to_scalar_int() {
        if scalar.size().bits() != u64::from(width) {
            return Err("scalar constant width disagrees with its type".into());
        }
        return Ok(scalar.to_bits_unchecked());
    }
    let mir::ConstValue::Indirect { alloc_id, offset } = value else {
        return Err("only integer and indirect scalar constants are modeled".into());
    };
    let layout = tcx.layout_of(typing_env.as_query_input(raw_ty)).map_err(|err| {
        format!("failed to compute layout for indirect constant {raw_ty:?}: {err}")
    })?;
    if layout.is_unsized() || layout.size.bits() != u64::from(width) {
        return Err("indirect scalar constant size disagrees with its type".into());
    }
    if !matches!(layout.backend_repr, BackendRepr::Scalar(Scalar::Initialized { .. })) {
        return Err(format!(
            "indirect constant lacks initialized scalar representation: {:?}",
            layout.backend_repr
        ));
    }
    match tcx.global_alloc(alloc_id) {
        GlobalAlloc::Memory(const_alloc) => {
            read_rodata_scalar_from_alloc(&tcx, const_alloc.inner(), offset, width)
        }
        GlobalAlloc::Static(_) => {
            Err("static global allocations are unsupported in constants".into())
        }
        GlobalAlloc::Function { .. } => {
            Err("function global allocations are unsupported in constants".into())
        }
        GlobalAlloc::VTable(..) => {
            Err("vtable global allocations are unsupported in constants".into())
        }
        GlobalAlloc::TypeId { .. } => {
            Err("type-id global allocations are unsupported in constants".into())
        }
    }
}

/// Extract a slice of [`ir::RodataByte`] out of an immutable, provenance-free
/// `GlobalAlloc::Memory` allocation (`Mutability::Not`), preserving initialized
/// vs. uninitialized bytes via `InitMask`.
pub(crate) fn read_rodata_bytes_from_alloc<Prov: Provenance>(
    cx: &impl HasDataLayout,
    alloc: &Allocation<Prov>,
    offset: Size,
    len: usize,
) -> Result<(Vec<ir::RodataByte>, u32)> {
    if cx.data_layout().endian != Endian::Little {
        return Err("non-little-endian global allocation constants are unsupported".into());
    }
    if alloc.mutability != Mutability::Not {
        return Err("mutable global allocations are unsupported in constants".into());
    }
    let start =
        usize::try_from(offset.bytes()).map_err(|_| "rodata constant offset overflows usize")?;
    let end = start.checked_add(len).ok_or("rodata constant range overflows usize")?;
    if end > alloc.len() {
        return Err(format!(
            "rodata constant range [{start}..{end}) exceeds allocation size {}",
            alloc.len()
        ));
    }
    let range = AllocRange { start: offset, size: Size::from_bytes(len) };
    if !alloc.provenance().range_empty(range, cx) {
        return Err("provenance-bearing global allocation constants are unsupported".into());
    }
    let raw = alloc.inspect_with_uninit_and_ptr_outside_interpreter(start..end);
    let init_mask = alloc.init_mask();
    let mut bytes = Vec::with_capacity(len);
    for (idx, &b) in raw.iter().enumerate() {
        let pos = Size::from_bytes(start + idx);
        if init_mask.get(pos) {
            bytes.push(ir::RodataByte::Init { byte: b });
        } else {
            bytes.push(ir::RodataByte::Uninit);
        }
    }
    let align_log2 = alloc.align.bytes().trailing_zeros();
    Ok((bytes, align_log2))
}

/// Read the byte image of an immutable `static` item whose references can
/// lower to [`ConstLit::RodataRef`], or say why the static stays refused.
///
/// The model evaluates a `RodataRef` constant by allocating fresh read-only
/// memory holding `bytes` on every use. For a static that is faithful only
/// while two things hold. First, the model must not observe address identity,
/// since every use of a static names one address: `ConstLit.rodataRef`
/// documents that Profile v2 has no pointer-to-integer observation, and the
/// model already gives repeated evaluations of one promoted
/// `GlobalAlloc::Memory` allocation distinct allocations. Second, the static's
/// memory must equal its initializer for the whole execution. This function
/// therefore admits only a static that:
///
/// - is an item of the captured crate with an initializer, not a foreign
///   item, an upstream crate's static, or a compiler-generated nested static;
/// - is not `static mut` and has a `Freeze` type, so no safe code can write
///   to it;
/// - has no codegen flag or symbol attribute (`#[thread_local]`,
///   `#[no_mangle]`, `#[export_name]`, `#[used]`, `#[linkage]`,
///   `#[link_section]`), any of which can give the symbol storage or a
///   definition that the initializer does not describe; and
/// - has a `Mutability::Not`, provenance-free initializer allocation, as
///   [`read_rodata_bytes_from_alloc`] checks, so it holds no pointer to
///   another static, a function, or a vtable.
///
/// The initializer is evaluated through the `eval_static_initializer` query,
/// so the CTFE audit in `ctfe.rs` records and checks its body.
pub(crate) fn read_rodata_static<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
) -> Result<(Vec<ir::RodataByte>, u32)> {
    let path = tcx.def_path_str(did);
    if !did.is_local() || !matches!(tcx.def_kind(did), DefKind::Static { nested: false, .. }) {
        return Err(format!("references to non-local or nested static `{path}` are unsupported"));
    }
    if tcx.is_foreign_item(did) || tcx.is_mutable_static(did) {
        return Err(format!("references to foreign or mutable static `{path}` are unsupported"));
    }
    let attrs = tcx.codegen_fn_attrs(did);
    if !attrs.flags.is_empty()
        || attrs.symbol_name.is_some()
        || attrs.linkage.is_some()
        || attrs.import_linkage.is_some()
        || attrs.link_section.is_some()
    {
        return Err(format!(
            "references to static `{path}` with codegen or symbol attributes are unsupported"
        ));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let static_ty = tcx.type_of(did).instantiate_identity().skip_norm_wip();
    if !static_ty.is_freeze(tcx, typing_env) {
        return Err(format!("references to interior-mutable static `{path}` are unsupported"));
    }
    let alloc = tcx
        .eval_static_initializer(did)
        .map_err(|err| format!("static `{path}` initializer failed CTFE: {err:?}"))?;
    let inner = alloc.inner();
    read_rodata_bytes_from_alloc(&tcx, inner, Size::ZERO, inner.len())
}

/// Decode a constant reference or slice (`ConstValue::Slice`, `Scalar::Ptr`
/// into a `GlobalAlloc::Memory` allocation or into an immutable `static` item
/// that [`read_rodata_static`] admits, or a non-null aligned dangling ZST
/// pointer `Scalar::Int`) into [`ConstLit::RodataRef`].
pub(crate) fn decode_rodata_ref_lit<'tcx>(
    tcx: TyCtxt<'tcx>,
    value: mir::ConstValue,
    ty_ir: &ir::Ty,
) -> Result<ConstLit> {
    match value {
        mir::ConstValue::Slice { alloc_id, meta } => {
            let slice_len = usize::try_from(meta)
                .map_err(|_| format!("rodata slice length {meta} overflows usize"))?;
            let GlobalAlloc::Memory(const_alloc) = tcx.global_alloc(alloc_id) else {
                return Err(
                    "non-memory global allocations are unsupported in slice constants".into()
                );
            };
            let inner = const_alloc.inner();
            let (bytes, align_log2) =
                read_rodata_bytes_from_alloc(&tcx, inner, Size::ZERO, inner.len())?;
            // `ConstValue::Slice::alloc_id` in
            // `compiler/rustc_middle/src/mir/consts.rs` (`rust-lang/rust`
            // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
            // > "The allocation storing the slice contents.
            // > This always points to the beginning of the allocation."
            Ok(ConstLit::RodataRef {
                bytes,
                align_log2,
                offset_bytes: 0,
                slice_len: Some(slice_len),
            })
        }
        mir::ConstValue::Scalar(mir::interpret::Scalar::Ptr(ptr, _)) => {
            let (prov, offset) = ptr.prov_and_relative_offset();
            let alloc_id = prov.alloc_id();
            let offset_bytes = usize::try_from(offset.bytes())
                .map_err(|_| "rodata pointer offset overflows usize")?;
            if let ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee,
            } = ty_ir
                && let ir::Ty::Array { elem, len } = &**pointee
                && matches!(
                    &**elem,
                    ir::Ty::Ref { mutability: ir::Mutability::Shared, pointee: p }
                        if **p == ir::Ty::Str
                )
                && let GlobalAlloc::Memory(const_alloc) = tcx.global_alloc(alloc_id)
            {
                let inner = const_alloc.inner();
                if inner.mutability == Mutability::Not
                    && tcx.data_layout().endian == Endian::Little
                {
                    let mut strings = Vec::with_capacity(*len);
                    for i in 0..*len {
                        let elem_off = offset_bytes
                            .checked_add(i.checked_mul(16).ok_or("str array offset overflow")?)
                            .ok_or("str array offset overflow")?;
                        let ptr_range = AllocRange {
                            start: Size::from_bytes(elem_off),
                            size: Size::from_bytes(8),
                        };
                        let len_range = AllocRange {
                            start: Size::from_bytes(elem_off + 8),
                            size: Size::from_bytes(8),
                        };
                        let str_ptr_scalar = inner
                            .read_scalar(&tcx, ptr_range, true)
                            .map_err(|e| format!("unreadable str array pointer: {e:?}"))?;
                        let str_len_scalar = inner
                            .read_scalar(&tcx, len_range, false)
                            .map_err(|e| format!("unreadable str array length: {e:?}"))?;
                        let mir::interpret::Scalar::Int(len_int) = str_len_scalar else {
                            return Err("str array element length has provenance".into());
                        };
                        let slen = usize::try_from(len_int.to_bits_unchecked())
                            .map_err(|_| "str array element length overflows usize")?;
                        let sbytes = if slen == 0 {
                            Vec::new()
                        } else {
                            let mir::interpret::Scalar::Ptr(sptr, _) = str_ptr_scalar else {
                                return Err("non-empty str array element lacks pointer provenance".into());
                            };
                            let (sprov, soff) = sptr.prov_and_relative_offset();
                            let GlobalAlloc::Memory(salloc) = tcx.global_alloc(sprov.alloc_id())
                            else {
                                return Err("non-memory allocation in str array element".into());
                            };
                            let (rbytes, _) =
                                read_rodata_bytes_from_alloc(&tcx, salloc.inner(), soff, slen)?;
                            let mut out = Vec::with_capacity(slen);
                            for rb in rbytes {
                                match rb {
                                    ir::RodataByte::Init { byte } => out.push(byte),
                                    ir::RodataByte::Uninit => {
                                        return Err("uninit byte in str array element".into());
                                    }
                                }
                            }
                            out
                        };
                        if std::str::from_utf8(&sbytes).is_err() {
                            return Err("str array element is not valid UTF-8".into());
                        }
                        strings.push(sbytes);
                    }
                    return Ok(ConstLit::StrArrayRef { strings });
                }
            }
            let (bytes, align_log2) = match tcx.global_alloc(alloc_id) {
                GlobalAlloc::Memory(const_alloc) => {
                    let inner = const_alloc.inner();
                    read_rodata_bytes_from_alloc(&tcx, inner, Size::ZERO, inner.len())?
                }
                // `&STATIC` reaches MIR as a pointer constant into the static's
                // own allocation. `read_rodata_static` admits it only when its
                // bytes can stand in for a `GlobalAlloc::Memory` allocation.
                GlobalAlloc::Static(did) => read_rodata_static(tcx, did)?,
                _ => {
                    return Err(
                        "non-memory global allocations are unsupported in ref constants".into()
                    );
                }
            };
            Ok(ConstLit::RodataRef { bytes, align_log2, offset_bytes, slice_len: None })
        }
        mir::ConstValue::Scalar(mir::interpret::Scalar::Int(si)) => {
            if si.size().bytes() != 8 {
                return Err(format!(
                    "unexpected scalar width {} for rodata ref constant {ty_ir:?}",
                    si.size().bytes()
                ));
            }
            let (pt_size, pt_align) = match ty_ir {
                ir::Ty::Ref { pointee, .. } | ir::Ty::RawPtr { pointee, .. } => match &**pointee {
                    ir::Ty::Slice { elem } => elem.v2_layout().map(|(_, a)| (0, a)),
                    ir::Ty::Str => Some((0, 0)),
                    pt => pt.v2_layout(),
                },
                _ => None,
            }
            .ok_or_else(|| format!("rodata ref type {ty_ir:?} lacks layout"))?;
            let addr = si.to_bits_unchecked();
            let align_bytes = 1u128.checked_shl(pt_align).unwrap_or(u128::MAX);
            if pt_size == 0 && addr != 0 && addr % align_bytes == 0 {
                let slice_len = match ty_ir {
                    ir::Ty::Ref { pointee, .. } | ir::Ty::RawPtr { pointee, .. }
                        if matches!(&**pointee, ir::Ty::Slice { .. } | ir::Ty::Str) =>
                    {
                        Some(0)
                    }
                    _ => None,
                };
                Ok(ConstLit::RodataRef {
                    bytes: Vec::new(),
                    align_log2: pt_align,
                    offset_bytes: 0,
                    slice_len,
                })
            } else {
                Err(format!("non-ZST or invalid dangling integer pointer in constant {ty_ir:?}"))
            }
        }
        other => Err(format!("unsupported constant reference representation: {other:?}")),
    }
}

/// Read an initialized, provenance-free little-endian scalar out of an
/// immutable (`.rodata`, `Mutability::Not`) `GlobalAlloc::Memory` allocation.
///
/// Fails closed on mutable allocations, non-little-endian targets,
/// out-of-bounds or overflowing ranges, uninitialized bytes (`InitMask`), and
/// overlapping pointer provenance (`ProvenanceMap`), matching
/// `Allocation::read_scalar` (`read_provenance = false`):
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/allocation.rs#L698-L737
pub(crate) fn read_rodata_scalar_from_alloc<Prov: Provenance>(
    cx: &impl HasDataLayout,
    alloc: &Allocation<Prov>,
    offset: Size,
    width: u32,
) -> Result<u128> {
    if cx.data_layout().endian != Endian::Little {
        return Err("non-little-endian global allocation constants are unsupported".into());
    }
    if width == 0 || !width.is_multiple_of(8) || width > 128 {
        return Err(format!("unsupported scalar width {width} for global allocation constant"));
    }
    if alloc.mutability != Mutability::Not {
        return Err("mutable global allocations are unsupported in constants".into());
    }
    let byte_len = u64::from(width / 8);
    let end = offset
        .bytes()
        .checked_add(byte_len)
        .ok_or("global allocation constant offset overflows")?;
    if end > alloc.size().bytes() {
        return Err(format!(
            "global allocation constant range [{}..{end}) exceeds allocation size {}",
            offset.bytes(),
            alloc.size().bytes()
        ));
    }
    let range = AllocRange { start: offset, size: Size::from_bytes(byte_len) };
    if !alloc.provenance().range_empty(range, cx) {
        return Err("provenance-bearing global allocation constants are unsupported".into());
    }
    let scalar = alloc
        .read_scalar(cx, range, false)
        .map_err(|err| format!("unreadable global allocation constant: {err:?}"))?;
    let mir::interpret::Scalar::Int(scalar_int) = scalar else {
        return Err("provenance-bearing global allocation constants are unsupported".into());
    };
    if scalar_int.size().bits() != u64::from(width) {
        return Err("global allocation constant width disagrees with its type".into());
    }
    Ok(scalar_int.to_bits_unchecked())
}

/// Extract MIR unary operators (`Not`, `Neg`, and `PtrMetadata`, which "Gets
/// the metadata `M` from a `*const`/`*mut`/`&`/`&mut`"; Profile v2 executes it
/// on single-level references and raw pointers).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1603-L1617
pub(crate) fn un_op(op: mir::UnOp) -> Result<ir::UnOp> {
    Ok(match op {
        mir::UnOp::Not => ir::UnOp::Not,
        mir::UnOp::Neg => ir::UnOp::Neg,
        mir::UnOp::PtrMetadata => ir::UnOp::PtrMetadata,
    })
}

/// Extract MIR cast kinds: `IntToInt`, `PtrToPtr` (raw-to-raw pointer casts;
/// `ir::Body::try_new` refuses reference sources),
/// `PointerWithExposedProvenance` ("An address-to-pointer cast that picks up
/// an exposed provenance", rendered as `ir::CastKind::IntToPtr`),
/// `PointerExposeProvenance` (thin raw pointer to integer exposing provenance,
/// rendered as `ir::CastKind::PtrToInt`), and
/// `PointerCoercion::Unsize` (rendered as `ir::CastKind::Unsize`;
/// `ir::Body::try_new` admits only array-to-slice pointer/reference unsizing).
/// `Transmute` is rendered as `ir::CastKind::Transmute`, which
/// `ir::Body::try_new` admits across equal-size plain data types, same-width
/// raw pointers (excluding `*const` to `*mut`), same-extent shared references,
/// and matching-layout `CoerceShared` struct reference-downgrade pairs.
/// Numeric float, fn-ptr, and subtype casts stay refused exhaustively here
/// (`extract::rvalues::rvalue` handles same-lowered-type equal-layout
/// `CastKind::Subtype` directly before falling back to `cast_kind`).
///
/// Every other `PointerCoercion` is refused outright rather than normalized.
/// Upstream says `ArrayToPointer` and `MutToConstPointer` "are allowed in
/// [`AnalysisPhase::Initial`] as they're needed for borrowck, but after that
/// are forbidden (including in all phases of runtime MIR)", because
/// `CleanupPostBorrowck` rewrites both: "just make them ordinary pointer casts
/// instead" (`*cast_kind = CastKind::PtrToPtr;`). Neither can therefore reach
/// `Runtime(PostCleanup)`, and the remaining coercions (`ReifyFnPointer`,
/// `UnsafeFnPointer`, and `ClosureFnPointer`) are unmodeled. Upstream also
/// notes that "reference-to-raw-ptr casts are translated into
/// `&raw mut/const *r`, i.e., they are not actually casts."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1491-L1532
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs#L44-L60
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/adjustment.rs#L10-L40
pub(crate) fn cast_kind(kind: mir::CastKind) -> Result<ir::CastKind> {
    match kind {
        mir::CastKind::IntToInt => Ok(ir::CastKind::IntToInt),
        mir::CastKind::IntToFloat => Ok(ir::CastKind::IntToFloat),
        mir::CastKind::FloatToInt => Ok(ir::CastKind::FloatToInt),
        mir::CastKind::FloatToFloat => Ok(ir::CastKind::FloatToFloat),
        mir::CastKind::PtrToPtr => Ok(ir::CastKind::PtrToPtr),
        mir::CastKind::PointerWithExposedProvenance => Ok(ir::CastKind::IntToPtr),
        mir::CastKind::PointerExposeProvenance => Ok(ir::CastKind::PtrToInt),
        mir::CastKind::PointerCoercion(
            rustc_middle::ty::adjustment::PointerCoercion::Unsize,
            _,
        ) => Ok(ir::CastKind::Unsize),
        mir::CastKind::PointerCoercion(
            rustc_middle::ty::adjustment::PointerCoercion::UnsafeFnPointer,
            _,
        ) => Ok(ir::CastKind::UnsafeFnPointer),
        mir::CastKind::Transmute => Ok(ir::CastKind::Transmute),
        mir::CastKind::PointerCoercion(..)
        | mir::CastKind::FnPtrToPtr
        | mir::CastKind::Subtype => Err(format!("unsupported cast kind: {kind:?}")),
    }
}

/// Preserve the ordinary MIR operators. Ordinary shifts use
/// "RHS.rem_euclid(LHS::BITS)"; `ShlUnchecked`/`ShrUnchecked` ("Like `Shl`,
/// but is UB if the RHS >= LHS::BITS or RHS < 0") and
/// `AddUnchecked`/`SubUnchecked`/`MulUnchecked` match Lean's `BinOp` UB guards
/// directly. The model interprets these operators, including signed
/// comparisons, division/remainder UB, three-way comparison (`Cmp`), unchecked
/// arithmetic and shifts, and wrapping or `(T, bool)` overflowing arithmetic,
/// rather than the adapter. `Offset` ("The `ptr.offset` operator") "has the
/// same semantics as [`offset`](pointer::offset), except that the second
/// parameter may be a `usize` as well"; `ir::Body::try_new` admits a sized
/// raw-pointer left operand with an `isize` or `usize` right operand and
/// matching destination.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1621-L1708
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1410-L1411
pub(crate) fn bin_op(op: mir::BinOp) -> Result<ir::BinOp> {
    Ok(match op {
        mir::BinOp::BitAnd => ir::BinOp::BitAnd,
        mir::BinOp::BitOr => ir::BinOp::BitOr,
        mir::BinOp::BitXor => ir::BinOp::BitXor,
        mir::BinOp::Shl => ir::BinOp::Shl,
        mir::BinOp::ShlUnchecked => ir::BinOp::ShlUnchecked,
        mir::BinOp::Shr => ir::BinOp::Shr,
        mir::BinOp::ShrUnchecked => ir::BinOp::ShrUnchecked,
        mir::BinOp::Add => ir::BinOp::Add,
        mir::BinOp::Sub => ir::BinOp::Sub,
        mir::BinOp::Mul => ir::BinOp::Mul,
        mir::BinOp::AddUnchecked => ir::BinOp::AddUnchecked,
        mir::BinOp::SubUnchecked => ir::BinOp::SubUnchecked,
        mir::BinOp::MulUnchecked => ir::BinOp::MulUnchecked,
        mir::BinOp::Div => ir::BinOp::Div,
        mir::BinOp::Rem => ir::BinOp::Rem,
        mir::BinOp::AddWithOverflow => ir::BinOp::AddWithOverflow,
        mir::BinOp::SubWithOverflow => ir::BinOp::SubWithOverflow,
        mir::BinOp::MulWithOverflow => ir::BinOp::MulWithOverflow,
        mir::BinOp::Eq => ir::BinOp::Eq,
        mir::BinOp::Ne => ir::BinOp::Ne,
        mir::BinOp::Lt => ir::BinOp::Lt,
        mir::BinOp::Le => ir::BinOp::Le,
        mir::BinOp::Gt => ir::BinOp::Gt,
        mir::BinOp::Ge => ir::BinOp::Ge,
        mir::BinOp::Cmp => ir::BinOp::Cmp,
        mir::BinOp::Offset => ir::BinOp::Offset,
    })
}
