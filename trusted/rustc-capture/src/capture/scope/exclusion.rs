// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--exclude-trait` resolution: the [`ExclusionIndex`] of excluded traits
//! and the local definitions beneath their impls, plus its trait-, type-, and
//! predicate-level checks.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::ops::ControlFlow;

use rustc_abi::ExternAbi;
use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::intravisit;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::traits::ImplSource;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::{Symbol, sym};

use crate::{Failure, extract, ir};

use super::admit_safe_impl;

/// The most distinct instances of generic crate-local functions that capture
/// reaches through calls (transitive instantiation) before failing closed.
pub(in crate::capture) const MAX_CALLED_INSTANCES: usize = 512;

/// The deepest chain of calls of generic crate-local functions, each
/// instantiated by its caller, that capture follows before failing closed.
pub(in crate::capture) const MAX_INSTANTIATION_DEPTH: u32 = 32;

/// Resolved `--exclude-trait` state for `--scope crate` capture.
///
/// Holds both the resolved sysroot `core` trait `DefId`s and the full local
/// exclusion set (every admitted `Impl { of_trait: true }` for an excluded
/// trait plus every local definition nested beneath one via the parent chain).
#[derive(Default)]
pub(in crate::capture) struct ExclusionIndex {
    pub(in crate::capture) excluded_traits: HashMap<DefId, ir::ExcludedTrait>,
    pub(in crate::capture) excluded_defs: HashMap<LocalDefId, ir::ExcludedTrait>,
}

/// Resolve each allowlisted `--exclude-trait` entry to its `DefId` in the
/// authenticated sysroot `core` crate via `tcx.diagnostic_items(core_krate)`
/// ("Returns the diagnostic items defined in a crate.") rather than by string-
/// matching paths.
///
/// The three allowlisted traits carry pinned `#[rustc_diagnostic_item]`
/// attributes in sysroot `core` (intervening attributes elided):
/// - `#[rustc_diagnostic_item = "Debug"]` ... `pub trait Debug: PointeeSized`
/// - `#[rustc_diagnostic_item = "Display"]` ...
///   `pub trait Display: PointeeSized`
/// - `#[rustc_diagnostic_item = "Error"]` ...
///   `pub trait Error: Debug + Display`
///
/// Pinning the lookup to `extract::sysroot_core_crate(tcx)` (the external
/// sysroot `core` defining `LangItem::Sized`) ensures no local crate or
/// shadowed module can spoof a diagnostic item.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L1051-L1053
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L1185-L1187
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/error.rs#L56-L59
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L2222-L2227
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/diagnostic_items.rs#L8-L13
pub(in crate::capture) fn resolve_excluded_traits(
    tcx: TyCtxt<'_>,
    requested: &BTreeSet<ir::ExcludedTrait>,
) -> Result<HashMap<DefId, ir::ExcludedTrait>, Failure> {
    if requested.is_empty() {
        return Ok(HashMap::new());
    }
    let Some(core_krate) = extract::sysroot_core_crate(tcx) else {
        return Err(Failure::unsupported(
            "--exclude-trait requires the authenticated sysroot `core` crate",
        ));
    };
    let diag_items = tcx.diagnostic_items(core_krate);
    let mut resolved = HashMap::new();
    for &tr in requested {
        let diag_sym = match tr {
            ir::ExcludedTrait::Debug => sym::Debug,
            ir::ExcludedTrait::Display => sym::Display,
            ir::ExcludedTrait::Error => Symbol::intern("Error"),
        };
        let Some(&trait_did) = diag_items.name_to_id.get(&diag_sym) else {
            return Err(Failure::unsupported(format!(
                "excluded trait `{}` diagnostic item `{}` not found in sysroot core",
                tr.as_str(),
                diag_sym
            )));
        };
        if trait_did.is_local()
            || trait_did.krate != core_krate
            || tcx.def_kind(trait_did) != DefKind::Trait
        {
            return Err(Failure::unsupported(format!(
                "excluded trait `{}` resolved to unexpected definition `{}`",
                tr.as_str(),
                tcx.def_path_str(trait_did)
            )));
        }
        resolved.insert(trait_did, tr);
    }
    Ok(resolved)
}

/// Walk the local `DefId` parent chain via `tcx.opt_local_parent`
/// ("self.opt_parent(id.to_def_id()).map(DefId::expect_local)") to classify
/// every definition nested inside an excluded trait impl: assoc fns/consts/tys,
/// closures, and anon/inline consts in their bodies.
///
/// Short-circuits to `None` as soon as any ancestor on the path up to (but not
/// including) the excluded impl satisfies [`is_unexcludable_nested_def`], so
/// methods or items nested inside a coherence-global inner `impl` (or `static`,
/// `extern`, or exported macro) can never inherit exclusion from an enclosing
/// excluded trait impl.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L365-L367
pub(in crate::capture) fn find_excluded_ancestor(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    excluded_impls: &HashMap<LocalDefId, ir::ExcludedTrait>,
) -> Option<ir::ExcludedTrait> {
    let mut cur = Some(def);
    while let Some(id) = cur {
        if let Some(&tr) = excluded_impls.get(&id) {
            return Some(tr);
        }
        if is_unexcludable_nested_def(tcx, id, tcx.def_kind(id)) {
            return None;
        }
        cur = tcx.opt_local_parent(id);
    }
    None
}

/// Reject crate-wide or link-time escape hatches nested inside an excluded
/// trait impl (`global_asm!`, `extern` blocks, nested `impl` blocks, `static`
/// items, exported macros, or
/// `#[no_mangle]`/`#[export_name]`/`#[link_section]`/`#[linkage]`), keeping
/// them and all of their descendants in the required census instead of silently
/// excluding them.
///
/// Excluded code is never extracted, so it must also be unable to act without
/// a call edge from verified code. An `unsafe fn`, or a body containing a
/// user-written `unsafe` block or inline assembly (which can, for example,
/// register an `.init_array` constructor that runs before `main`), is
/// therefore unexcludable as well (see [`body_has_user_unsafe_or_asm`]).
pub(in crate::capture) fn is_unexcludable_nested_def(tcx: TyCtxt<'_>, def: LocalDefId, kind: DefKind) -> bool {
    match kind {
        DefKind::GlobalAsm
        | DefKind::ForeignMod
        | DefKind::ForeignTy
        | DefKind::Impl { .. }
        | DefKind::Static { .. } => true,
        DefKind::Macro(..) => {
            tcx.effective_visibilities(()).is_exported(def) || tcx.visibility(def).is_public()
        }
        DefKind::Fn | DefKind::AssocFn => {
            let attrs = tcx.codegen_fn_attrs(def);
            attrs.symbol_name.is_some()
                || attrs.link_section.is_some()
                || attrs.linkage.is_some()
                || attrs.import_linkage.is_some()
                || !attrs.foreign_item_symbol_aliases.is_empty()
                || attrs.flags.contains(CodegenFnAttrFlags::NO_MANGLE)
                || tcx.fn_sig(def).instantiate_identity().skip_binder().safety().is_unsafe()
                || body_has_user_unsafe_or_asm(tcx, def)
        }
        DefKind::Closure
        | DefKind::Const { .. }
        | DefKind::AssocConst { .. }
        | DefKind::AnonConst
        | DefKind::InlineConst => body_has_user_unsafe_or_asm(tcx, def),
        _ => false,
    }
}

/// Finds a user-written `unsafe` block or inline assembly (`asm!` or
/// `naked_asm!`) in one HIR body. Nested closures and inline or anonymous
/// constants own separate bodies and are checked as their own definitions.
///
/// Compiler-generated `unsafe` blocks are allowed: `format_args!` lowering and
/// derives emit them (`UnsafeSource::CompilerGenerated`), and source code
/// cannot produce that variant.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L2257-L2266
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ast_lowering/src/format.rs#L511-L516
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/deriving/mod.rs#L101-L114
pub(in crate::capture) struct UserUnsafeOrAsmVisitor;

impl<'v> intravisit::Visitor<'v> for UserUnsafeOrAsmVisitor {
    type Result = ControlFlow<()>;

    fn visit_block(&mut self, b: &'v hir::Block<'v>) -> Self::Result {
        if matches!(b.rules, hir::BlockCheckMode::UnsafeBlock(hir::UnsafeSource::UserProvided)) {
            return ControlFlow::Break(());
        }
        intravisit::walk_block(self, b)
    }

    fn visit_expr(&mut self, ex: &'v hir::Expr<'v>) -> Self::Result {
        if matches!(ex.kind, hir::ExprKind::InlineAsm(_)) {
            return ControlFlow::Break(());
        }
        intravisit::walk_expr(self, ex)
    }
}

/// Whether `def` owns a HIR body containing a user-written `unsafe` block or
/// inline assembly ([`UserUnsafeOrAsmVisitor`]).
pub(in crate::capture) fn body_has_user_unsafe_or_asm(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    tcx.hir_maybe_body_owned_by(def).is_some_and(|body| {
        intravisit::Visitor::visit_body(&mut UserUnsafeOrAsmVisitor, body).is_break()
    })
}

/// Build the full exclusion index for `--scope crate`.
///
/// Every candidate `Impl { of_trait: true }` whose trait matches an excluded
/// diagnostic item must still pass [`admit_safe_impl`]; unsafe, negative,
/// default, or const impls and impls with unmodeled attributes stay outside the
/// exclusion set so whole-crate admission refuses them.
/// Whether `def` is eligible for transitive exclusion as a crate-private
/// helper of excluded trait impls.
fn is_eligible_private_helper(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    has_unexcludable_descendant: &HashSet<LocalDefId>,
) -> bool {
    if has_unexcludable_descendant.contains(&def) {
        return false;
    }
    let kind = tcx.def_kind(def);
    let parent_ok = match kind {
        DefKind::Fn => {
            tcx.opt_local_parent(def).is_some_and(|p| tcx.def_kind(p) == DefKind::Mod)
        }
        DefKind::AssocFn => tcx.opt_local_parent(def).is_some_and(|p| {
            tcx.def_kind(p) == (DefKind::Impl { of_trait: false })
                && admit_safe_impl(tcx, p, false).is_ok()
        }),
        _ => false,
    };
    if !parent_ok || tcx.hir_maybe_body_owned_by(def).is_none() {
        return false;
    }
    if tcx.visibility(def).is_public() || tcx.effective_visibilities(()).is_exported(def) {
        return false;
    }
    if tcx.intrinsic(def).is_some()
        || tcx.lang_items().iter().any(|(_, did)| did == def.to_def_id())
        || tcx.entry_fn(()).is_some_and(|(entry_did, _)| entry_did == def.to_def_id())
    {
        return false;
    }
    if extract::codegen_attrs(tcx, def).is_err() {
        return false;
    }
    let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
    !sig.safety().is_unsafe() && sig.abi() == ExternAbi::Rust && !sig.c_variadic()
}

fn enclosing_candidate_helper(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    candidates: &HashSet<LocalDefId>,
) -> Option<LocalDefId> {
    let mut cur = Some(def);
    while let Some(id) = cur {
        if candidates.contains(&id) {
            return Some(id);
        }
        if is_unexcludable_nested_def(tcx, id, tcx.def_kind(id)) {
            return None;
        }
        cur = tcx.opt_local_parent(id);
    }
    None
}

struct HelperRefVisitor<'a, 'tcx> {
    typeck: &'tcx ty::TypeckResults<'tcx>,
    candidates: &'a HashSet<LocalDefId>,
    direct_call_callees: HashSet<hir::HirId>,
    referenced: HashSet<LocalDefId>,
    disqualified: HashSet<LocalDefId>,
}

impl<'tcx> HelperRefVisitor<'_, 'tcx> {
    fn record_ty_fndefs(&mut self, t: ty::Ty<'tcx>, skip_outer_fndef: bool) {
        if skip_outer_fndef && let ty::FnDef(_, args) = *t.kind() {
            for arg in args.iter() {
                if let Some(inner) = arg.as_type() {
                    self.record_ty_fndefs(inner, false);
                }
            }
            return;
        }
        for arg in t.walk() {
            if let Some(nested) = arg.as_type()
                && let ty::FnDef(did, _) = *nested.kind()
                && let Some(local) = did.as_local()
                && self.candidates.contains(&local)
            {
                self.referenced.insert(local);
                self.disqualified.insert(local);
            }
        }
    }
}

impl<'tcx> intravisit::Visitor<'tcx> for HelperRefVisitor<'_, 'tcx> {
    type Result = ();

    fn visit_path(&mut self, path: &hir::Path<'tcx>, id: hir::HirId) -> Self::Result {
        if let Some(did) = path.res.opt_def_id()
            && let Some(local) = did.as_local()
            && self.candidates.contains(&local)
        {
            self.referenced.insert(local);
            if !self.direct_call_callees.contains(&id) {
                self.disqualified.insert(local);
            }
        }
        intravisit::walk_path(self, path)
    }

    fn visit_expr(&mut self, ex: &'tcx hir::Expr<'tcx>) -> Self::Result {
        if self.typeck.hir_owner == ex.hir_id.owner {
            match &ex.kind {
                hir::ExprKind::Call(callee, _) => {
                    if let hir::ExprKind::Path(qpath) = &callee.kind
                        && self.typeck.hir_owner == callee.hir_id.owner
                        && let Res::Def(DefKind::Fn | DefKind::AssocFn, did) =
                            self.typeck.qpath_res(qpath, callee.hir_id)
                        && let Some(local) = did.as_local()
                        && self.candidates.contains(&local)
                        && self.typeck.expr_adjustments(callee).is_empty()
                    {
                        self.direct_call_callees.insert(callee.hir_id);
                        self.referenced.insert(local);
                    }
                }
                hir::ExprKind::MethodCall(..) => {
                    if let Some(did) = self.typeck.type_dependent_def_id(ex.hir_id)
                        && let Some(local) = did.as_local()
                        && self.candidates.contains(&local)
                    {
                        self.referenced.insert(local);
                    }
                }
                hir::ExprKind::Path(qpath) => {
                    if let Res::Def(_, did) = self.typeck.qpath_res(qpath, ex.hir_id)
                        && let Some(local) = did.as_local()
                        && self.candidates.contains(&local)
                    {
                        self.referenced.insert(local);
                        if !self.direct_call_callees.contains(&ex.hir_id) {
                            self.disqualified.insert(local);
                        }
                    }
                }
                _ => {}
            }
            if let Some(did) = self.typeck.type_dependent_def_id(ex.hir_id)
                && let Some(local) = did.as_local()
                && self.candidates.contains(&local)
            {
                self.referenced.insert(local);
                if !matches!(ex.kind, hir::ExprKind::MethodCall(..))
                    && !self.direct_call_callees.contains(&ex.hir_id)
                {
                    self.disqualified.insert(local);
                }
            }
            if let Some(ty) = self.typeck.expr_ty_opt(ex) {
                let skip_outer = self.direct_call_callees.contains(&ex.hir_id)
                    && self.typeck.expr_adjustments(ex).is_empty();
                self.record_ty_fndefs(ty, skip_outer);
            }
            if let Some(args) = self.typeck.node_args_opt(ex.hir_id) {
                for arg in args.iter() {
                    if let Some(t) = arg.as_type() {
                        self.record_ty_fndefs(t, false);
                    }
                }
            }
        }
        intravisit::walk_expr(self, ex)
    }
}

fn extend_with_private_trait_helpers(
    tcx: TyCtxt<'_>,
    excluded_defs: &mut HashMap<LocalDefId, ir::ExcludedTrait>,
) {
    if excluded_defs.is_empty() || tcx.dcx().has_errors().is_some() {
        return;
    }
    let mut has_unexcludable_descendant: HashSet<LocalDefId> = HashSet::new();
    for def in tcx.iter_local_def_id() {
        let kind = tcx.def_kind(def);
        if kind == DefKind::GlobalAsm {
            return;
        }
        if is_unexcludable_nested_def(tcx, def, kind)
            || matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Trait)
        {
            let mut cur = Some(def);
            while let Some(id) = cur {
                if !has_unexcludable_descendant.insert(id) {
                    break;
                }
                cur = tcx.opt_local_parent(id);
            }
        }
    }

    let mut candidates: HashSet<LocalDefId> = HashSet::new();
    for def in tcx.iter_local_def_id() {
        if excluded_defs.contains_key(&def) {
            continue;
        }
        if is_eligible_private_helper(tcx, def, &has_unexcludable_descendant) {
            candidates.insert(def);
        }
    }
    if candidates.is_empty() {
        return;
    }

    enum Caller {
        Seed(ir::ExcludedTrait),
        Candidate(LocalDefId),
        NonExcluded,
    }

    let mut seed_calls: HashMap<LocalDefId, BTreeSet<ir::ExcludedTrait>> = HashMap::new();
    let mut cand_edges: HashMap<LocalDefId, HashSet<LocalDefId>> = HashMap::new();
    let mut non_excluded_roots: HashSet<LocalDefId> = HashSet::new();
    let mut all_disqualified: HashSet<LocalDefId> = HashSet::new();

    for owner in tcx.hir_body_owners() {
        let caller = if let Some(&tr) = excluded_defs.get(&owner) {
            Caller::Seed(tr)
        } else if let Some(cand) = enclosing_candidate_helper(tcx, owner, &candidates) {
            Caller::Candidate(cand)
        } else {
            Caller::NonExcluded
        };
        let typeck_root = tcx.typeck_root_def_id_local(owner);
        if !tcx.has_typeck_results(typeck_root) {
            return;
        }
        let typeck = tcx.typeck(typeck_root);
        let body = tcx.hir_body_owned_by(owner);
        let mut visitor = HelperRefVisitor {
            typeck,
            candidates: &candidates,
            direct_call_callees: HashSet::new(),
            referenced: HashSet::new(),
            disqualified: HashSet::new(),
        };
        intravisit::Visitor::visit_body(&mut visitor, body);
        all_disqualified.extend(visitor.disqualified);
        for target in visitor.referenced {
            match caller {
                Caller::Seed(tr) => {
                    seed_calls.entry(target).or_default().insert(tr);
                }
                Caller::Candidate(src) => {
                    if src != target {
                        cand_edges.entry(src).or_default().insert(target);
                    }
                }
                Caller::NonExcluded => {
                    non_excluded_roots.insert(target);
                }
            }
        }
    }

    let mut reach_trait: HashMap<LocalDefId, ir::ExcludedTrait> = HashMap::new();
    let mut queue: VecDeque<LocalDefId> = VecDeque::new();
    for (&cand, traits) in &seed_calls {
        if all_disqualified.contains(&cand) {
            continue;
        }
        if let Some(&min_tr) = traits.iter().next() {
            reach_trait.insert(cand, min_tr);
            queue.push_back(cand);
        }
    }
    while let Some(u) = queue.pop_front() {
        let tr = reach_trait[&u];
        if let Some(nexts) = cand_edges.get(&u) {
            for &v in nexts {
                if all_disqualified.contains(&v) {
                    continue;
                }
                let improved = match reach_trait.get(&v) {
                    None => true,
                    Some(&cur) => tr < cur,
                };
                if improved {
                    reach_trait.insert(v, tr);
                    queue.push_back(v);
                }
            }
        }
    }

    let mut non_excluded: HashSet<LocalDefId> = non_excluded_roots;
    non_excluded.extend(all_disqualified.iter().copied());
    for &cand in &candidates {
        if !reach_trait.contains_key(&cand) {
            non_excluded.insert(cand);
        }
    }
    let mut ne_queue: VecDeque<LocalDefId> = non_excluded.iter().copied().collect();
    while let Some(u) = ne_queue.pop_front() {
        if let Some(nexts) = cand_edges.get(&u) {
            for &v in nexts {
                if non_excluded.insert(v) {
                    ne_queue.push_back(v);
                }
            }
        }
    }

    let mut excluded_helpers: HashMap<LocalDefId, ir::ExcludedTrait> = HashMap::new();
    for (cand, tr) in reach_trait {
        if !non_excluded.contains(&cand) {
            excluded_helpers.insert(cand, tr);
        }
    }
    if excluded_helpers.is_empty() {
        return;
    }
    for def in tcx.iter_local_def_id() {
        if !excluded_defs.contains_key(&def)
            && let Some(tr) = find_excluded_ancestor(tcx, def, &excluded_helpers)
        {
            excluded_defs.insert(def, tr);
        }
    }
}

pub(in crate::capture) fn build_exclusion_index(
    tcx: TyCtxt<'_>,
    requested: &BTreeSet<ir::ExcludedTrait>,
) -> Result<ExclusionIndex, Failure> {
    if requested.is_empty() {
        return Ok(ExclusionIndex::default());
    }
    let excluded_traits = resolve_excluded_traits(tcx, requested)?;
    let mut excluded_impls = HashMap::new();
    for def in tcx.iter_local_def_id() {
        if tcx.def_kind(def) != (DefKind::Impl { of_trait: true }) {
            continue;
        }
        let trait_did =
            tcx.impl_trait_header(def).trait_ref.instantiate_identity().skip_norm_wip().def_id;
        if let Some(&tr) = excluded_traits.get(&trait_did)
            && admit_safe_impl(tcx, def, true).is_ok()
        {
            excluded_impls.insert(def, tr);
        }
    }
    let mut excluded_defs = HashMap::new();
    for def in tcx.iter_local_def_id() {
        if let Some(tr) = find_excluded_ancestor(tcx, def, &excluded_impls) {
            excluded_defs.insert(def, tr);
        }
    }
    extend_with_private_trait_helpers(tcx, &mut excluded_defs);
    Ok(ExclusionIndex { excluded_traits, excluded_defs })
}

impl ExclusionIndex {
    pub(in crate::capture) fn is_empty(&self) -> bool {
        self.excluded_traits.is_empty()
    }

    pub(in crate::capture) fn excluded_for_local(&self, def: LocalDefId) -> Option<ir::ExcludedTrait> {
        self.excluded_defs.get(&def).copied()
    }

    pub(in crate::capture) fn check_def_id(
        &self,
        tcx: TyCtxt<'_>,
        def_id: DefId,
        context: &str,
    ) -> extract::Result<()> {
        if let Some(local) = def_id.as_local()
            && let Some(&tr) = self.excluded_defs.get(&local)
        {
            return Err(format!(
                "{context} references excluded item `{}` (excluded by `{}`)",
                tcx.def_path_str(def_id),
                tr.as_str()
            ));
        }
        if let Some(&tr) = self.excluded_traits.get(&def_id) {
            return Err(format!(
                "{context} references excluded trait `{}`",
                tr.as_str()
            ));
        }
        Ok(())
    }

    /// Check whether a trait `principal_did` is itself excluded or has an
    /// excluded supertrait, using `rustc_trait_selection::traits::supertraits`
    /// ("elaborate(cx, [trait_ref.upcast(cx)]).filter_only_self()
    /// .filter_to_traits()").
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/elaborate.rs#L346-L351
    pub(in crate::capture) fn check_trait_or_supertraits<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        principal_did: DefId,
        context: &str,
    ) -> extract::Result<()> {
        if let Some(&tr) = self.excluded_traits.get(&principal_did) {
            return Err(format!(
                "{context} references `dyn {}` (excluded trait)",
                tr.as_str()
            ));
        }
        for super_ref in rustc_trait_selection::traits::supertraits(
            tcx,
            ty::Binder::dummy(ty::TraitRef::identity(tcx, principal_did)),
        ) {
            let super_did = super_ref.def_id();
            if let Some(&tr) = self.excluded_traits.get(&super_did) {
                return Err(format!(
                    "{context} references `dyn {}`, whose supertrait `{}` is excluded",
                    tcx.def_path_str(principal_did),
                    tr.as_str()
                ));
            }
        }
        Ok(())
    }

    /// Check a `ty::FnDef` or `ty::Closure` type against the exclusion set.
    ///
    /// Resolves monomorphic trait/function items with `Instance::try_resolve`
    /// (`"Ok(Some(instance))"` or `Ok(None)`/`Err(ErrorGuaranteed)`), inspects
    /// `tcx.trait_of_assoc` ("If the given DefId is an associated item of a
    /// trait, returns the DefId of the trait; otherwise, returns None."),
    /// checks `tcx.codegen_select_candidate` so default methods inherited by an
    /// empty excluded trait impl (such as `core::error::Error::source`) fail
    /// closed when `Self` selects a local excluded impl, and for non-local
    /// `FnDef`s elaborates `tcx.predicates_of(def_id).instantiate(tcx, args)`
    /// via `rustc_trait_selection::traits::elaborate` so external callees with
    /// excluded-trait bounds (or supertrait bounds, e.g. `Result::unwrap`) fail
    /// closed before reaching excluded impls. The predicates of a non-local
    /// resolved instance are elaborated too, so a blanket impl bounded on an
    /// excluded trait fails closed.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L489-L505
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L1962-L1969
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L423-L425
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L1580-L1585
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/elaborate.rs#L84-L87
    pub(in crate::capture) fn check_fn_ty<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        fn_ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        match *fn_ty.kind() {
            ty::FnDef(def_id, args) => {
                self.check_def_id(tcx, def_id, context)?;
                let excluded_assoc_trait = tcx
                    .trait_of_assoc(def_id)
                    .and_then(|trait_did| self.excluded_traits.get(&trait_did).map(|&tr| (trait_did, tr)));
                let is_concrete = !fn_ty.has_non_region_param()
                    && !fn_ty.has_non_region_infer()
                    && !fn_ty.references_error();
                if is_concrete {
                    match ty::Instance::try_resolve(tcx, typing_env, def_id, args) {
                        Ok(Some(instance)) => {
                            self.check_def_id(tcx, instance.def_id(), context)?;
                            // A non-local trait method can resolve to a
                            // blanket impl whose bounds name an excluded
                            // trait that `def_id`'s own predicates do not
                            // (e.g. `<E as ToString>::to_string` resolves
                            // through the `ToString` blanket impl for
                            // every `T: Display`), so elaborate the
                            // resolved item's predicates too.
                            if let ty::InstanceKind::Item(item_did) = instance.def
                                && item_did != def_id
                                && !item_did.is_local()
                            {
                                self.check_nonlocal_predicates(
                                    tcx,
                                    item_did,
                                    instance.args,
                                    context,
                                )?;
                            }
                        }
                        Ok(None) | Err(_) => {
                            if let Some((_, tr)) = excluded_assoc_trait {
                                return Err(format!(
                                    "{context} references unresolvable item `{}` of excluded trait `{}`",
                                    tcx.def_path_str(def_id),
                                    tr.as_str()
                                ));
                            }
                        }
                    }
                    if let Some((trait_did, _)) = excluded_assoc_trait {
                        let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, args);
                        match tcx.codegen_select_candidate(typing_env.as_query_input(trait_ref)) {
                            Ok(ImplSource::UserDefined(data)) => {
                                self.check_def_id(tcx, data.impl_def_id, context)?;
                            }
                            Ok(_) => {}
                            Err(_) => {
                                return Err(format!(
                                    "{context} failed to select impl for excluded trait item `{}`",
                                    tcx.def_path_str(def_id)
                                ));
                            }
                        }
                    }
                } else if let Some((_, tr)) = excluded_assoc_trait {
                    return Err(format!(
                        "{context} references polymorphic item `{}` of excluded trait `{}`",
                        tcx.def_path_str(def_id),
                        tr.as_str()
                    ));
                }
                if !def_id.is_local() {
                    self.check_nonlocal_predicates(tcx, def_id, args, context)?;
                }
                Ok(())
            }
            ty::Closure(def_id, _) => self.check_def_id(tcx, def_id, context),
            _ => Ok(()),
        }
    }

    /// Elaborate `tcx.predicates_of(def_id).instantiate(tcx, args)` (which
    /// includes the predicates of `def_id`'s parent impl or trait) for a
    /// non-local item and check every trait bound, and its supertraits,
    /// against the exclusion set.
    pub(in crate::capture) fn check_nonlocal_predicates<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        args: ty::GenericArgsRef<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        let instantiated = tcx.predicates_of(def_id).instantiate(tcx, args);
        let clauses = instantiated
            .predicates
            .into_iter()
            .map(|pred| pred.skip_norm_wip());
        for clause in rustc_trait_selection::traits::elaborate(tcx, clauses) {
            if let ty::ClauseKind::Trait(trait_pred) = clause.kind().skip_binder() {
                self.check_trait_or_supertraits(
                    tcx,
                    trait_pred.def_id(),
                    &format!(
                        "{context} (non-local callee `{}` trait bound)",
                        tcx.def_path_str(def_id)
                    ),
                )?;
            }
        }
        Ok(())
    }

    /// Check all types nested in `ty` (via `ty.walk()`) for direct references
    /// to excluded `FnDef`s, `Closure`s, local ADTs nested in excluded impls,
    /// or `dyn <ExcludedTrait>` trait objects.
    pub(in crate::capture) fn check_ty_mentions<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        for arg in ty.walk() {
            let Some(nested) = arg.as_type() else {
                continue;
            };
            match *nested.kind() {
                ty::FnDef(..) | ty::Closure(..) => {
                    self.check_fn_ty(tcx, typing_env, nested, context)?;
                }
                ty::Adt(adt, _) => {
                    self.check_def_id(tcx, adt.did(), context)?;
                }
                ty::Dynamic(preds, ..) => {
                    if let Some(principal_did) = preds.principal_def_id() {
                        self.check_trait_or_supertraits(tcx, principal_did, context)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
