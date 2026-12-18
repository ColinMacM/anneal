// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

mod collisions;
mod consts;
mod exclusion;
mod exclusion_body;
mod stubs;

use rustc_hir as hir;
use rustc_hir::{
    LangItem,
    attrs::{AttributeKind, InlineAttr},
    def::{CtorKind, CtorOf, DefKind},
};
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::{def_id::LocalDefId, sym};

pub(crate) use self::exclusion::ExclusionIndex;
pub(super) use self::{collisions::*, consts::*, exclusion::*, stubs::*};
use crate::{extract, tripwires};

pub(super) fn callable(kind: DefKind) -> bool {
    matches!(kind, DefKind::Fn | DefKind::AssocFn)
}

// Census policy is independent of successful body translation. Rust calls
// `hir_body_owners` an iterator over "all body-owners in this crate". Every
// such owner is required, including closures and anonymous/inline constants.
// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/hir/map.rs#L362-L367
//
// Functions (including declarations), statics, named constants, datatype and
// trait/impl owners, and global assembly also require explicit admission even
// without a HIR body. The initial adapter rejects unsupported owners instead
// of silently dropping their contracts or layout obligations.
//
// Other definitions describe names, parameters, or components of these owners;
// absent a body they add no separate obligation in this adapter. In particular,
// `Ctor` "Refers to the struct or enum variant's constructor", while the type
// owner is separately required. Unused `AnonConst` entries can be "unused and
// incomplete", with queries that "ICE when using this `DefId`". Use the body
// inventory rather than demanding a body query from every definition.
// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/def.rs#L99-L205
//
// Keep this match exhaustive: a compiler upgrade must classify each new kind.
//
// `DefKind::ForeignMod` and `DefKind::ForeignTy` are unconditionally required
// even without child items or HIR bodies: an item-less
// `#[link(name = "...")] unsafe extern "C" {}` block embeds link-time
// native-library obligations into crate metadata, and foreign types introduce
// unmodeled FFI invariants.
//
// Externally visible `DefKind::Macro(..)` items (`#[macro_export]`,
// `pub macro`, or `pub use`-reexported macros) are required in whole-crate
// scope because they expand into downstream crates (where `rustc`'s
// `unsafe_code` lint exempts tokens originating from external macro spans).
// Crate-private helper `macro_rules!` remain non-required when bodyless
// because every crate-local expansion is already captured in caller MIR.
pub(super) fn required(tcx: TyCtxt<'_>, def: LocalDefId, kind: DefKind, has_body: bool) -> bool {
    match kind {
        DefKind::Fn
        | DefKind::AssocFn
        | DefKind::Static { .. }
        | DefKind::Const { .. }
        | DefKind::AssocConst { .. }
        | DefKind::Struct
        | DefKind::Enum
        | DefKind::Union
        | DefKind::Trait
        | DefKind::Impl { .. }
        | DefKind::GlobalAsm
        | DefKind::ForeignMod
        | DefKind::ForeignTy => true,
        DefKind::Macro(..) => {
            has_body
                || tcx.effective_visibilities(()).is_exported(def)
                || tcx.visibility(def).is_public()
        }
        DefKind::Mod
        | DefKind::Variant
        | DefKind::TyAlias
        | DefKind::TraitAlias
        | DefKind::AssocTy
        | DefKind::TyParam
        | DefKind::ConstParam
        | DefKind::Ctor(..)
        | DefKind::ExternCrate
        | DefKind::Use
        | DefKind::AnonConst
        | DefKind::InlineConst
        | DefKind::OpaqueTy
        | DefKind::Field
        | DefKind::LifetimeParam
        | DefKind::Closure
        | DefKind::SyntheticCoroutineBody => has_body,
    }
}

// Required does not mean supported. Whole-crate capture must admit every
// required owner, including owners with no runtime body:
// - Fieldless enums without explicit discriminant `AnonConst`s are admitted
//   via the type adapter.
// - Pure array-length, repeat-count, and discriminant `AnonConst`s,
//   non-generic pure-value `Const`/`AssocConst` items, safe `Trait`
//   declarations (plus their bodyless safe Rust-ABI `AssocFn` and
//   `AssocConst` items), and safe `Impl` blocks whose child items are
//   checked separately are admitted fail-closed below with no fabricated body.
// - Required `Macro` items stay refused: no scan of an exported
//   `macro_rules!` definition bounds its downstream expansions. Macro and
//   item names in the definition (`inner!`, `crate::g!`) resolve at the
//   call site, metavariables splice in caller tokens such as `unsafe` or a
//   macro path, and a construct that ends in definition tokens takes the
//   definition's span, for which the `unsafe_code` lint stays silent. When
//   two spans' contexts differ, `Span::to` "consider[s] the combined span
//   to be produced by the macro", and a lint whose span `in_external_macro`
//   attributes to an imported bang macro is dropped unless the lint sets
//   `report_in_external_macro`, which `UNSAFE_CODE` does not.
//   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L1142-L1165
//   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/hygiene.rs#L920-L938
//   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/lint.rs#L440-L475
//   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_lint/src/builtin.rs#L192-L230
// - `Struct` owners whose type `extract::ty` admits (non-generic crate-local
//   structs without `Drop`, unsafe fields, interior mutability, unmodeled
//   representations, or fields outside the Profile v2 data fragment), and
//   their function-like constructors, are admitted with no fabricated body.
// - `InlineConst`, `Static`, `Union`, `ForeignMod`, `ForeignTy`,
//   `GlobalAsm`, and bodyless free `Fn` items remain explicit refusals in
//   whole-crate scope.
// - Callables with bodies are only candidates here: `collect` publishes one
//   only if `extract::body` translates it, refusing intrinsics, generics,
//   unsupported entry conditions, and unmodeled codegen attributes.

/// One attribute kind that a caller of [`check_non_callable_attrs`] has
/// validated (or shown to be inert) for its item, beyond the benign set that
/// every item admits.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ExtraAttr {
    None,
    /// `#[repr(..)]` on `Struct` constant types, whose `adt.repr()` options
    /// the caller validates separately.
    Repr,
    /// `#[inline]` on a bodyless trait method declaration. rustc's inline
    /// attribute parser lists that target as
    /// `Warn(Target::Method(MethodKind::Trait { body: false }))`, accepting
    /// the attribute there with a lint, while every body-bearing method
    /// target is `Allow`. The declaration has no body to codegen, and an
    /// implementing method inherits only `#[align]` and `#[track_caller]`
    /// from it, not inlining. Only the modes [`extract::codegen_attrs`]
    /// admits on bodies pass.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_attr_parsing/src/attributes/inline.rs#L15-L29
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L316-L317
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L355-L358
    Inline,
}

/// Mirror the inlining modes that [`extract::codegen_attrs`] admits on
/// callables with bodies. The match is exhaustive so that a new mode fails to
/// compile here instead of being admitted silently.
pub(super) fn inline_mode_admitted(inline: &InlineAttr) -> bool {
    match inline {
        InlineAttr::None | InlineAttr::Hint | InlineAttr::Always | InlineAttr::Never => true,
        InlineAttr::Force { .. } => false,
    }
}

/// Reject attributes on non-callable items whose semantic effect the scalar
/// model does not capture (`#[linkage]`, `#[no_mangle]`, `#[export_name]`,
/// `#[rustc_*]`, etc.). `extra` names one further attribute kind that the
/// caller has validated for this item (see [`ExtraAttr`]).
pub(super) fn check_non_callable_attrs(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    extra: ExtraAttr,
    context: &str,
) -> extract::Result<()> {
    for attr in tcx.hir_attrs(tcx.local_def_id_to_hir_id(def)) {
        match attr {
            hir::Attribute::Parsed(AttributeKind::Repr { .. }) if extra == ExtraAttr::Repr => {}
            hir::Attribute::Parsed(AttributeKind::Inline(inline, _))
                if extra == ExtraAttr::Inline && inline_mode_admitted(inline) => {}
            hir::Attribute::Parsed(kind) => match kind {
                AttributeKind::AutomaticallyDerived
                | AttributeKind::CfgAttrTrace
                | AttributeKind::CfgTrace(_)
                | AttributeKind::Deprecated { .. }
                | AttributeKind::Doc(_)
                | AttributeKind::DocComment { .. }
                | AttributeKind::DoNotRecommend
                | AttributeKind::MustUse { .. }
                | AttributeKind::OnConst { .. }
                | AttributeKind::OnMove { .. }
                | AttributeKind::OnUnimplemented { .. }
                | AttributeKind::OnUnknown { .. }
                | AttributeKind::OnUnmatchArgs { .. } => {}
                other => {
                    return Err(format!("{context}: unmodeled attribute {other:?} is unsupported"));
                }
            },
            hir::Attribute::Unparsed(item) => {
                let segments = item.path.segments.as_ref();
                let is_lint_attr = segments.len() == 1
                    && matches!(
                        segments[0],
                        sym::allow | sym::warn | sym::deny | sym::forbid | sym::expect
                    );
                let is_tool_attr =
                    segments.len() >= 2 && matches!(segments[0].as_str(), "clippy" | "rustfmt");
                if !is_lint_attr && !is_tool_attr {
                    return Err(format!(
                        "{context}: unmodeled attribute `{}` is unsupported",
                        item.path
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Admit only safe, ordinary Rust trait declarations (not `unsafe trait`,
/// `const trait`, `auto trait`, `#[marker]`, `#[fundamental]`, coinductive,
/// specialization, or `#[rustc_*]`-attributed traits).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/trait_def.rs#L19-L84
pub(super) fn admit_safe_trait(tcx: TyCtxt<'_>, def: LocalDefId) -> extract::Result<()> {
    extract::check_trait_def_flags(
        tcx,
        def.to_def_id(),
        "whole-crate obligation is unsupported: Trait",
    )?;
    check_non_callable_attrs(
        tcx,
        def,
        ExtraAttr::None,
        "whole-crate obligation is unsupported: Trait",
    )
}

/// Admit safe inherent or trait `Impl` blocks whose associated items are
/// separately checked by `collect` / `whole_crate_item`. Reject `unsafe impl`
/// (except builtin `#[derive(Clone, Copy)]`'s `core::clone::TrivialClone`
/// marker impl, where `rustc` checks `self.is_automatically_derived(def_id)`
/// and `RustcBuiltinMacro` on the derive expansion), negative/reservation
/// impls (`ImplPolarity::{Negative, Reservation}`), `default impl`, `const
/// impl`, and unmodeled attributes.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L288-L294
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/predicate.rs#L272-L284
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/deriving/clone.rs#L71-L92
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L2047-L2060
pub(super) fn admit_safe_impl(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    of_trait: bool,
) -> extract::Result<()> {
    let impl_ = tcx.hir_expect_item(def).expect_impl();
    if impl_.constness != hir::Constness::NotConst {
        return Err(format!(
            "whole-crate obligation is unsupported: Impl {{ of_trait: {of_trait} }} (const impl)"
        ));
    }
    if of_trait {
        let Some(hir_header) = impl_.of_trait else {
            return Err(
                "whole-crate obligation is unsupported: Impl { of_trait: true } (missing header)"
                    .into(),
            );
        };
        if !matches!(hir_header.defaultness, hir::Defaultness::Final) {
            return Err(
                "whole-crate obligation is unsupported: Impl { of_trait: true } (default impl)"
                    .into(),
            );
        }
        let ty::ImplTraitHeader { trait_ref, polarity, safety, constness } =
            tcx.impl_trait_header(def);
        if constness != hir::Constness::NotConst {
            return Err(
                "whole-crate obligation is unsupported: Impl { of_trait: true } (const impl)"
                    .into(),
            );
        }
        if !matches!(polarity, ty::ImplPolarity::Positive) {
            return Err(format!(
                "whole-crate obligation is unsupported: Impl {{ of_trait: true }} \
                 ({polarity} polarity)"
            ));
        }
        if safety != hir::Safety::Safe {
            let trait_def_id = trait_ref.instantiate_identity().skip_norm_wip().def_id;
            let is_builtin_trivial_clone = !trait_def_id.is_local()
                && tcx.is_lang_item(trait_def_id, LangItem::TrivialClone)
                && tcx.is_builtin_derived(def.to_def_id());
            if !is_builtin_trivial_clone {
                return Err(
                    "whole-crate obligation is unsupported: Impl { of_trait: true } (unsafe impl)"
                        .into(),
                );
            }
        }
    }
    check_non_callable_attrs(
        tcx,
        def,
        ExtraAttr::None,
        &format!("whole-crate obligation is unsupported: Impl {{ of_trait: {of_trait} }}"),
    )
}

pub(super) fn whole_crate_item(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    has_body: bool,
    allow_foreign_exports: bool,
    exclusion_index: &ExclusionIndex,
    stub_index: &StubIndex,
    crate_facts: &tripwires::CrateFacts<'_>,
) -> extract::Result<()> {
    let kind = tcx.def_kind(def);
    if stub_index.is_stubbed(def) {
        return check_stub_hir_attrs(tcx, def);
    }
    if stub_index.is_body_internal_child(tcx, def, kind) {
        return Ok(());
    }
    match kind {
        DefKind::Fn | DefKind::AssocFn if has_body => Ok(()),
        // A static closure's body runs only when a body calls it, but it is
        // compiled (with any assembly in it) whenever its enclosing function
        // is. So `collect` extracts and audits every admitted closure body as
        // a non-root body, called or not, and its enclosing function must
        // itself be a captured whole-crate obligation (not excluded), from
        // which `extract::check_closure_escapes` refuses any escape of the
        // closure value. Closures inside a stubbed body are body-internal
        // children, admitted above without capture, like the stubbed body.
        DefKind::Closure if has_body => {
            let root = extract::check_static_closure_def(tcx, def.to_def_id())
                .map(|_| tcx.typeck_root_def_id_local(def))?;
            if stub_index.is_stubbed(root) || exclusion_index.excluded_for_local(root).is_some() {
                return Err(
                    "whole-crate obligation is unsupported: Closure in a stubbed or excluded \
                     function"
                        .into(),
                );
            }
            Ok(())
        }
        DefKind::ForeignMod => {
            check_non_callable_attrs(
                tcx,
                def,
                ExtraAttr::None,
                "whole-crate obligation is unsupported: ForeignMod",
            )?;
            let hir::ItemKind::ForeignMod { items, .. } = tcx.hir_expect_item(def).kind else {
                return Err("whole-crate obligation is unsupported: ForeignMod".into());
            };
            if items.is_empty() {
                return Err("empty ForeignMod block is unsupported".into());
            }
            for item_ref in items {
                let child = item_ref.owner_id.def_id;
                if tcx.def_kind(child) != DefKind::Fn {
                    return Err(format!(
                        "ForeignMod item `{}` of kind {:?} is unsupported",
                        extract::canonical_def_path(tcx, child),
                        tcx.def_kind(child)
                    ));
                }
                if !stub_index.is_stubbed(child) {
                    return Err(format!(
                        "unstubbed ForeignMod extern function `{}` is unsupported \
                         (use #[anneal::assume_stub(reason = \"...\")] or --assume-stub)",
                        extract::canonical_def_path(tcx, child)
                    ));
                }
            }
            Ok(())
        }
        DefKind::AssocFn => {
            let parent = tcx.local_parent(def);
            if tcx.def_kind(parent) != DefKind::Trait {
                return Err("whole-crate obligation is unsupported: AssocFn".into());
            }
            admit_safe_trait(tcx, parent)?;
            if let Some(intrinsic) = tcx.intrinsic(def) {
                return Err(format!(
                    "intrinsic `{}` is unsupported in trait declaration",
                    intrinsic.name
                ));
            }
            let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
            if sig.safety().is_unsafe() {
                return Err("unsafe trait method declarations are unsupported".into());
            }
            extract::admitted_abi_kind(tcx, sig, allow_foreign_exports)?;
            extract::codegen_attrs(tcx, def)?;
            check_non_callable_attrs(
                tcx,
                def,
                ExtraAttr::Inline,
                "whole-crate obligation is unsupported: AssocFn",
            )
        }
        DefKind::Trait => admit_safe_trait(tcx, def),
        DefKind::Impl { of_trait } => admit_safe_impl(tcx, def, of_trait),
        DefKind::Const { is_type_const } => {
            admit_const_item(tcx, def, false, is_type_const, has_body, exclusion_index, crate_facts)
        }
        DefKind::AssocConst { is_type_const } => {
            admit_const_item(tcx, def, true, is_type_const, has_body, exclusion_index, crate_facts)
        }
        DefKind::AnonConst => admit_anon_const(tcx, def, has_body, exclusion_index, crate_facts),
        // `instantiate_identity` "Makes the identity replacement
        // `T0 => T0, ..., TN => TN`", so a generic enum keeps its own
        // parameters and `extract::ty` refuses it. The enum's own type has no
        // projection for normalization to resolve.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/binder.rs#L665-L673
        DefKind::Enum => {
            check_non_callable_attrs(
                tcx,
                def,
                ExtraAttr::Repr,
                "whole-crate obligation is unsupported: Enum",
            )?;
            let is_generic = tcx
                .generics_of(def)
                .own_params
                .iter()
                .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime));
            if is_generic {
                crate::family::lower::admit_generic_adt_decl(tcx, def)
            } else {
                extract::ty(tcx, tcx.type_of(def).instantiate_identity().skip_norm_wip())
                    .map(|_| ())
            }
        }
        DefKind::Struct => {
            check_non_callable_attrs(
                tcx,
                def,
                ExtraAttr::Repr,
                "whole-crate obligation is unsupported: Struct",
            )?;
            let is_generic = tcx
                .generics_of(def)
                .own_params
                .iter()
                .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime));
            if is_generic {
                crate::family::lower::admit_generic_adt_decl(tcx, def)
            } else {
                extract::ty(tcx, tcx.type_of(def).instantiate_identity().skip_norm_wip())
                    .map(|_| ())
            }
        }
        DefKind::Union => {
            check_non_callable_attrs(
                tcx,
                def,
                ExtraAttr::Repr,
                "whole-crate obligation is unsupported: Union",
            )?;
            extract::ty(tcx, tcx.type_of(def).instantiate_identity().skip_norm_wip()).map(|_| ())
        }
        // `Ctor` "Refers to the struct or enum variant's constructor"; a
        // function-like struct constructor builds exactly the struct's
        // aggregate, so it is admitted with its struct.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/def.rs#L99-L205
        DefKind::Ctor(CtorOf::Struct, CtorKind::Fn) => {
            let parent = tcx.local_parent(def);
            if tcx.def_kind(parent) != DefKind::Struct {
                return Err("whole-crate obligation is unsupported: Ctor".into());
            }
            whole_crate_item(
                tcx,
                parent,
                false,
                allow_foreign_exports,
                exclusion_index,
                stub_index,
                crate_facts,
            )
        }
        other => Err(format!("whole-crate obligation is unsupported: {other:?}")),
    }
}
