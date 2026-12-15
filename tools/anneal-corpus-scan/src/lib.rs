// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Standalone Rust MIR corpus coverage analysis core (`anneal-crate-scan/v1`).
//!
//! Pure `#![no_std]` + `alloc` library with zero `rustc_private` dependency.
//! Implements taxonomy loading, macro-line partitioning, transitive call-graph
//! admission closure, and 6-class `unsafe` classification.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

use alloc::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    string::{String, ToString},
    vec::Vec,
};

use serde::{Deserialize, Serialize};

pub mod pareto;
pub use pareto::{
    CoupledBundle, GreedyUnlockStep, MAX_ACTIONABLE_BUNDLES, MAX_GREEDY_STEPS, ParetoEntry,
    ParetoReport, compute_line_dedup_pareto,
};

/// Canonical per-crate scan JSON schema identifier.
pub const SCAN_SCHEMA: &str = "anneal-crate-scan/v1";

/// Scanner semantic version recorded in emitted scan reports.
pub const SCANNER_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Composite taxonomy parent IDs that must expand to atomic sub-codes.
pub const COMPOSITE_PARENTS: &[&str] = &[
    "term_call_indirect_dyn_closure_generic_external_ffi",
    "ty_fnptr_fndef_closure_dyn_trait_coroutine_foreign",
    "cast_float_fnptr_coercions_subtype",
    "ty_nested_refs_ptrs_mixed_body",
];

/// Synthetic scanner blockers emitted by [`finalize_crate_report`] outside
/// `canonical_taxonomy_v1.json`.
pub const SYNTHETIC_BLOCKER_IDS: &[&str] = &[
    "post_write_compiler_error",
    "term_call_intra_unresolved_callee",
    "duplicate_def_index",
    "taxonomy_version_mismatch",
];

/// Six operational Rust `unsafe` classes tracked by the corpus scanner.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnsafeOpClass {
    RawPtrDeref,
    FfiExternUnsafeFn,
    UnionFieldAccess,
    StaticMutThreadLocal,
    InlineAsm,
    TransmutePtrIntCast,
}

/// Macro expansion origin for a source item or `unsafe` operation site.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MacroOrigin {
    #[default]
    DirectSource,
    LocalMacro,
    ExternalMacro,
    Desugaring,
}

/// Verification support status for an `unsafe` operation site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnsafeSupportKind {
    Modeled,
    AssumedContract,
    Unsupported,
}

/// Atomic sub-code entry nested inside a composite taxonomy construct.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AtomicSubcode {
    pub sub_id: String,
    pub category: String,
    pub unsafe_class: String,
    pub oracle_coverage: String,
    pub desc: String,
}

/// One construct entry from `canonical_taxonomy_v1.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaxonomyConstruct {
    pub id: String,
    pub mir_family: String,
    pub variant: String,
    pub primary_category: String,
    #[serde(default)]
    pub secondary_categories: Vec<String>,
    pub status: String,
    pub admissible_for_coverage: bool,
    pub capture_lean_mismatch: bool,
    pub unsafe_class: String,
    pub oracle_coverage: String,
    pub correspondence_tier: String,
    #[serde(default)]
    pub atomic_subcodes: Vec<AtomicSubcode>,
}

/// Parsed view of `canonical_taxonomy_v1.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaxonomyRegistry {
    pub schema: String,
    pub taxonomy_version: String,
    pub total_constructs: usize,
    pub categories: BTreeMap<String, String>,
    pub constructs: Vec<TaxonomyConstruct>,
}

impl TaxonomyRegistry {
    /// Parse and validate the checked-in `canonical_taxonomy_v1.json` catalog.
    pub fn checked_in() -> Result<Self, String> {
        Self::from_json_str(include_str!("../canonical_taxonomy_v1.json"))
    }

    /// Parse and validate a `canonical_taxonomy_v1.json` document.
    pub fn from_json_str(raw: &str) -> Result<Self, String> {
        let reg: Self = serde_json::from_str(raw).map_err(|e| e.to_string())?;
        if reg.schema != "anneal-taxonomy/v1" {
            return Err(String::from("unexpected taxonomy schema"));
        }
        if reg.constructs.is_empty() || reg.total_constructs != reg.constructs.len() {
            return Err(String::from("total_constructs mismatch"));
        }
        let mut seen = BTreeSet::new();
        for c in &reg.constructs {
            if !seen.insert(c.id.as_str()) {
                return Err(String::from("duplicate taxonomy construct id"));
            }
            for sub in &c.atomic_subcodes {
                if !seen.insert(sub.sub_id.as_str()) {
                    return Err(String::from("duplicate taxonomy subcode id"));
                }
            }
        }
        Ok(reg)
    }

    /// Resolve category and oracle coverage of an atomic construct or sub-code.
    pub fn resolve_atomic(&self, id: &str) -> Option<(&str, &str)> {
        for c in &self.constructs {
            if c.id == id && !COMPOSITE_PARENTS.contains(&id) {
                return Some((c.primary_category.as_str(), c.oracle_coverage.as_str()));
            }
            for sub in &c.atomic_subcodes {
                if sub.sub_id == id {
                    return Some((sub.category.as_str(), sub.oracle_coverage.as_str()));
                }
            }
        }
        None
    }
}

/// Raw `unsafe` operation site collected during MIR walking.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RawUnsafeOp {
    pub op_class_id: UnsafeOpClass,
    pub construct_id: String,
    pub origin: MacroOrigin,
}

/// Resolved `unsafe` operation site in `anneal-crate-scan/v1`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnsafeOpSite {
    pub op_class_id: UnsafeOpClass,
    pub construct_id: String,
    pub origin: MacroOrigin,
    pub modeled_or_assumed: UnsafeSupportKind,
    pub oracle_coverage: String,
}

/// Raw per-function walker output prior to transitive closure and attribution.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RawFunctionInput {
    pub def_index: u32,
    pub def_path: String,
    pub is_unsafe_fn: bool,
    pub is_generic: bool,
    pub is_macro_generated: bool,
    pub macro_origin: MacroOrigin,
    pub direct_blockers: BTreeSet<String>,
    pub local_arg_lines: BTreeSet<(String, u32)>,
    pub callsite_lines: BTreeSet<(String, u32)>,
    pub out_dir_lines: BTreeSet<(String, u32)>,
    pub callees: BTreeSet<u32>,
    pub unsafe_ops: Vec<RawUnsafeOp>,
}

/// Resolved per-function record in `anneal-crate-scan/v1`.
///
/// `direct_admissible` reflects per-function local blockers (excluding
/// `unit_level_blockers` and callees). `transitive_admissible` adds
/// `unit_level_blockers` and fail-closed closure over intra-crate `callees`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionScanRecord {
    pub def_path: String,
    pub is_unsafe_fn: bool,
    pub is_generic: bool,
    pub is_macro_generated: bool,
    pub macro_origin: MacroOrigin,
    pub unique_source_lines: Vec<(String, u32)>,
    pub direct_blockers: Vec<String>,
    pub transitive_blockers: Vec<String>,
    pub direct_admissible: bool,
    pub transitive_admissible: bool,
    pub intra_crate_callees: Vec<String>,
    pub unsafe_ops: Vec<UnsafeOpSite>,
}

/// Metadata supplied by the driver invocation around a scanned crate.
///
/// `crate_level_blockers` holds whole-crate `--scope Crate` gates kept
/// separate from per-function `--scope SelectedUnit` admissibility.
/// `unit_level_blockers` holds unit failures added to `transitive_blockers`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScanMetadata {
    pub taxonomy_version: String,
    pub rustc_version: String,
    pub crate_name: String,
    pub target_spec: String,
    pub crate_type: String,
    pub edition: String,
    pub rustc_exit_code: i32,
    pub crate_level_blockers: BTreeSet<String>,
    pub unit_level_blockers: BTreeSet<String>,
    pub unsafe_trait_or_impl_decls: u32,
}

/// Canonical per-crate scan output (`anneal-crate-scan/v1`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrateScanReport {
    pub schema: String,
    pub scanner_version: String,
    pub taxonomy_version: String,
    pub rustc_version: String,
    pub crate_name: String,
    pub target_spec: String,
    pub crate_type: String,
    pub edition: String,
    pub rustc_exit_code: i32,
    pub post_write_compiler_error: bool,
    pub crate_level_blockers: Vec<String>,
    pub unit_level_blockers: Vec<String>,
    pub zero_fn_crate: bool,
    pub scanned_loc: usize,
    pub direct_admitted_loc: usize,
    pub transitive_admitted_loc: usize,
    pub out_dir_generated_loc: usize,
    pub macro_generated_fns: usize,
    pub fns_only_blocked_by_diverging_unsupported_call: usize,
    pub unsafe_trait_or_impl_decls: u32,
    pub functions: Vec<FunctionScanRecord>,
}

/// Select attributed source lines using partition-then-fallback macro rules.
///
/// Whenever a function has local-argument or unexpanded spans, use only those
/// lines so wrapper macros do not smear sibling functions together. Pure
/// template-synthesized macros with empty local-argument lines fall back to
/// their callsite lines.
pub fn select_attributed_lines(
    local_arg_lines: &BTreeSet<(String, u32)>,
    callsite_lines: &BTreeSet<(String, u32)>,
) -> BTreeSet<(String, u32)> {
    if !local_arg_lines.is_empty() { local_arg_lines.clone() } else { callsite_lines.clone() }
}

/// Classify an `unsafe` operation site given its enclosing function admission.
pub fn classify_unsafe_site(
    raw: &RawUnsafeOp,
    fn_admitted: bool,
    taxonomy: Option<&TaxonomyRegistry>,
) -> UnsafeOpSite {
    let modeled_or_assumed = if !fn_admitted {
        UnsafeSupportKind::Unsupported
    } else {
        match (raw.op_class_id, raw.construct_id.as_str()) {
            (
                UnsafeOpClass::RawPtrDeref,
                "ty_raw_ptr_single_level"
                | "rvalue_raw_ptr_address_of_and_fake_meta"
                | "binop_offset"
                | "term_call_core_slice_ops"
                | "term_call_core_scalar_cmp_mem_option",
            ) => UnsafeSupportKind::Modeled,
            (
                UnsafeOpClass::TransmutePtrIntCast,
                "cast_ptr_to_ptr"
                | "cast_pointer_with_exposed_provenance"
                | "cast_pointer_expose_provenance",
            ) => UnsafeSupportKind::Modeled,
            (
                UnsafeOpClass::FfiExternUnsafeFn,
                "item_unsafe_fn_entry" | "term_call_intra_unsafe_fn_callee",
            ) => UnsafeSupportKind::AssumedContract,
            _ => UnsafeSupportKind::Unsupported,
        }
    };
    let oracle_coverage = taxonomy
        .and_then(|t| t.resolve_atomic(&raw.construct_id))
        .map(|(_, o)| o.to_string())
        .unwrap_or_else(|| String::from("UNRESOLVED"));
    UnsafeOpSite {
        op_class_id: raw.op_class_id,
        construct_id: raw.construct_id.clone(),
        origin: raw.origin,
        modeled_or_assumed,
        oracle_coverage,
    }
}

/// Resolve transitive call-graph closure, line deduplication, and `unsafe`
/// classification into a canonical `anneal-crate-scan/v1` report.
///
/// Transitive closure checks reachable intra-crate `callees` (whereas Lean
/// Profile v1 checks all crate bodies and refuses `unsafe fn` callees; Profile
/// v2/v3 admits intra-crate `unsafe fn` callees while enforcing call-site
/// safety contracts), failing closed on callee blockers, missing `def_index`
/// entries, duplicate `def_index` entries, and post-write compiler errors.
pub fn finalize_crate_report(
    meta: ScanMetadata,
    raw_fns: &[RawFunctionInput],
    taxonomy: Option<&TaxonomyRegistry>,
) -> CrateScanReport {
    let post_write_err = meta.rustc_exit_code != 0;
    let mut extra_unit_blockers = meta.unit_level_blockers;
    let taxonomy_version = match (&meta.taxonomy_version, taxonomy) {
        (v, Some(reg)) if v.is_empty() => reg.taxonomy_version.clone(),
        (v, Some(reg)) if v != &reg.taxonomy_version => {
            extra_unit_blockers.insert(String::from("taxonomy_version_mismatch"));
            v.clone()
        }
        (v, _) => v.clone(),
    };
    let mut by_idx: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    for (i, f) in raw_fns.iter().enumerate() {
        by_idx.entry(f.def_index).or_default().push(i);
    }

    let mut all_lines: BTreeSet<(String, u32)> = BTreeSet::new();
    let mut direct_blocked_lines: BTreeSet<(String, u32)> = BTreeSet::new();
    let mut trans_blocked_lines: BTreeSet<(String, u32)> = BTreeSet::new();
    let mut out_dir_all: BTreeSet<(String, u32)> = BTreeSet::new();
    let mut macro_generated_fns = 0usize;
    let mut only_diverging = 0usize;
    let mut records = Vec::with_capacity(raw_fns.len());

    for f in raw_fns {
        if f.is_macro_generated {
            macro_generated_fns += 1;
        }
        out_dir_all.extend(f.out_dir_lines.iter().cloned());
        let lines = select_attributed_lines(&f.local_arg_lines, &f.callsite_lines);
        all_lines.extend(lines.iter().cloned());

        let mut trans: BTreeSet<String> = extra_unit_blockers.clone();
        trans.extend(f.direct_blockers.iter().cloned());
        if by_idx.get(&f.def_index).is_some_and(|idxs| idxs.len() > 1) {
            trans.insert(String::from("duplicate_def_index"));
        }
        if post_write_err {
            trans.insert(String::from("post_write_compiler_error"));
        }
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        for &callee in &f.callees {
            if visited.insert(callee) {
                queue.push_back(callee);
            }
        }
        let mut callee_paths = BTreeSet::new();
        while let Some(cid) = queue.pop_front() {
            if let Some(indices) = by_idx.get(&cid) {
                if indices.len() > 1 {
                    trans.insert(String::from("duplicate_def_index"));
                }
                for &ci in indices {
                    let target = &raw_fns[ci];
                    callee_paths.insert(target.def_path.clone());
                    trans.extend(target.direct_blockers.iter().cloned());
                    for &next in &target.callees {
                        if visited.insert(next) {
                            queue.push_back(next);
                        }
                    }
                }
            } else {
                // Match Lean `callsAdmitted` / `evalCallV2`: missing callees
                // fail closed instead of leaving callers admitted.
                trans.insert(String::from("term_call_intra_unresolved_callee"));
            }
        }

        let direct_admissible = !post_write_err && f.direct_blockers.is_empty();
        let transitive_admissible = !post_write_err && trans.is_empty();
        if !direct_admissible {
            direct_blocked_lines.extend(lines.iter().cloned());
        }
        if !transitive_admissible {
            trans_blocked_lines.extend(lines.iter().cloned());
        }
        if trans.len() == 1 && trans.contains("term_call_diverging_other_unsupported") {
            only_diverging += 1;
        }
        let mut unsafe_ops: Vec<UnsafeOpSite> = f
            .unsafe_ops
            .iter()
            .map(|u| classify_unsafe_site(u, transitive_admissible, taxonomy))
            .collect();
        if f.is_unsafe_fn {
            unsafe_ops.push(classify_unsafe_site(
                &RawUnsafeOp {
                    op_class_id: UnsafeOpClass::FfiExternUnsafeFn,
                    construct_id: String::from("item_unsafe_fn_entry"),
                    origin: f.macro_origin,
                },
                transitive_admissible,
                taxonomy,
            ));
        }

        records.push(FunctionScanRecord {
            def_path: f.def_path.clone(),
            is_unsafe_fn: f.is_unsafe_fn,
            is_generic: f.is_generic,
            is_macro_generated: f.is_macro_generated,
            macro_origin: f.macro_origin,
            unique_source_lines: lines.into_iter().collect(),
            direct_blockers: f.direct_blockers.iter().cloned().collect(),
            transitive_blockers: trans.into_iter().collect(),
            direct_admissible,
            transitive_admissible,
            intra_crate_callees: callee_paths.into_iter().collect(),
            unsafe_ops,
        });
    }

    records.sort_by(|a, b| a.def_path.cmp(&b.def_path));
    let scanned_loc = all_lines.len();
    let direct_admitted_loc =
        if post_write_err { 0 } else { scanned_loc.saturating_sub(direct_blocked_lines.len()) };
    let transitive_admitted_loc =
        if post_write_err { 0 } else { scanned_loc.saturating_sub(trans_blocked_lines.len()) };

    CrateScanReport {
        schema: String::from(SCAN_SCHEMA),
        scanner_version: String::from(SCANNER_VERSION),
        taxonomy_version,
        rustc_version: meta.rustc_version,
        crate_name: meta.crate_name,
        target_spec: meta.target_spec,
        crate_type: meta.crate_type,
        edition: meta.edition,
        rustc_exit_code: meta.rustc_exit_code,
        post_write_compiler_error: post_write_err,
        crate_level_blockers: meta.crate_level_blockers.into_iter().collect(),
        unit_level_blockers: extra_unit_blockers.into_iter().collect(),
        zero_fn_crate: raw_fns.is_empty(),
        scanned_loc,
        direct_admitted_loc,
        transitive_admitted_loc,
        out_dir_generated_loc: out_dir_all.len(),
        macro_generated_fns,
        fns_only_blocked_by_diverging_unsupported_call: only_diverging,
        unsafe_trait_or_impl_decls: meta.unsafe_trait_or_impl_decls,
        functions: records,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk(id: u32, path: &str, lines: &[u32]) -> RawFunctionInput {
        RawFunctionInput {
            def_index: id,
            def_path: path.into(),
            local_arg_lines: lines.iter().map(|&n| ("src/lib.rs".into(), n)).collect(),
            ..Default::default()
        }
    }

    fn run(fns: &[RawFunctionInput], reg: Option<&TaxonomyRegistry>, exit: i32) -> CrateScanReport {
        finalize_crate_report(
            ScanMetadata { crate_name: "demo".into(), rustc_exit_code: exit, ..Default::default() },
            fns,
            reg,
        )
    }

    fn fget<'a>(rep: &'a CrateScanReport, p: &str) -> &'a FunctionScanRecord {
        rep.functions.iter().find(|f| f.def_path == p).expect(p)
    }

    #[test]
    fn taxonomy_parses_checked_in_and_rejects_invalid() {
        let reg = TaxonomyRegistry::checked_in().expect("taxonomy JSON must parse");
        assert!(reg.total_constructs >= 99);
        assert_eq!(reg.constructs.len(), reg.total_constructs);
        assert_eq!(reg.resolve_atomic("term_call_extern_ffi"), Some(("unsafe_ops", "RUSTC_ONLY")));
        assert_eq!(
            reg.resolve_atomic("cast_box_as_ref"),
            Some(("memory_refs_slices", "ANNEAL_MODEL_ONLY"))
        );
        assert_eq!(
            reg.resolve_atomic("cast_transmute_and_box_as_raw_ptr"),
            Some(("unsafe_ops", "RUSTC_AND_MIRI"))
        );
        assert_eq!(reg.resolve_atomic(COMPOSITE_PARENTS[0]), None);
        assert!(TaxonomyRegistry::from_json_str("{}").is_err());

        let mut dup = reg.clone();
        dup.constructs.truncate(2);
        dup.constructs[1].id = dup.constructs[0].id.clone();
        dup.total_constructs = 2;
        assert!(TaxonomyRegistry::from_json_str(&serde_json::to_string(&dup).unwrap()).is_err());
    }

    #[test]
    fn macro_line_partition_and_shared_line_fail_closed() {
        let mut ok = mk(1, "demo::ok", &[10]);
        ok.callsite_lines = BTreeSet::from([("src/lib.rs".into(), 9), ("src/lib.rs".into(), 10)]);
        let mut bad = mk(2, "demo::bad", &[11]);
        bad.direct_blockers.insert("cast_transmute_and_box_as_raw_ptr".into());
        bad.callsite_lines = ok.callsite_lines.clone();
        let mut tmpl = mk(3, "demo::tmpl", &[]);
        tmpl.is_macro_generated = true;
        tmpl.callsite_lines.insert(("src/lib.rs".into(), 20));
        let rep = run(&[ok, bad, tmpl], None, 0);
        assert_eq!((rep.scanned_loc, rep.transitive_admitted_loc), (3, 2));

        let mut blk = mk(5, "demo::b", &[11]);
        blk.direct_blockers.insert("ty_floats".into());
        let shared = run(&[mk(4, "demo::clean", &[11]), blk], None, 0);
        assert_eq!(
            (shared.scanned_loc, shared.direct_admitted_loc, shared.transitive_admitted_loc),
            (1, 0, 0)
        );
    }

    #[test]
    fn closure_and_site_classification_fail_closed() {
        let reg = TaxonomyRegistry::checked_in().expect("taxonomy JSON");
        let mut helper = mk(1, "demo::helper", &[1]);
        helper.is_unsafe_fn = true;
        helper.unsafe_ops.push(RawUnsafeOp {
            op_class_id: UnsafeOpClass::RawPtrDeref,
            construct_id: "term_call_core_scalar_cmp_mem_option".into(),
            origin: MacroOrigin::DirectSource,
        });
        let (mut self_rec, mut caller) =
            (mk(3, "demo::self_rec", &[3]), mk(2, "demo::caller", &[2]));
        self_rec.is_unsafe_fn = true;
        self_rec.callees.insert(3);
        self_rec.unsafe_ops.push(RawUnsafeOp {
            op_class_id: UnsafeOpClass::FfiExternUnsafeFn,
            construct_id: "term_call_intra_unsafe_fn_callee".into(),
            origin: MacroOrigin::DirectSource,
        });
        caller.callees.insert(1);
        caller.unsafe_ops.push(RawUnsafeOp {
            op_class_id: UnsafeOpClass::FfiExternUnsafeFn,
            construct_id: "term_call_intra_unsafe_fn_callee".into(),
            origin: MacroOrigin::DirectSource,
        });

        let ok = run(&[helper.clone(), caller.clone(), self_rec], Some(&reg), 0);
        assert_eq!((ok.taxonomy_version.as_str(), ok.transitive_admitted_loc), ("1.0.0", 3));
        let c = fget(&ok, "demo::caller");
        assert!(c.transitive_admissible);
        assert_eq!(c.unsafe_ops[0].modeled_or_assumed, UnsafeSupportKind::AssumedContract);
        assert_eq!(c.unsafe_ops[0].oracle_coverage, "ANNEAL_MODEL_ONLY");
        assert!(fget(&ok, "demo::self_rec").transitive_admissible);
        let h = fget(&ok, "demo::helper");
        assert!(h.transitive_admissible);
        assert_eq!(h.unsafe_ops[0].modeled_or_assumed, UnsafeSupportKind::Modeled);
        assert_eq!(h.unsafe_ops[1].modeled_or_assumed, UnsafeSupportKind::AssumedContract);
        assert_eq!(h.unsafe_ops[1].oracle_coverage, "ANNEAL_MODEL_ONLY");

        let mut blocked_helper = mk(4, "demo::blocked_helper", &[4]);
        blocked_helper.is_unsafe_fn = true;
        blocked_helper.direct_blockers.insert("term_inline_asm".into());
        let mut blocked_caller = mk(5, "demo::blocked_caller", &[5]);
        blocked_caller.callees.insert(4);
        let blk_rep = run(&[blocked_helper, blocked_caller], Some(&reg), 0);
        assert!(!fget(&blk_rep, "demo::blocked_caller").transitive_admissible);
        assert!(
            fget(&blk_rep, "demo::blocked_caller")
                .transitive_blockers
                .iter()
                .any(|b| b == "term_inline_asm")
        );

        let unres = classify_unsafe_site(
            &RawUnsafeOp {
                op_class_id: UnsafeOpClass::InlineAsm,
                construct_id: "term_inline_asm".into(),
                origin: MacroOrigin::DirectSource,
            },
            true,
            None,
        );
        assert_eq!(
            (unres.modeled_or_assumed, unres.oracle_coverage.as_str()),
            (UnsafeSupportKind::Unsupported, "UNRESOLVED")
        );

        let mut miss = mk(10, "demo::miss", &[10]);
        miss.callees.insert(99);
        let miss_rep = run(&[miss], Some(&reg), 0);
        assert!(
            fget(&miss_rep, "demo::miss")
                .transitive_blockers
                .iter()
                .any(|b| b == "term_call_intra_unresolved_callee")
        );

        let dup =
            run(&[helper.clone(), mk(1, "demo::dup_safe", &[20]), caller.clone()], Some(&reg), 0);
        assert_eq!(dup.transitive_admitted_loc, 0);
        assert!(
            fget(&dup, "demo::caller")
                .transitive_blockers
                .iter()
                .any(|b| b == "duplicate_def_index")
        );
        assert!(
            fget(&dup, "demo::dup_safe")
                .transitive_blockers
                .iter()
                .any(|b| b == "duplicate_def_index")
        );

        let bad_exit = run(&[helper, caller], Some(&reg), 101);
        assert!(bad_exit.post_write_compiler_error && bad_exit.transitive_admitted_loc == 0);
        assert_eq!(
            fget(&bad_exit, "demo::helper").unsafe_ops[0].modeled_or_assumed,
            UnsafeSupportKind::Unsupported
        );
    }
}
