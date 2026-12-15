// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Contract and Pareto integration tests for `anneal_corpus_scan`.

use std::collections::BTreeSet;

use anneal_corpus_scan::{
    COMPOSITE_PARENTS, CrateScanReport, MAX_GREEDY_STEPS, MacroOrigin, ParetoReport,
    RawFunctionInput, RawUnsafeOp, SYNTHETIC_BLOCKER_IDS, ScanMetadata, TaxonomyRegistry,
    UnsafeOpClass, UnsafeSupportKind, classify_unsafe_site, compute_line_dedup_pareto,
    finalize_crate_report,
};

fn raw_fn(
    def_index: u32,
    def_path: &str,
    lines: &[u32],
    blockers: &[&str],
    callees: &[u32],
) -> RawFunctionInput {
    RawFunctionInput {
        def_index,
        def_path: def_path.to_string(),
        direct_blockers: blockers.iter().map(|s| (*s).to_string()).collect(),
        local_arg_lines: lines.iter().map(|&l| ("src/lib.rs".to_string(), l)).collect(),
        callees: callees.iter().copied().collect(),
        ..Default::default()
    }
}

#[test]
fn taxonomy_and_unsafe_classifier_constants_stay_in_lockstep() {
    let reg = TaxonomyRegistry::checked_in().expect("checked-in taxonomy JSON must parse");
    let ids: BTreeSet<&str> = reg.constructs.iter().map(|c| c.id.as_str()).collect();
    let sub_ids: BTreeSet<&str> = reg
        .constructs
        .iter()
        .flat_map(|c| c.atomic_subcodes.iter().map(|s| s.sub_id.as_str()))
        .collect();
    let all_tax: BTreeSet<&str> = ids.union(&sub_ids).copied().collect();

    let expected_composites: BTreeSet<&str> = reg
        .constructs
        .iter()
        .filter(|c| !c.atomic_subcodes.is_empty())
        .map(|c| c.id.as_str())
        .collect();
    let actual_composites: BTreeSet<&str> = COMPOSITE_PARENTS.iter().copied().collect();
    assert_eq!(actual_composites, expected_composites);

    for sub_id in &sub_ids {
        assert!(reg.resolve_atomic(sub_id).is_some(), "unresolved subcode {sub_id}");
    }
    for comp in COMPOSITE_PARENTS {
        assert_eq!(reg.resolve_atomic(comp), None, "composite {comp} resolved");
    }

    // Exercise every synthetic failure path and check emitted IDs match.
    let sm = |n: &str, rc: i32, tv: &str| ScanMetadata {
        crate_name: n.into(),
        rustc_exit_code: rc,
        taxonomy_version: tv.into(),
        ..Default::default()
    };
    let syn_reports = [
        finalize_crate_report(sm("e", 1, ""), &[raw_fn(0, "e::a", &[1], &[], &[])], Some(&reg)),
        finalize_crate_report(sm("u", 0, ""), &[raw_fn(0, "u::a", &[1], &[], &[99])], Some(&reg)),
        finalize_crate_report(
            sm("d", 0, ""),
            &[raw_fn(0, "d::a", &[1], &[], &[]), raw_fn(0, "d::b", &[2], &[], &[])],
            Some(&reg),
        ),
        finalize_crate_report(
            sm("v", 0, "9.9.9"),
            &[raw_fn(0, "v::a", &[1], &[], &[])],
            Some(&reg),
        ),
    ];
    let mut emitted_non_tax: BTreeSet<String> = BTreeSet::new();
    for r in &syn_reports {
        for b in r
            .unit_level_blockers
            .iter()
            .chain(r.functions.iter().flat_map(|f| f.transitive_blockers.iter()))
        {
            if !all_tax.contains(b.as_str()) {
                emitted_non_tax.insert(b.clone());
            }
        }
    }
    let const_syn: BTreeSet<String> = SYNTHETIC_BLOCKER_IDS.iter().map(|s| (*s).into()).collect();
    assert_eq!(emitted_non_tax, const_syn);
    for syn in &const_syn {
        assert!(!all_tax.contains(syn.as_str()), "synthetic blocker {syn} collides");
    }

    // Bidirectional exhaustive check across all taxonomy IDs x 6 classes.
    let expected_modeled: BTreeSet<(UnsafeOpClass, &str)> = BTreeSet::from([
        (UnsafeOpClass::RawPtrDeref, "ty_raw_ptr_single_level"),
        (UnsafeOpClass::RawPtrDeref, "rvalue_raw_ptr_address_of_and_fake_meta"),
        (UnsafeOpClass::RawPtrDeref, "binop_offset"),
        (UnsafeOpClass::RawPtrDeref, "term_call_core_slice_ops"),
        (UnsafeOpClass::RawPtrDeref, "term_call_core_scalar_cmp_mem_option"),
        (UnsafeOpClass::TransmutePtrIntCast, "cast_ptr_to_ptr"),
        (UnsafeOpClass::TransmutePtrIntCast, "cast_pointer_with_exposed_provenance"),
        (UnsafeOpClass::TransmutePtrIntCast, "cast_pointer_expose_provenance"),
    ]);
    use UnsafeOpClass::*;
    let all_classes = [
        RawPtrDeref,
        FfiExternUnsafeFn,
        UnionFieldAccess,
        StaticMutThreadLocal,
        InlineAsm,
        TransmutePtrIntCast,
    ];
    let expected_assumed: BTreeSet<(UnsafeOpClass, &str)> = BTreeSet::from([
        (UnsafeOpClass::FfiExternUnsafeFn, "item_unsafe_fn_entry"),
        (UnsafeOpClass::FfiExternUnsafeFn, "term_call_intra_unsafe_fn_callee"),
    ]);
    let (mut visited_modeled, mut visited_assumed) = (BTreeSet::new(), BTreeSet::new());
    for &id in &all_tax {
        for class in all_classes {
            let raw = RawUnsafeOp {
                op_class_id: class,
                construct_id: id.to_string(),
                origin: MacroOrigin::DirectSource,
            };
            let site_admitted = classify_unsafe_site(&raw, true, Some(&reg));
            let expected = if expected_modeled.contains(&(class, id)) {
                let c = reg.constructs.iter().find(|c| c.id == id).unwrap();
                assert!(c.admissible_for_coverage, "{id} must be admissible");
                visited_modeled.insert((class, id));
                UnsafeSupportKind::Modeled
            } else if expected_assumed.contains(&(class, id)) {
                let c = reg.constructs.iter().find(|c| c.id == id).unwrap();
                assert!(c.admissible_for_coverage, "{id} must be admissible");
                visited_assumed.insert((class, id));
                UnsafeSupportKind::AssumedContract
            } else {
                UnsafeSupportKind::Unsupported
            };
            assert_eq!(site_admitted.modeled_or_assumed, expected, "pair ({class:?}, {id})");
            assert_eq!(
                classify_unsafe_site(&raw, false, Some(&reg)).modeled_or_assumed,
                UnsafeSupportKind::Unsupported
            );
        }
    }
    assert_eq!(visited_modeled, expected_modeled);
    assert_eq!(visited_assumed, expected_assumed);
}

#[test]
fn crate_vs_unit_scope_version_mismatch_and_json_roundtrip() {
    let reg = TaxonomyRegistry::checked_in().unwrap();
    let fns = [
        raw_fn(0, "crate::clean", &[10, 11], &[], &[]),
        raw_fn(1, "crate::bad_local", &[20], &["ty_floats"], &[]),
    ];

    // `crate_level_blockers` stays metadata and never blocks clean units.
    let mut crate_only = ScanMetadata { crate_name: "demo".to_string(), ..Default::default() };
    crate_only.crate_level_blockers.insert("ty_union".to_string());
    let rep_crate_meta = finalize_crate_report(crate_only, &fns, Some(&reg));
    assert_eq!(rep_crate_meta.taxonomy_version, reg.taxonomy_version);
    assert_eq!(rep_crate_meta.crate_level_blockers, vec!["ty_union"]);
    assert_eq!(rep_crate_meta.direct_admitted_loc, 2);
    assert_eq!(rep_crate_meta.transitive_admitted_loc, 2);
    assert_eq!(rep_crate_meta.functions[0].def_path, "crate::bad_local");
    assert!(!rep_crate_meta.functions[0].direct_admissible);
    assert!(rep_crate_meta.functions[1].transitive_admissible);

    // `unit_level_blockers` blocks transitive admissibility, not direct.
    let mut unit_meta = ScanMetadata { crate_name: "demo".to_string(), ..Default::default() };
    unit_meta.unit_level_blockers.insert("crate_gate_native_libs".to_string());
    let rep_unit = finalize_crate_report(unit_meta, &fns, Some(&reg));
    assert_eq!(rep_unit.direct_admitted_loc, 2);
    assert_eq!(rep_unit.transitive_admitted_loc, 0);
    assert!(rep_unit.functions[1].direct_admissible);
    assert!(!rep_unit.functions[1].transitive_admissible);

    // Explicit non-empty taxonomy_version mismatch fails closed.
    let mismatch_meta = ScanMetadata {
        crate_name: "demo".to_string(),
        taxonomy_version: "9.9.9".to_string(),
        ..Default::default()
    };
    let rep_mismatch = finalize_crate_report(mismatch_meta, &fns, Some(&reg));
    assert!(rep_mismatch.unit_level_blockers.contains(&"taxonomy_version_mismatch".to_string()));
    assert_eq!(rep_mismatch.transitive_admitted_loc, 0);

    let encoded = serde_json::to_string(&rep_mismatch).unwrap();
    let decoded: CrateScanReport = serde_json::from_str(&encoded).unwrap();
    assert_eq!(decoded, rep_mismatch);
}

#[test]
fn pareto_dedup_synthetic_filtering_exact_credit_and_tiebreaks() {
    let empty = compute_line_dedup_pareto(&[]);
    assert_eq!(empty.total_blocked_loc, 0);
    assert_eq!(empty.synthetic_only_blocked_loc, 0);
    assert!(!empty.greedy_truncated);
    assert!(empty.entries.is_empty());

    // Failed compilation only emits synthetic blockers, excluded from ranking.
    let failed = finalize_crate_report(
        ScanMetadata { crate_name: "broken".into(), rustc_exit_code: 1, ..Default::default() },
        &[raw_fn(0, "broken::f", &[1, 2], &[], &[])],
        None,
    );

    // Exact rational credit: `S` sits in six 6-blocker sets vs `U` in two
    // 2-blocker sets; both tie at 1.0 with sole = 0. `Z` (sole 2, occ 2) beats
    // `V` (sole 1, occ 3, lexicographically earlier) via `sole_blocker_loc`.
    let mut r1_fns = vec![
        raw_fn(10, "k::z", &[10, 11], &["Z"], &[]),
        raw_fn(11, "k::v_s", &[12], &["V"], &[]),
        raw_fn(12, "k::v1", &[13], &["V", "V1"], &[]),
        raw_fn(13, "k::v2", &[14], &["V", "V2"], &[]),
        raw_fn(14, "k::u1", &[15], &["U", "W1"], &[]),
        raw_fn(15, "k::u2", &[16], &["U", "W2"], &[]),
        raw_fn(16, "k::shared_a", &[50], &["L0"], &[]),
        raw_fn(17, "k::shared_b", &[50], &["L1"], &[]),
    ];
    let s_fillers: [[String; 6]; 6] = core::array::from_fn(|i| {
        [
            "S".into(),
            format!("Z{i}a"),
            format!("Z{i}b"),
            format!("Z{i}c"),
            format!("Z{i}d"),
            format!("Z{i}e"),
        ]
    });
    for (i, set) in s_fillers.iter().enumerate() {
        let refs: Vec<&str> = set.iter().map(String::as_str).collect();
        r1_fns.push(raw_fn(i as u32, &format!("k::s{i}"), &[(i + 1) as u32], &refs, &[]));
    }
    let r1 = finalize_crate_report(
        ScanMetadata { crate_name: "k".into(), ..Default::default() },
        &r1_fns,
        None,
    );
    // Subset-sum gain puts `{D,E,F}` (gain 4 = 2 + subset `{D,E}` 2, eff 4/3)
    // ahead of `{B,C}` (eff 2/2 = 1.0) and `{D,E}` (eff 2/2 = 1.0).
    let r2 = finalize_crate_report(
        ScanMetadata { crate_name: "other".into(), ..Default::default() },
        &[
            raw_fn(0, "other::q", &[20], &["Q1", "Q2"], &[]),
            raw_fn(1, "other::p", &[21], &["P1", "P2"], &[]),
            raw_fn(2, "other::bc", &[60, 61], &["B", "C"], &[]),
            raw_fn(3, "other::def", &[70, 71], &["D", "E", "F"], &[]),
            raw_fn(5, "other::de", &[72, 73], &["D", "E"], &[]),
            raw_fn(4, "other::big", &[30], &["M1", "M2", "M3", "M4", "M5"], &[]),
        ],
        None,
    );

    let pareto = compute_line_dedup_pareto(&[failed, r1, r2]);
    assert_eq!(pareto.synthetic_only_blocked_loc, 2);
    assert_eq!(pareto.total_blocked_loc, 23);
    assert!(!pareto.greedy_truncated);
    let top_entries: Vec<_> = pareto.entries[..9]
        .iter()
        .map(|e| (e.construct_id.as_str(), e.sole_blocker_loc, e.occurrence_loc))
        .collect();
    let want_entries = [
        ("Z", 2, 2),
        ("V", 1, 3),
        ("D", 0, 4),
        ("E", 0, 4),
        ("B", 0, 2),
        ("C", 0, 2),
        ("S", 0, 6),
        ("U", 0, 2),
        ("F", 0, 2),
    ];
    assert_eq!(top_entries, want_entries);
    assert!(pareto.entries[6].equal_split_credit_loc < 1.0);
    let got_seq: Vec<_> = pareto
        .greedy_sequence
        .iter()
        .map(|s| (s.rank, s.is_bundle, s.construct_ids.join("+"), s.exact_unlock_loc))
        .collect();
    let mut want_seq: Vec<(usize, bool, String, usize)> = [
        (1, false, "Z", 2),
        (2, false, "V", 1),
        (3, false, "V1", 1),
        (4, false, "V2", 1),
        (5, true, "D+E+F", 4),
        (6, true, "B+C", 2),
        (7, true, "L0+L1", 1),
        (8, true, "P1+P2", 1),
        (9, true, "Q1+Q2", 1),
        (10, true, "U+W1", 1),
        (11, false, "W2", 1),
        (12, true, "M1+M2+M3+M4+M5", 1),
        (13, true, "S+Z0a+Z0b+Z0c+Z0d+Z0e", 1),
    ]
    .into_iter()
    .map(|(r, b, s, u)| (r, b, s.into(), u))
    .collect();
    for (i, z) in s_fillers[1..].iter().enumerate() {
        want_seq.push((14 + i, true, z[1..].join("+"), 1));
    }
    assert_eq!(got_seq, want_seq);
    let top_bundles: Vec<_> = pareto
        .actionable_bundles
        .iter()
        .map(|b| (b.construct_ids.join("+"), b.exact_unlock_loc))
        .collect();
    let want_bundles: Vec<(String, usize)> = [
        ("D+E+F", 4),
        ("B+C", 2),
        ("D+E", 2),
        ("V+V1", 2),
        ("V+V2", 2),
        ("L0+L1", 1),
        ("P1+P2", 1),
        ("Q1+Q2", 1),
        ("U+W1", 1),
        ("U+W2", 1),
    ]
    .into_iter()
    .map(|(s, u)| (s.into(), u))
    .collect();
    assert_eq!(top_bundles, want_bundles);

    // Order-independent overlap: synthetic-only fn and real-blocked fn sharing
    // a physical line must land in `total_blocked_loc` (never synthetic_only).
    // `finalize_crate_report` sorts by `def_path`, so test both orders.
    for (cname, clean_path) in [("ov1", "ov::a_clean"), ("ov2", "ov::z_clean")] {
        let rep = finalize_crate_report(
            ScanMetadata { crate_name: cname.into(), rustc_exit_code: 1, ..Default::default() },
            &[
                raw_fn(0, clean_path, &[1], &[], &[]),
                raw_fn(1, "ov::real", &[1], &["ty_floats"], &[]),
            ],
            None,
        );
        let ov_p = compute_line_dedup_pareto(&[rep]);
        assert_eq!((ov_p.total_blocked_loc, ov_p.synthetic_only_blocked_loc), (1, 0));
        assert_eq!((ov_p.entries.len(), ov_p.entries[0].construct_id.as_str()), (1, "ty_floats"));
    }

    let p_back: ParetoReport =
        serde_json::from_str(&serde_json::to_string(&pareto).unwrap()).unwrap();
    assert_eq!(
        (p_back.total_blocked_loc, p_back.synthetic_only_blocked_loc, p_back.greedy_truncated),
        (pareto.total_blocked_loc, pareto.synthetic_only_blocked_loc, pareto.greedy_truncated),
    );
    assert_eq!(p_back.greedy_sequence, pareto.greedy_sequence);
    assert_eq!(p_back.entries.len(), pareto.entries.len());
    for (a, b) in p_back.entries.iter().zip(&pareto.entries) {
        assert_eq!(
            (&a.construct_id, a.sole_blocker_loc, a.occurrence_loc),
            (&b.construct_id, b.sole_blocker_loc, b.occurrence_loc),
        );
        assert!((a.equal_split_credit_loc - b.equal_split_credit_loc).abs() < 1e-12);
    }
    assert_eq!(p_back.actionable_bundles.len(), pareto.actionable_bundles.len());
    for (a, b) in p_back.actionable_bundles.iter().zip(&pareto.actionable_bundles) {
        assert_eq!((&a.construct_ids, a.exact_unlock_loc), (&b.construct_ids, b.exact_unlock_loc));
        assert!((a.unlock_per_construct_loc - b.unlock_per_construct_loc).abs() < 1e-12);
    }

    // More than MAX_GREEDY_STEPS singletons sets `greedy_truncated`.
    let many_fns: Vec<RawFunctionInput> = (0..(MAX_GREEDY_STEPS + 2))
        .map(|i| {
            raw_fn(i as u32, &format!("m::f{i}"), &[(i + 1) as u32], &[&format!("B{i:02}")], &[])
        })
        .collect();
    let rep_many = finalize_crate_report(
        ScanMetadata { crate_name: "m".into(), ..Default::default() },
        &many_fns,
        None,
    );
    let trunc = compute_line_dedup_pareto(&[rep_many]);
    assert!(trunc.greedy_truncated && trunc.greedy_sequence.len() == MAX_GREEDY_STEPS);
}
