// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sysroot core contracts, numeric methods, PartialEq/PartialOrd forwarding,
//! Try/?, and call boundaries.

use serde_json::Value;

use crate::common::*;

#[test]
fn unsupported_calls_fail_closed() {
    let bad_call_cases: &[(&str, &[u8], &str)] = &[
        (
            "indirect_extern_c_unwind_fn_ptr_call",
            b"pub fn selected(f: extern \"C-unwind\" fn(u16) -> u16, x: u16) -> u16 { f(x) }\n",
            "fn-pointer ABI",
        ),
        (
            "external_non_whitelisted_core_call",
            b"pub fn selected(x: u16) -> u32 { x.leading_ones() }\n",
            "unsupported core call",
        ),
        (
            "track_caller_intra_crate_callee_calling_location",
            b"#[track_caller] fn helper(x: u16) -> u16 {\n\
                  let _ = core::panic::Location::caller();\n\
                  x\n\
              }\n\
              pub fn selected(x: u16) -> u16 { helper(x) }\n",
            "Location",
        ),
        (
            "transitive_unsupported_helper",
            b"fn bad_helper(a: f32) -> f32 { a + 1.0 }\n\
              pub fn selected(a: u32) -> u32 { let _ = bad_helper(1.0); a }\n",
            "unsupported",
        ),
    ];
    for (name, source, expected) in bad_call_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn each_sysroot_num_method_captures_its_own_kind() {
    // Each `core::num` method maps to exactly one `SysrootNumKind`; a swapped
    // entry would otherwise still emit some valid kind.
    let kinds = [
        ("unchecked_add", "uncheckedAdd"),
        ("unchecked_sub", "uncheckedSub"),
        ("unchecked_mul", "uncheckedMul"),
        ("wrapping_add", "wrappingAdd"),
        ("wrapping_sub", "wrappingSub"),
        ("wrapping_mul", "wrappingMul"),
    ];
    for (method, kind) in kinds {
        let source = format!(
            "pub unsafe fn selected(a: u16, b: u16) -> u16 {{\n\
                 #[allow(unused_unsafe)]\n\
                 unsafe {{ a.{method}(b) }}\n\
             }}\n"
        );
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert!(output.status.success(), "{method}: {output:?}");
        let subject = fixture.lean_source();
        for (_, other) in kinds {
            let needle = format!("Trusted.MirAst.SysrootNumKind.{other} ");
            assert_eq!(
                subject.contains(&needle),
                other == kind,
                "{method} must capture only `{kind}`:\n{subject}"
            );
        }
    }
}

#[test]
fn profile_v1_calls_and_profile_v2_core_calls_stay_disjoint() {
    // `usize::unchecked_sub` is in the Profile v2 `CoreCallOp` table, so it
    // lowers to `coreCall` rather than the Profile v1 `sysrootCall` path.
    let core_call = Capture::new(
        b"pub unsafe fn selected(a: usize, b: usize) -> usize {\n\
              unsafe { a.unchecked_sub(b) }\n\
          }\n",
    );
    let output = core_call.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let subject = core_call.lean_source();
    assert!(
        subject.contains("Trusted.MirAst.TerminatorKind.coreCall")
            && subject.contains("Trusted.MirAst.CoreCallOp.usizeUncheckedSub")
            && !subject.contains("Trusted.MirAst.TerminatorKind.sysrootCall"),
        "{subject}"
    );

    // Primitive division-by-zero `Assert` stays on Profile v1, so intra-crate
    // calls to `helper` remain admitted in Profile v1.
    let v1_div_call = Capture::new(
        b"fn helper(a: u32, b: u32) -> u32 { a / b }\n\
          pub fn selected(a: u32, b: u32) -> u32 { helper(a, b) }\n",
    );
    let v1_div_call_out = v1_div_call.selected_command().output().unwrap();
    assert!(v1_div_call_out.status.success(), "{v1_div_call_out:?}");
    assert_eq!(v1_div_call.manifest()["program"]["mir_profile_version"], 1);

    // Lowering `assert!` to `CoreCallOp.panicAbort` under `--panic=abort` makes
    // `helper` a Profile v2 body. Intra-crate calls are admitted in both
    // profiles, so the whole program is captured as Profile v2.
    let v2_call = Capture::new(
        b"fn helper(a: u32, b: u32) -> u32 { assert!(b != 0); a / b }\n\
          pub fn selected(a: u32, b: u32) -> u32 { helper(a, b) }\n",
    );
    let output = v2_call.selected_command().arg("--panic=abort").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(v2_call.manifest()["program"]["mir_profile_version"], 2);
    assert!(v2_call.lean_source().contains("Trusted.MirAst.TerminatorKind.call\n"));

    // Profile v2 also admits the `core::num` sysroot path, which stays a
    // `sysrootCall` rather than a `coreCall`.
    let mixed = Capture::new(
        b"fn helper(a: u32, b: u32) -> u32 { assert!(b != 0); a / b }\n\
          pub fn selected(a: u32, b: u32) -> u32 { helper(a, b).wrapping_add(1) }\n",
    );
    let output = mixed.selected_command().arg("--panic=abort").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(mixed.manifest()["program"]["mir_profile_version"], 2);
    let mixed_lean = mixed.lean_source();
    assert!(
        mixed_lean.contains("Trusted.MirAst.TerminatorKind.sysrootCall")
            && mixed_lean.contains("Trusted.MirAst.SysrootNumKind.wrappingAdd"),
        "{mixed_lean}"
    );
}

#[test]
fn core_num_calls_beside_a_profile_v2_trigger_capture_under_profile_v2() {
    // Each case pairs a `core::num` sysroot call with a construct that selects
    // Profile v2, in another body or the same one. Profile v2 admits the
    // sysroot call, so the crate captures under Profile v2.
    // (name, source, extra flags)
    type Case<'a> = (&'a str, &'a [u8], &'a [&'a str]);
    let cases: [Case<'_>; 2] = [
        (
            // `--overflow-checks` gives `helper` an optional `Add` overflow
            // `Assert`, which selects Profile v2 for `caller`'s intra-crate
            // call and `wrapping_add` sysroot call too.
            "overflow_checks",
            b"pub fn helper(x: u32) -> u32 { x + 1 }\n\
              pub fn caller(x: u32) -> u32 { helper(x).wrapping_add(1) }\n",
            &["--overflow-checks"],
        ),
        (
            // Building the `(u64, bool)` return value with a tuple aggregate
            // selects Profile v2 for the body's own `wrapping_sub` call.
            "tuple_return",
            b"pub fn sub_borrow(a: u64, b: u32) -> (u64, bool) {\n\
                  let c = b as u64;\n\
                  (a.wrapping_sub(c), a < c)\n\
              }\n",
            &[],
        ),
    ];
    for (name, source, flags) in cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").args(flags).output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2, "{name}");
    }
}

#[test]
fn ergonomic_clones_and_call_source_use_fail_closed_at_capture() {
    // Even on a pure scalar function, enabling `#![feature(ergonomic_clones)]`
    // activates post-capture `optimize_use_clone` in `rustc_codegen_ssa` and
    // must fail closed during capture.
    let feature_only = Capture::new(
        b"#![feature(ergonomic_clones)]\n\
          #![allow(incomplete_features)]\n\
          pub fn selected(x: u64) -> u64 { x }\n",
    );
    let output = feature_only.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("ergonomic_clones")
            && failure.to_string().contains("optimize_use_clone"),
        "expected explicit ergonomic_clones/optimize_use_clone refusal, got {failure}"
    );
    feature_only.assert_no_capture_artifacts();

    // Concrete `.use` syntax requires `#![feature(ergonomic_clones)]`. Here
    // `Wrapper` is `!Copy`, so `rustc_mir_build` lowers `x.use` to
    // `TerminatorKind::Call { call_source: CallSource::Use, .. }` rather than
    // `Rvalue::Use(Copy)` (`capture::collect`, with `extract::body` in defense
    // in depth, rejects `ergonomic_clones` first with no published capture
    // artifacts, while `extract::tests` directly unit-tests
    // `check_call_source(mir::CallSource::Use)` via
    // `call_source_use_fails_closed_while_other_call_sources_pass_guard`).
    let use_site = Capture::new(
        b"#![feature(ergonomic_clones)]\n\
          #![allow(incomplete_features)]\n\
          use core::clone::UseCloned;\n\
          pub struct Wrapper(pub u32);\n\
          impl Clone for Wrapper {\n\
              fn clone(&self) -> Self { Wrapper(self.0 + 1) }\n\
          }\n\
          impl UseCloned for Wrapper {}\n\
          pub fn selected(x: Wrapper) -> u32 {\n\
              let a = x.use;\n\
              a.0\n\
          }\n",
    );
    let output = use_site.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("ergonomic_clones")
            && failure.to_string().contains("optimize_use_clone"),
        "expected explicit ergonomic_clones/optimize_use_clone refusal on use site, got {failure}"
    );
    use_site.assert_no_capture_artifacts();

    // Even a bodyless crate enabling `#![feature(ergonomic_clones)]` under
    // `--scope=crate` must fail closed before reaching per-body extraction.
    let bodyless_crate = Capture::new(
        b"#![feature(ergonomic_clones)]\n\
          #![allow(incomplete_features)]\n\
          pub struct Empty;\n",
    );
    let output = bodyless_crate.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("ergonomic_clones")
            && failure.to_string().contains("optimize_use_clone"),
        "expected explicit ergonomic_clones/optimize_use_clone refusal on bodyless crate, got {failure}"
    );
    bodyless_crate.assert_no_capture_artifacts();
}

#[test]
fn captures_core_contracts_range_scalar_slice_mem_and_option() {
    let src = b"\
        pub fn slice_ranges<'a>(s: &'a [u8], a: usize, b: usize) -> (&'a [u8], &'a [u8]) {\n\
            (&s[a..b], &s[a..])\n\
        }\n\
        pub fn slice_range_mut<'a>(s: &'a mut [u8], a: usize, b: usize) -> &'a mut [u8] {\n\
            &mut s[a..b]\n\
        }\n\
        pub fn scalar_contracts(a: u64, b: u64, s: u32, x: usize, y: usize) -> (bool, usize, u64, u32, (u64, bool)) {\n\
            let m = a.is_multiple_of(b) && x.is_multiple_of(8) && (s.is_multiple_of(2));\n\
            let sat = x.saturating_add(y);\n\
            let mn = core::cmp::min(x, y);\n\
            let w = a.wrapping_shl(s) ^ a.wrapping_shr(s);\n\
            let lz = a.leading_zeros();\n\
            let (_, ov) = a.overflowing_sub(b);\n\
            let (sum, c) = a.overflowing_add(b);\n\
            (m, sat ^ mn, w ^ sum, lz, (sum, ov ^ c))\n\
        }\n\
        pub fn checked_and_option(a: usize, b: usize, mut opt: Option<u64>, p: &mut u64) -> (bool, usize, u64) {\n\
            let c1 = a.checked_add(b);\n\
            let c2 = a.checked_mul(2);\n\
            let c3 = a.checked_sub(1);\n\
            let v1 = match c1 { Some(x) => x, None => 0 };\n\
            let v2 = match c2 { Some(y) => y, None => 0 };\n\
            let v3 = match c3 { Some(z) => z, None => 0 };\n\
            let v = v1 ^ v2 ^ v3;\n\
            let was_some = opt.is_some();\n\
            let not_some = opt.is_none();\n\
            let taken = opt.take();\n\
            let old = core::mem::replace(p, 99);\n\
            let made = if was_some && !not_some { Some(old) } else { None };\n\
            let out = match made {\n\
                Some(x) => taken.unwrap() ^ x,\n\
                None => old,\n\
            };\n\
            (was_some, v, out)\n\
        }\n\
        pub fn slice_helpers<'a>(s: &'a [u8], mid: usize) -> (bool, (&'a [u8], &'a [u8])) {\n\
            (s.is_empty(), s.split_at(mid))\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "Core contracts capture failed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    for needle in [
        "MirTy.range",
        "MirTy.option",
        "ProjectionElem.downcast",
        "Rvalue.aggregateRange",
        "Rvalue.aggregateOption",
        "CoreCallOp.sliceIndexRange",
        "CoreCallOp.sliceIndexRangeFrom",
        "CoreCallOp.sliceIsEmpty",
        "CoreCallOp.sliceSplitAt",
        "CoreCallOp.numIsMultipleOf",
        "CoreCallOp.numCheckedAdd",
        "CoreCallOp.numCheckedMul",
        "CoreCallOp.numCheckedSub",
        "CoreCallOp.numSaturatingAdd",
        "CoreCallOp.numWrappingShl",
        "CoreCallOp.numWrappingShr",
        "CoreCallOp.numLeadingZeros",
        "CoreCallOp.numOverflowingAdd",
        "CoreCallOp.numOverflowingSub",
        "CoreCallOp.cmpMin",
        "CoreCallOp.memReplace",
        "CoreCallOp.optionIsSome",
        "CoreCallOp.optionIsNone",
        "CoreCallOp.optionTake",
        "CoreCallOp.optionUnwrap",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
}

/// `a == b` and `a != b` on `&A` call `core`'s forwarding
/// `impl PartialEq<&B> for &A`, whose body is `PartialEq::eq(*self, *other)`
/// (likewise `ne`). For a crate-local `A`, capture keeps that call, with its
/// `move` arguments, as a `call_via` (`ref_partial_eq`) naming the method the
/// forwarding body calls: `eq` or an overriding `ne`, or `eq` negated for the
/// provided `ne`. The provided `ne` is also admitted directly on payload enums
/// and self-recursive types, and a derived `eq` is called like a hand-written
/// one.
#[test]
fn profile_v2_captures_reference_partial_eq_forwarded_to_local_impls() {
    let src = b"\
        pub enum Tree { Leaf(u64), Node(u64, Box<Tree>) }\n\
        impl PartialEq for Tree {\n\
            fn eq(&self, other: &Self) -> bool {\n\
                match (self, other) {\n\
                    (Tree::Leaf(a), Tree::Leaf(b)) => *a == *b,\n\
                    (Tree::Node(a, x), Tree::Node(b, y)) => *a == *b && (**x).eq(&**y),\n\
                    _ => false,\n\
                }\n\
            }\n\
        }\n\
        pub struct Overrides(pub u8);\n\
        impl PartialEq for Overrides {\n\
            fn eq(&self, other: &Self) -> bool { self.0 == other.0 }\n\
            fn ne(&self, other: &Self) -> bool { self.0 != other.0 }\n\
        }\n\
        pub fn same(a: &Tree, b: &Tree) -> bool { a == b }\n\
        pub fn differ(a: &Tree, b: &Tree) -> bool { a != b }\n\
        pub fn differ_by_value(a: &Tree, b: &Tree) -> bool { *a != *b }\n\
        pub fn overridden(a: &Overrides, b: &Overrides) -> bool { a != b }\n\
        #[repr(u8)]\n\
        #[derive(Copy, Clone, PartialEq)]\n\
        pub enum Tag { A = 0, B = 1 }\n\
        pub fn same_tag(a: &Tag, b: &Tag) -> bool { a == b }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "reference PartialEq capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|body| body["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"))
    };
    let tree_eq = index_of("rust-path-v1::<Tree as core::cmp::PartialEq>::eq");
    let overrides_ne = index_of("rust-path-v1::<Overrides as core::cmp::PartialEq>::ne");
    let tag_eq = index_of("rust-path-v1::<Tag as core::cmp::PartialEq>::eq");
    // Each caller's single call moves `_3` and `_4`, the `&&A` borrows of its
    // two arguments, as rustc's call does.
    let moved = |local: u64| serde_json::json!({ "kind": "move", "local": local });
    for (caller, negate, callee) in [
        ("rust-path-v1::same", false, tree_eq),
        ("rust-path-v1::differ", true, tree_eq),
        ("rust-path-v1::overridden", false, overrides_ne),
        ("rust-path-v1::same_tag", false, tag_eq),
    ] {
        let body = &bodies[index_of(caller)];
        let calls: Vec<&Value> = body["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|block| &block["terminator"])
            .filter(|t| t["kind"].as_str().is_some_and(|k| k.starts_with("call")))
            .collect();
        assert_eq!(calls.len(), 1, "{caller}: {body}");
        assert_eq!(calls[0]["kind"], "call_via", "{caller}: {body}");
        assert_eq!(
            calls[0]["via"],
            serde_json::json!({ "kind": "ref_partial_eq", "negate": negate }),
            "{caller}: {body}"
        );
        assert_eq!(calls[0]["callee"], callee, "{caller}: {body}");
        assert_eq!(calls[0]["args"], serde_json::json!([moved(3), moved(4)]), "{caller}: {body}");
    }
    // `*a != *b` calls the provided `ne` on the self-recursive `Tree` itself.
    assert!(
        body_terminator_kinds(&manifest, "rust-path-v1::differ_by_value")
            .contains(&"call_ne".into())
    );
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    for needle in [
        "(Trusted.MirAst.TerminatorKind.callVia\n",
        "(Trusted.MirAst.CallVia.refPartialEq false)",
        "(Trusted.MirAst.CallVia.refPartialEq true)",
    ] {
        assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    }

    // A forwarded `#[track_caller]` crate-local `PartialEq::eq` is admitted
    // when its body does not inspect `Location::caller()`.
    let tracked_ok = Capture::new(
        b"pub struct A(pub u8);\n\
          impl PartialEq for A {\n\
              #[track_caller]\n\
              fn eq(&self, o: &Self) -> bool { self.0 == o.0 }\n\
          }\n\
          pub fn selected(a: &A, b: &A) -> bool { a == b }\n",
    );
    let tracked_out = tracked_ok.selected_command().output().unwrap();
    assert!(tracked_out.status.success(), "{tracked_out:?}");

    // A comparison against a different crate-local type, and a forwarded
    // `#[track_caller]` method that observes `Location::caller()`, stay
    // refused.
    let refused: &[(&str, &[u8], &str)] = &[
        (
            "cross_type",
            b"pub struct A(pub u8);\n\
              pub struct B(pub u8);\n\
              impl PartialEq<B> for A { fn eq(&self, o: &B) -> bool { self.0 == o.0 } }\n\
              pub fn selected(a: &A, b: &B) -> bool { a == b }\n",
            "PartialEq::eq on &A against &B is unsupported",
        ),
        (
            "track_caller_location",
            b"pub struct A(pub u8);\n\
              impl PartialEq for A {\n\
                  #[track_caller]\n\
                  fn eq(&self, o: &Self) -> bool {\n\
                      let _ = core::panic::Location::caller();\n\
                      self.0 == o.0\n\
                  }\n\
              }\n\
              pub fn selected(a: &A, b: &A) -> bool { a == b }\n",
            "Location",
        ),
    ];
    for (name, source, expected) in refused {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(expected), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// `a < b`, `a <= b`, `a > b`, and `a >= b` on a crate-local `A` whose
/// `PartialOrd` impl provides only `partial_cmp` call `PartialOrd`'s provided
/// `lt`, `le`, `gt`, and `ge`, whose bodies are
/// `self.partial_cmp(other).is_some_and(Ordering::is_*)`. Capture keeps each
/// call, with its `move` arguments, as a `call_via` (`partial_ord`) naming
/// `A::partial_cmp`. A method that the impl overrides stays an ordinary call.
#[test]
fn profile_v2_captures_provided_partial_ord_comparisons() {
    let src = b"\
        use core::cmp::Ordering;\n\
        pub struct K { pub a: u64, pub b: u8 }\n\
        impl PartialEq for K {\n\
            fn eq(&self, o: &K) -> bool { self.a == o.a && self.b == o.b }\n\
        }\n\
        impl PartialOrd for K {\n\
            fn partial_cmp(&self, o: &K) -> Option<Ordering> {\n\
                if self.b != o.b { None }\n\
                else if self.a < o.a { Some(Ordering::Less) }\n\
                else if self.a == o.a { Some(Ordering::Equal) }\n\
                else { Some(Ordering::Greater) }\n\
            }\n\
        }\n\
        pub struct Overrides(pub u8);\n\
        impl PartialEq for Overrides {\n\
            fn eq(&self, o: &Self) -> bool { self.0 == o.0 }\n\
        }\n\
        impl PartialOrd for Overrides {\n\
            fn partial_cmp(&self, o: &Self) -> Option<Ordering> {\n\
                if self.0 < o.0 { Some(Ordering::Less) } else { Some(Ordering::Greater) }\n\
            }\n\
            fn ge(&self, o: &Self) -> bool { self.0 >= o.0 }\n\
        }\n\
        pub struct Pair { pub x: K, pub y: K }\n\
        pub fn lt(a: &K, b: &K) -> bool { *a < *b }\n\
        pub fn le(a: &K, b: &K) -> bool { *a <= *b }\n\
        pub fn gt(a: &K, b: &K) -> bool { *a > *b }\n\
        pub fn ge(a: &K, b: &K) -> bool { *a >= *b }\n\
        pub fn fields_ge(p: &Pair) -> bool { p.x >= p.y }\n\
        pub fn overridden(a: &Overrides, b: &Overrides) -> bool { *a >= *b }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "provided PartialOrd capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let index_of = |identity: &str| {
        bodies
            .iter()
            .position(|body| body["identity"] == identity)
            .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"))
    };
    let k_cmp = index_of("rust-path-v1::<K as core::cmp::PartialOrd>::partial_cmp");
    let overrides_ge = index_of("rust-path-v1::<Overrides as core::cmp::PartialOrd>::ge");
    let calls = |caller: &str| -> Vec<Value> {
        let body = &bodies[index_of(caller)];
        body["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|block| block["terminator"].clone())
            .filter(|t| t["kind"].as_str().is_some_and(|k| k.starts_with("call")))
            .collect()
    };
    for (caller, greater, or_equal) in [
        ("rust-path-v1::lt", false, false),
        ("rust-path-v1::le", false, true),
        ("rust-path-v1::gt", true, false),
        ("rust-path-v1::ge", true, true),
        ("rust-path-v1::fields_ge", true, true),
    ] {
        let calls = calls(caller);
        assert_eq!(calls.len(), 1, "{caller}: {calls:?}");
        assert_eq!(calls[0]["kind"], "call_via", "{caller}: {calls:?}");
        assert_eq!(
            calls[0]["via"],
            serde_json::json!({ "kind": "partial_ord", "greater": greater, "or_equal": or_equal }),
            "{caller}: {calls:?}"
        );
        assert_eq!(calls[0]["callee"], k_cmp, "{caller}: {calls:?}");
    }
    // An overriding `ge` runs as itself.
    let calls = calls("rust-path-v1::overridden");
    assert_eq!(calls.len(), 1, "{calls:?}");
    assert_eq!(calls[0]["kind"], "call", "{calls:?}");
    assert_eq!(calls[0]["callee"], overrides_ge, "{calls:?}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    for needle in [
        "(Trusted.MirAst.CallVia.partialOrd false false)",
        "(Trusted.MirAst.CallVia.partialOrd false true)",
        "(Trusted.MirAst.CallVia.partialOrd true false)",
        "(Trusted.MirAst.CallVia.partialOrd true true)",
    ] {
        assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    }

    // A crate-local `#[track_caller]` `partial_cmp` is admitted when its body
    // does not observe `Location::caller()`.
    let tracked_ord = Capture::new(
        b"use core::cmp::Ordering;\n\
          pub struct A(pub u8);\n\
          impl PartialEq for A { fn eq(&self, o: &A) -> bool { self.0 == o.0 } }\n\
          impl PartialOrd for A {\n\
              #[track_caller]\n\
              fn partial_cmp(&self, o: &A) -> Option<Ordering> { None }\n\
          }\n\
          pub fn selected(a: &A, b: &A) -> bool { *a >= *b }\n",
    );
    let tracked_ord_out = tracked_ord.selected_command().output().unwrap();
    assert!(tracked_ord_out.status.success(), "{tracked_ord_out:?}");

    // Comparing references goes through `core`'s forwarding
    // `impl PartialOrd<&B> for &A`, which is not modeled; a comparison
    // against another type and a `#[track_caller]` `partial_cmp` observing
    // `Location::caller()` are refused.
    let refused: &[(&str, &[u8], &str)] = &[
        (
            "forwarded_refs",
            b"use core::cmp::Ordering;\n\
              pub struct A(pub u8);\n\
              impl PartialEq for A { fn eq(&self, o: &A) -> bool { self.0 == o.0 } }\n\
              impl PartialOrd for A {\n\
                  fn partial_cmp(&self, o: &A) -> Option<Ordering> { self.0.partial_cmp(&o.0) }\n\
              }\n\
              pub fn selected(a: &A, b: &A) -> bool { a >= b }\n",
            "PartialOrd<&B> for &A>::ge",
        ),
        (
            "cross_type",
            b"use core::cmp::Ordering;\n\
              pub struct A(pub u8);\n\
              pub struct B(pub u8);\n\
              impl PartialEq<B> for A { fn eq(&self, o: &B) -> bool { self.0 == o.0 } }\n\
              impl PartialOrd<B> for A {\n\
                  fn partial_cmp(&self, o: &B) -> Option<Ordering> { None }\n\
              }\n\
              pub fn selected(a: &A, b: &B) -> bool { *a >= *b }\n",
            "PartialOrd between",
        ),
        (
            "track_caller_location",
            b"use core::cmp::Ordering;\n\
              pub struct A(pub u8);\n\
              impl PartialEq for A { fn eq(&self, o: &A) -> bool { self.0 == o.0 } }\n\
              impl PartialOrd for A {\n\
                  #[track_caller]\n\
                  fn partial_cmp(&self, o: &A) -> Option<Ordering> {\n\
                      let _ = core::panic::Location::caller();\n\
                      None\n\
                  }\n\
              }\n\
              pub fn selected(a: &A, b: &A) -> bool { *a >= *b }\n",
            "Location",
        ),
    ];
    for (name, source, expected) in refused {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(expected), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// `?` desugars through `ControlFlow<R, T>` and the residuals
/// `Result<Infallible, E>` and `Option<Infallible>`. `rustc` lays a residual
/// out as `Variants::Single { index }` of its one inhabited variant (`Err`,
/// index 1, or `None`, index 0), which capture records as an untagged
/// (`single`) payload enum naming that variant, with `Infallible` as `!`.
/// `ControlFlow` is a sysroot payload enum like `Result`.
#[test]
fn profile_v2_captures_try_residual_and_control_flow_types() {
    let src = br#"
        use core::convert::Infallible;
        use core::ops::ControlFlow;

        #[derive(Clone, Copy)]
        pub enum E { A, B(u8) }

        pub fn err_of(r: Result<Infallible, E>) -> E {
            match r {
                Err(e) => e,
                Ok(x) => match x {},
            }
        }

        pub fn none_of(o: Option<Infallible>) -> bool {
            match o {
                None => true,
                Some(x) => match x {},
            }
        }

        pub fn cont(c: ControlFlow<E, u16>) -> u16 {
            match c {
                ControlFlow::Continue(x) => x,
                ControlFlow::Break(_) => 0,
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let arg_ty = |name: &str| {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        body["local_tys"][1].clone()
    };
    for (name, index) in [("err_of", 1), ("none_of", 0)] {
        let ty = arg_ty(name);
        assert_eq!(ty["kind"], "adt_enum", "{name}: {ty}");
        assert_eq!(ty["layout"]["encoding"]["kind"], "single", "{name}: {ty}");
        assert_eq!(ty["layout"]["tag_valid_start"], index.to_string(), "{name}: {ty}");
        let other = &ty["variants"][1 - index];
        assert_eq!(other["fields"][0]["kind"], "never", "{name}: {ty}");
    }
    let ty = arg_ty("cont");
    assert_eq!(ty["kind"], "adt_enum", "{ty}");
    assert_eq!(ty["variants"].as_array().map(Vec::len), Some(2), "{ty}");
}

/// `?` on `Result` and `Option` lowers to the `CoreCallOp`s for `Try::branch`
/// and `FromResidual::from_residual`. The error is converted with the
/// identity `From` only, so `?` that converts one error type into another is
/// refused.
#[test]
fn profile_v2_captures_question_mark_with_identity_from() {
    let src = br#"
        #[derive(Clone, Copy)]
        pub enum E { A, B(u8) }

        fn get(x: u8) -> Result<u8, E> {
            if x > 3 { Ok(x) } else { Err(E::A) }
        }

        pub fn res(x: u8) -> Result<u8, E> {
            let y = get(x)?;
            Ok(y + 1)
        }

        pub fn opt(x: Option<u8>) -> Option<u8> {
            let y = x?;
            Some(y)
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    for op in ["tryBranchResult", "fromResidualResult", "tryBranchOption", "fromResidualOption"] {
        assert!(lean.contains(&format!("Trusted.MirAst.CoreCallOp.{op} ")), "{op}: {lean}");
    }

    let fixture = Capture::new(b"pub fn f(r: Result<u8, u8>) -> Result<u8, u16> { Ok(r?) }\n");
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert!(failure.to_string().contains("with `From` is unsupported"), "{failure}");
}

#[test]
fn profile_v2_captures_default_ref_int_unit_partial_eq_and_ordering_aggregates() {
    let fixture = Capture::new(
        b"pub fn defaults() -> (u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, bool) {\n\
              (\n\
                  u8::default(), u16::default(), u32::default(), u64::default(),\n\
                  u128::default(), usize::default(), i8::default(), i16::default(),\n\
                  i32::default(), i64::default(), i128::default(), isize::default(),\n\
                  bool::default(),\n\
              )\n\
          }\n\
          pub fn ref_int_eq_ne(a: &u32, b: &u32, c: &i16, d: &i16) -> (bool, bool) {\n\
              (a == b, c != d)\n\
          }\n\
          pub fn unit_eq_ne(a: (), b: ()) -> (bool, bool) {\n\
              (a == b, a != b)\n\
          }\n\
          pub fn make_ordering(x: u8, y: u8) -> core::cmp::Ordering {\n\
              if x < y {\n\
                  core::cmp::Ordering::Less\n\
              } else if x > y {\n\
                  core::cmp::Ordering::Greater\n\
              } else {\n\
                  core::cmp::Ordering::Equal\n\
              }\n\
          }\n",
    );
    let out = fixture.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "Core calls and Ordering aggregates should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.defaultVal (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i8 false)",
        "Trusted.MirAst.CoreCallOp.defaultVal (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.i64 false)",
        "Trusted.MirAst.CoreCallOp.defaultVal (Trusted.MirAst.MirTy.int Trusted.MirAst.IntWidth.isize true)",
        "Trusted.MirAst.CoreCallOp.defaultVal Trusted.MirAst.MirTy.bool",
        "Trusted.MirAst.CoreCallOp.refIntPartialEq Trusted.MirAst.IntWidth.i32 false false",
        "Trusted.MirAst.CoreCallOp.refIntPartialEq Trusted.MirAst.IntWidth.i16 true true",
        "Trusted.MirAst.CoreCallOp.unitPartialEq false",
        "Trusted.MirAst.CoreCallOp.unitPartialEq true",
        "Trusted.MirAst.Rvalue.aggregateOrdering 255",
        "Trusted.MirAst.Rvalue.aggregateOrdering 0",
        "Trusted.MirAst.Rvalue.aggregateOrdering 1",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
}

#[test]
fn profile_v2_refuses_unmodeled_default_partial_eq_nested_refs_and_local_ordering() {
    // A user `Default` impl is an ordinary crate-local call, and a local enum
    // named `Ordering` is a fieldless enum, not `core::cmp::Ordering`: both
    // capture, the latter as `Rvalue.aggregateAdtEnum` at its own `.enum`
    // type rather than as `Rvalue.aggregateOrdering`.
    let captured_cases: &[(&str, &[u8])] = &[
        (
            "user_impl_default",
            b"#[repr(u8)]\n\
              #[derive(Copy, Clone)]\n\
              pub enum Mode { Zero = 0, One = 1 }\n\
              impl Default for Mode { fn default() -> Self { Mode::Zero } }\n\
              pub fn selected() -> Mode { Mode::default() }\n",
        ),
        (
            "local_ordering_lookalike_aggregate",
            b"#[repr(i8)]\n\
              pub enum Ordering { Less = -1, Equal = 0, Greater = 1 }\n\
              pub fn selected() -> Ordering { Ordering::Less }\n",
        ),
    ];
    for (name, source) in captured_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        assert!(lean.contains("Rvalue.aggregateAdtEnum"), "{name}: {lean}");
        assert!(!lean.contains("Rvalue.aggregateOrdering"), "{name}: {lean}");
    }
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "char_default",
            b"pub fn selected() -> char { char::default() }\n",
            "unsupported Default type Char",
        ),
        (
            "ref_bool_partial_eq",
            b"pub fn selected(a: &bool, b: &bool) -> bool { a == b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "ref_unit_partial_eq",
            b"pub fn selected(a: &(), b: &()) -> bool { a == b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "mut_ref_int_partial_eq",
            b"pub fn selected(a: &mut u32, b: &mut u32) -> bool { a == b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "mixed_ref_int_partial_eq",
            b"pub fn selected(a: &u32, b: &mut u32) -> bool { a == b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "nested_ref_signature_param",
            b"pub fn selected(a: &&u32) -> u32 { **a }\n",
            "nested `&&T` reference",
        ),
        (
            "nested_ref_signature_return",
            b"pub fn selected<'a>(a: &'a &'a u32) -> &'a &'a u32 { a }\n",
            "nested `&&T` reference",
        ),
        (
            "option_nested_ref",
            b"pub fn selected(a: &u32) -> bool {\n\
                  let o: Option<&&u32> = Some(&a);\n\
                  o.is_some()\n\
              }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "triple_ref_int",
            b"pub fn selected(a: &u32) -> u32 {\n\
                  let r: &&u32 = &a;\n\
                  let rr: &&&u32 = &r;\n\
                  ***rr\n\
              }\n",
            "outside the Profile v2 type fragment",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn refuses_unsupported_core_scalar_ops() {
    for (name, source, expected_reason) in [
        (
            "size-of-ref-tuple-missing-v2-layout",
            "pub fn selected() -> usize { core::mem::size_of::<(&'static u16, u64)>() }\n",
            "lacks v2 layout",
        ),
        (
            "size-of-range-missing-v2-layout",
            "pub fn selected() -> usize { core::mem::size_of::<core::ops::Range<usize>>() }\n",
            "lacks v2 layout",
        ),
        (
            "size-of-array-of-ref",
            "pub fn selected() -> usize { core::mem::size_of::<[&'static u64; 2]>() }\n",
            "unsupported core::mem::size_of type",
        ),
        (
            "get-unchecked-range-inclusive",
            "pub unsafe fn selected<'a>(s: &'a [u16], start: usize, end: usize) -> &'a [u16] {\n\
                 unsafe { s.get_unchecked(start..=end) }\n\
             }\n",
            // `start..=end` itself captures (`CoreCallOp::RangeInclusiveNew`);
            // `get_unchecked` with a `RangeInclusive` index stays refused.
            "unsupported get_unchecked index type",
        ),
        (
            "get-unchecked-mut-index",
            "pub unsafe fn selected(s: &mut [u16], idx: usize) -> u16 { unsafe { *s.get_unchecked_mut(idx) } }\n",
            "unsupported core/alloc call",
        ),
        (
            "get-unchecked-enum-slice",
            "#[repr(u8)] pub enum Tag { A = 0, B = 1 }\n\
             pub unsafe fn selected<'a>(s: &'a [Tag], start: usize, end: usize) -> &'a [Tag] {\n\
                 unsafe { s.get_unchecked(start..end) }\n\
             }\n",
            "invalid CoreCall SliceGetUncheckedRange",
        ),
        (
            "get-unchecked-mut-range",
            "pub unsafe fn selected<'a>(s: &'a mut [u16], start: usize, end: usize) -> &'a mut [u16] {\n\
                 unsafe { s.get_unchecked_mut(start..end) }\n\
             }\n",
            "unsupported core/alloc call",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let reason = failure["unsupported"][0]["reason"].as_str().unwrap_or_default();
        assert!(
            reason.contains(expected_reason),
            "{name}: expected `{expected_reason}` in reason `{reason}` ({failure})"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_captures_ref_int_ord_cmp_and_derived_order() {
    // Mirrors `zerocopy`'s `<byteorder::Order as core::cmp::Ord>::cmp` and
    // `<byteorder::Order as core::cmp::PartialOrd>::partial_cmp` (where
    // `#[derive(Ord)]` lowers to `<isize as Ord>::cmp` on discriminants), plus
    // direct `<int as core::cmp::Ord>::cmp` across all 12 primitive integer
    // types (`i8..=i128`, `isize`, `u8..=u128`, `usize`).
    let fixture = Capture::new(
        b"use core::cmp::Ordering;\n\
          #[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd)]\n\
          pub enum Order { BigEndian, LittleEndian }\n\
          pub fn ord_i8(a: &i8, b: &i8) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_i16(a: &i16, b: &i16) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_i32(a: &i32, b: &i32) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_i64(a: &i64, b: &i64) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_i128(a: &i128, b: &i128) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_isize(a: &isize, b: &isize) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_u8(a: &u8, b: &u8) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_u16(a: &u16, b: &u16) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_u32(a: &u32, b: &u32) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_u64(a: &u64, b: &u64) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_u128(a: &u128, b: &u128) -> Ordering { core::cmp::Ord::cmp(a, b) }\n\
          pub fn ord_usize(a: &usize, b: &usize) -> Ordering { core::cmp::Ord::cmp(a, b) }\n",
    );
    let out = fixture.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "primitive Ord::cmp and derived Order::cmp/partial_cmp should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i8 true",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i16 true",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i32 true",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i64 true",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i128 true",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.isize true",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i8 false",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i16 false",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i32 false",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i64 false",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.i128 false",
        "Trusted.MirAst.CoreCallOp.refIntOrdCmp Trusted.MirAst.IntWidth.isize false",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
    let cap: Value = serde_json::from_slice(
        &std::fs::read(fixture.output.join("capture.json")).unwrap(),
    )
    .unwrap();
    let bodies = cap["program"]["bodies"].as_array().expect("bodies array");
    let order_cmp = bodies
        .iter()
        .find(|b| {
            let id = b["identity"].as_str().unwrap_or("");
            id.contains("Order") && id.ends_with("::cmp")
        })
        .expect("missing captured <Order as core::cmp::Ord>::cmp body");
    assert!(
        order_cmp["blocks"].as_array().expect("blocks").iter().any(|blk| {
            blk["terminator"]["kind"] == "core_call"
                && blk["terminator"]["op"]["kind"] == "ref_int_ord_cmp"
        }),
        "<Order as Ord>::cmp must call ref_int_ord_cmp: {order_cmp}"
    );
    assert!(
        bodies.iter().any(|b| {
            let id = b["identity"].as_str().unwrap_or("");
            id.contains("Order") && id.ends_with("::partial_cmp")
        }),
        "missing captured <Order as core::cmp::PartialOrd>::partial_cmp body"
    );
}

#[test]
fn profile_v2_refuses_non_int_sysroot_ord_cmp() {
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "char_ord_cmp",
            b"pub fn selected(a: &char, b: &char) -> core::cmp::Ordering {\n\
                  core::cmp::Ord::cmp(a, b)\n\
              }\n",
            "unsupported Ord::cmp types",
        ),
        (
            "bool_ord_cmp",
            b"pub fn selected(a: &bool, b: &bool) -> core::cmp::Ordering {\n\
                  core::cmp::Ord::cmp(a, b)\n\
              }\n",
            "unsupported Ord::cmp types",
        ),
        (
            "unit_ord_cmp",
            b"pub fn selected(a: &(), b: &()) -> core::cmp::Ordering {\n\
                  core::cmp::Ord::cmp(a, b)\n\
              }\n",
            "unsupported Ord::cmp types",
        ),
        (
            "ref_ref_i32_ord_cmp",
            b"pub fn selected(a: &i32, b: &i32) -> core::cmp::Ordering {\n\
                  core::cmp::Ord::cmp(&a, &b)\n\
              }\n",
            "generic or intrinsic Ord::cmp impl",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_captures_num_rotate_left_and_right_all_widths_and_hash_name() {
    // Covers `<int>::{rotate_left, rotate_right}` across all 12 primitive
    // integer widths (including zero shifts, shifts >= bit_width, and negative
    // signed values), plus `zerocopy::util::macro_util::hash_name` which uses
    // `u128::rotate_left(5)`.
    let fixture = Capture::new(
        b"pub fn rot_u8(x: u8, s: u32) -> u8 { x.rotate_left(0).rotate_right(9).rotate_left(s) }\n\
          pub fn rot_u16(x: u16, s: u32) -> u16 { x.rotate_left(s).rotate_right(16) }\n\
          pub fn rot_u32(x: u32, s: u32) -> u32 { x.rotate_left(33).rotate_right(s) }\n\
          pub fn rot_u64(x: u64, s: u32) -> u64 { x.rotate_left(s).rotate_right(64) }\n\
          pub fn rot_u128(x: u128, s: u32) -> u128 { x.rotate_left(5).rotate_right(s) }\n\
          pub fn rot_usize(x: usize, s: u32) -> usize { x.rotate_left(s).rotate_right(129) }\n\
          pub fn rot_i8(x: i8, s: u32) -> i8 { (-7i8 ^ x).rotate_left(s).rotate_right(8) }\n\
          pub fn rot_i16(x: i16, s: u32) -> i16 { (-3i16 ^ x).rotate_left(17).rotate_right(s) }\n\
          pub fn rot_i32(x: i32, s: u32) -> i32 { x.rotate_left(s).rotate_right(0) }\n\
          pub fn rot_i64(x: i64, s: u32) -> i64 { (-1i64 ^ x).rotate_left(65).rotate_right(s) }\n\
          pub fn rot_i128(x: i128, s: u32) -> i128 { x.rotate_left(s).rotate_right(128) }\n\
          pub fn rot_isize(x: isize, s: u32) -> isize { (-5isize ^ x).rotate_left(s).rotate_right(3) }\n\
          pub const fn hash_name(name: &str) -> i128 {\n\
              let name = name.as_bytes();\n\
              if name.len() <= core::mem::size_of::<u128>() {\n\
                  let mut bytes = [0u8; 16];\n\
                  let mut i = 0;\n\
                  while i < name.len() {\n\
                      bytes[i] = name[i];\n\
                      i += 1;\n\
                  }\n\
                  return i128::from_ne_bytes(bytes);\n\
              }\n\
              let mut hash = 0u128;\n\
              let mut i = 0;\n\
              while i < name.len() {\n\
                  const K: u128 = 0x517cc1b727220a95517cc1b727220a95;\n\
                  hash = (hash.rotate_left(5) ^ (name[i] as u128)).wrapping_mul(K);\n\
                  i += 1;\n\
              }\n\
              i128::from_ne_bytes(hash.to_ne_bytes())\n\
          }\n",
    );
    let out = fixture.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "primitive rotate_left/rotate_right and hash_name should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for op in ["numRotateLeft", "numRotateRight"] {
        for width in ["i8", "i16", "i32", "i64", "i128", "isize"] {
            for signed in ["false", "true"] {
                let needle = format!(
                    "Trusted.MirAst.CoreCallOp.{op} Trusted.MirAst.IntWidth.{width} {signed}"
                );
                assert!(lean.contains(&needle), "missing {needle:?} in:\n{lean}");
            }
        }
    }
    let cap: Value = serde_json::from_slice(
        &std::fs::read(fixture.output.join("capture.json")).unwrap(),
    )
    .unwrap();
    let bodies = cap["program"]["bodies"].as_array().expect("bodies array");
    let hash_name = bodies
        .iter()
        .find(|b| b["identity"].as_str().unwrap_or("").ends_with("::hash_name"))
        .expect("missing captured hash_name body");
    assert!(
        hash_name["blocks"].as_array().expect("blocks").iter().any(|blk| {
            blk["terminator"]["kind"] == "core_call"
                && blk["terminator"]["op"]["kind"] == "num_rotate_left"
        }),
        "hash_name must call num_rotate_left: {hash_name}"
    );
}

#[test]
fn profile_v2_captures_num_saturating_endian_and_bit_ops_all_widths() {
    // Covers `<int>::saturating_{add, sub, mul}`, `swap_bytes`,
    // `reverse_bits`, `count_zeros`, and `{to, from}_{le, be}` across all 12
    // primitive integer types (`u8..=u128`, `usize`, `i8..=i128`, `isize`).
    let mut src = String::new();
    for ty in
        ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"]
    {
        src.push_str(&format!(
            "pub fn ops_{ty}(a: {ty}, b: {ty}) -> ({ty}, u32) {{\n\
             \x20   let x = a.saturating_add(b).saturating_sub(b).saturating_mul(b);\n\
             \x20   let y = {ty}::from_be({ty}::from_le(x.swap_bytes().reverse_bits().to_le()).to_be());\n\
             \x20   (y, y.count_zeros())\n\
             }}\n"
        ));
    }
    let fixture = Capture::new(src.as_bytes());
    let out = fixture.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "primitive saturating/endian/bit ops should capture across all 12 widths:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for op in [
        "numSaturatingAdd",
        "numSaturatingSub",
        "numSaturatingMul",
        "numSwapBytes",
        "numReverseBits",
        "numCountZeros",
        "numToLe",
        "numFromLe",
        "numToBe",
        "numFromBe",
    ] {
        for width in ["i8", "i16", "i32", "i64", "i128", "isize"] {
            for signed in ["false", "true"] {
                let needle = format!(
                    "Trusted.MirAst.CoreCallOp.{op} Trusted.MirAst.IntWidth.{width} {signed}"
                );
                assert!(lean.contains(&needle), "missing {needle:?} in:\n{lean}");
            }
        }
    }
}

#[test]
fn profile_v2_captures_ptr_arithmetic_ops() {
    let fixture = Capture::new(
        b"pub unsafe fn ptr_offset_const(p: *const u32, n: isize) -> *const u32 {\n\
              unsafe { p.offset(n) }\n\
          }\n\
          pub unsafe fn ptr_offset_mut(p: *mut u32, n: isize) -> *mut u32 {\n\
              unsafe { p.offset(n) }\n\
          }\n\
          pub unsafe fn ptr_sub_const(p: *const u32, n: usize) -> *const u32 {\n\
              unsafe { p.sub(n) }\n\
          }\n\
          pub unsafe fn ptr_sub_mut(p: *mut u32, n: usize) -> *mut u32 {\n\
              unsafe { p.sub(n) }\n\
          }\n\
          pub fn ptr_wrapping_offset_const(p: *const u32, n: isize) -> *const u32 {\n\
              p.wrapping_offset(n)\n\
          }\n\
          pub fn ptr_wrapping_add_mut(p: *mut u32, n: usize) -> *mut u32 {\n\
              p.wrapping_add(n)\n\
          }\n\
          pub fn ptr_wrapping_sub_const(p: *const u32, n: usize) -> *const u32 {\n\
              p.wrapping_sub(n)\n\
          }\n\
          pub unsafe fn ptr_byte_offset_slice(p: *const [u8], n: isize) -> *const [u8] {\n\
              unsafe { p.byte_offset(n) }\n\
          }\n\
          pub unsafe fn ptr_byte_add_str(p: *mut str, n: usize) -> *mut str {\n\
              unsafe { p.byte_add(n) }\n\
          }\n\
          pub unsafe fn ptr_byte_sub_u32(p: *const u32, n: usize) -> *const u32 {\n\
              unsafe { p.byte_sub(n) }\n\
          }\n\
          pub fn ptr_wrapping_byte_offset_str(p: *const str, n: isize) -> *const str {\n\
              p.wrapping_byte_offset(n)\n\
          }\n\
          pub fn ptr_wrapping_byte_add_slice(p: *mut [u16], n: usize) -> *mut [u16] {\n\
              p.wrapping_byte_add(n)\n\
          }\n\
          pub fn ptr_wrapping_byte_sub_u32(p: *mut u32, n: usize) -> *mut u32 {\n\
              p.wrapping_byte_sub(n)\n\
          }\n\
          pub unsafe fn ptr_zst_sub(p: *const (), n: usize) -> *const () {\n\
              unsafe { p.sub(n) }\n\
          }\n",
    );
    let out = fixture.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "raw-pointer arithmetic ops should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.ptrOffset Trusted.MirAst.Mutability.shared",
        "Trusted.MirAst.CoreCallOp.ptrOffset Trusted.MirAst.Mutability.mut",
        "Trusted.MirAst.CoreCallOp.ptrSub Trusted.MirAst.Mutability.shared",
        "Trusted.MirAst.CoreCallOp.ptrSub Trusted.MirAst.Mutability.mut",
        "Trusted.MirAst.CoreCallOp.ptrWrappingOffset Trusted.MirAst.Mutability.shared",
        "Trusted.MirAst.CoreCallOp.ptrWrappingAdd Trusted.MirAst.Mutability.mut",
        "Trusted.MirAst.CoreCallOp.ptrWrappingSub Trusted.MirAst.Mutability.shared",
        "Trusted.MirAst.CoreCallOp.ptrByteOffset Trusted.MirAst.Mutability.shared",
        "Trusted.MirAst.CoreCallOp.ptrByteAdd Trusted.MirAst.Mutability.mut",
        "Trusted.MirAst.CoreCallOp.ptrByteSub Trusted.MirAst.Mutability.shared",
        "Trusted.MirAst.CoreCallOp.ptrWrappingByteOffset Trusted.MirAst.Mutability.shared",
        "Trusted.MirAst.CoreCallOp.ptrWrappingByteAdd Trusted.MirAst.Mutability.mut",
        "Trusted.MirAst.CoreCallOp.ptrWrappingByteSub Trusted.MirAst.Mutability.mut",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
    let cap: Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture.json")).unwrap())
            .unwrap();
    let bodies = cap["program"]["bodies"].as_array().expect("bodies array");
    for (fn_name, op_kind) in [
        ("ptr_offset_const", "ptr_offset"),
        ("ptr_sub_const", "ptr_sub"),
        ("ptr_wrapping_offset_const", "ptr_wrapping_offset"),
        ("ptr_wrapping_add_mut", "ptr_wrapping_add"),
        ("ptr_wrapping_sub_const", "ptr_wrapping_sub"),
        ("ptr_byte_offset_slice", "ptr_byte_offset"),
        ("ptr_byte_add_str", "ptr_byte_add"),
        ("ptr_byte_sub_u32", "ptr_byte_sub"),
        ("ptr_wrapping_byte_offset_str", "ptr_wrapping_byte_offset"),
        ("ptr_wrapping_byte_add_slice", "ptr_wrapping_byte_add"),
        ("ptr_wrapping_byte_sub_u32", "ptr_wrapping_byte_sub"),
    ] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{fn_name}")))
            .unwrap_or_else(|| panic!("missing captured body {fn_name}"));
        assert!(
            body["blocks"].as_array().expect("blocks").iter().any(|blk| {
                blk["terminator"]["kind"] == "core_call"
                    && blk["terminator"]["op"]["kind"] == op_kind
            }),
            "{fn_name} must lower to CoreCallOp::{op_kind}: {body}"
        );
    }
}

#[test]
fn profile_v2_captures_mem_swap_and_ord_min_max_clamp() {
    let fixture = Capture::new(
        b"extern crate alloc;\n\
          use alloc::boxed::Box;\n\
          use alloc::vec::Vec;\n\
          #[derive(Copy, Clone)]\n\
          pub struct Pair { pub a: u8, pub b: u16 }\n\
          pub fn swap_i32(x: &mut i32, y: &mut i32) { core::mem::swap(x, y); }\n\
          pub fn swap_unit(x: &mut (), y: &mut ()) { core::mem::swap(x, y); }\n\
          pub fn swap_arr(x: &mut [u8; 4], y: &mut [u8; 4]) { core::mem::swap(x, y); }\n\
          pub fn swap_pair(x: &mut Pair, y: &mut Pair) { core::mem::swap(x, y); }\n\
          pub fn swap_opt(x: &mut Option<u32>, y: &mut Option<u32>) { core::mem::swap(x, y); }\n\
          pub fn swap_vec(x: &mut Vec<u8>, y: &mut Vec<u8>) { core::mem::swap(x, y); }\n\
          pub fn swap_box(x: &mut Box<u8>, y: &mut Box<u8>) { core::mem::swap(x, y); }\n\
          pub fn ord_i8(a: i8, b: i8, lo: i8, hi: i8) -> (i8, i8, i8) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_i16(a: i16, b: i16, lo: i16, hi: i16) -> (i16, i16, i16) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_i32(a: i32, b: i32, lo: i32, hi: i32) -> (i32, i32, i32) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_i64(a: i64, b: i64, lo: i64, hi: i64) -> (i64, i64, i64) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_i128(a: i128, b: i128, lo: i128, hi: i128) -> (i128, i128, i128) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_isize(a: isize, b: isize, lo: isize, hi: isize) -> (isize, isize, isize) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_u8(a: u8, b: u8, lo: u8, hi: u8) -> (u8, u8, u8) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_u16(a: u16, b: u16, lo: u16, hi: u16) -> (u16, u16, u16) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_u32(a: u32, b: u32, lo: u32, hi: u32) -> (u32, u32, u32) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_u64(a: u64, b: u64, lo: u64, hi: u64) -> (u64, u64, u64) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_u128(a: u128, b: u128, lo: u128, hi: u128) -> (u128, u128, u128) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n\
          pub fn ord_usize(a: usize, b: usize, lo: usize, hi: usize) -> (usize, usize, usize) { (a.min(b), a.max(b), a.clamp(lo, hi)) }\n",
    );
    let out = fixture.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "mem::swap and primitive Ord::{{min,max,clamp}} should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.memSwap",
        "Trusted.MirAst.CoreCallOp.cmpMin Trusted.MirAst.IntWidth.i8 true",
        "Trusted.MirAst.CoreCallOp.cmpMax Trusted.MirAst.IntWidth.i128 true",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i8 true",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i16 true",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i32 true",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i64 true",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i128 true",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.isize true",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i8 false",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i16 false",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i32 false",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i64 false",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.i128 false",
        "Trusted.MirAst.CoreCallOp.cmpClamp Trusted.MirAst.IntWidth.isize false",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
    let cap: Value = serde_json::from_slice(
        &std::fs::read(fixture.output.join("capture.json")).unwrap(),
    )
    .unwrap();
    let bodies = cap["program"]["bodies"].as_array().expect("bodies array");
    for name in ["swap_i32", "swap_unit", "swap_arr", "swap_pair", "swap_opt", "swap_vec", "swap_box"] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body {name}"));
        assert!(
            body["blocks"].as_array().expect("blocks").iter().any(|blk| {
                blk["terminator"]["kind"] == "core_call"
                    && blk["terminator"]["op"]["kind"] == "mem_swap"
            }),
            "{name} must lower to mem_swap: {body}"
        );
    }
}

#[test]
fn profile_v2_refuses_unsupported_mem_swap_and_ord_min_max_clamp() {
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "mem_swap_ref",
            b"pub fn selected<'a>(x: &mut &'a u8, y: &mut &'a u8) {\n\
                  core::mem::swap(x, y);\n\
              }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "mem_swap_raw_ptr",
            b"pub fn selected(x: &mut *const u8, y: &mut *const u8) {\n\
                  core::mem::swap(x, y);\n\
              }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "char_ord_min",
            b"pub fn selected(a: char, b: char) -> char { a.min(b) }\n",
            "unsupported core::cmp::Ord::min integer type",
        ),
        (
            "bool_ord_max",
            b"pub fn selected(a: bool, b: bool) -> bool { a.max(b) }\n",
            "unsupported core/alloc call",
        ),
        (
            "char_ord_clamp",
            b"pub fn selected(a: char, lo: char, hi: char) -> char { a.clamp(lo, hi) }\n",
            "unsupported core/alloc call",
        ),
        (
            "bool_ord_clamp",
            b"pub fn selected(a: bool, lo: bool, hi: bool) -> bool { a.clamp(lo, hi) }\n",
            "unsupported core/alloc call",
        ),
        (
            "unit_ord_clamp",
            b"pub fn selected(a: (), lo: (), hi: ()) { a.clamp(lo, hi) }\n",
            "unsupported core::cmp::Ord::clamp integer type",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_captures_manually_drop_ops_and_drop_suppression() {
    let fixture = Capture::new(
        b"extern crate alloc;\n\
          use alloc::boxed::Box;\n\
          use alloc::vec::Vec;\n\
          use core::mem::ManuallyDrop;\n\
          #[derive(Copy, Clone)]\n\
          pub struct Pair { pub a: u16, pub b: u32 }\n\
          pub struct BoxWithMdU32(pub Box<u8>, pub ManuallyDrop<u32>);\n\
          pub fn md_scalar_roundtrip(x: i32) -> i32 {\n\
              let mut m = ManuallyDrop::new(x);\n\
              let r: &i32 = &*m;\n\
              let a = *r;\n\
              let rm: &mut i32 = &mut *m;\n\
              *rm = a.wrapping_add(1);\n\
              ManuallyDrop::into_inner(m)\n\
          }\n\
          pub fn md_struct_roundtrip(p: Pair) -> u32 {\n\
              let mut m = ManuallyDrop::new(p);\n\
              m.b = m.b.wrapping_add(m.a as u32);\n\
              ManuallyDrop::into_inner(m).b\n\
          }\n\
          pub fn md_zst_roundtrip() -> () {\n\
              let m = ManuallyDrop::new(());\n\
              let _r: &() = &*m;\n\
              ManuallyDrop::into_inner(m)\n\
          }\n\
          pub fn md_box_roundtrip(v: u32) -> u32 {\n\
              let m = ManuallyDrop::new(Box::new(v));\n\
              let b = ManuallyDrop::into_inner(m);\n\
              *b\n\
          }\n\
          pub fn md_box_suppresses_drop(v: u32) {\n\
              let _m = ManuallyDrop::new(Box::new(v));\n\
          }\n\
          pub fn md_vec_suppresses_drop() {\n\
              let _m = ManuallyDrop::new(Vec::<u8>::new());\n\
          }\n\
          pub fn md_ref_wrap<'a>(r: &'a u32) -> &'a u32 {\n\
              let m = ManuallyDrop::new(r);\n\
              ManuallyDrop::into_inner(m)\n\
          }\n\
          pub fn md_raw_ptr_wrap(p: *const u32) -> *const u32 {\n\
              let m = ManuallyDrop::new(p);\n\
              ManuallyDrop::into_inner(m)\n\
          }\n\
          pub fn live_drop_with_md_copy(_s: BoxWithMdU32) {}\n",
    );
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        out.status.success(),
        "ManuallyDrop ops should capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.manuallyDropNew",
        "Trusted.MirAst.CoreCallOp.manuallyDropIntoInner",
        "Trusted.MirAst.CoreCallOp.manuallyDropDeref Trusted.MirAst.Mutability.shared",
        "Trusted.MirAst.CoreCallOp.manuallyDropDeref Trusted.MirAst.Mutability.mut",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
    let cap: Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture.json")).unwrap())
            .unwrap();
    let bodies = cap["program"]["bodies"].as_array().expect("bodies array");
    for fn_name in ["md_box_suppresses_drop", "md_vec_suppresses_drop"] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(fn_name))
            .unwrap_or_else(|| panic!("missing captured body {fn_name}"));
        let has_drop = body["blocks"]
            .as_array()
            .expect("blocks")
            .iter()
            .any(|blk| blk["terminator"]["kind"] == "drop");
        assert!(!has_drop, "{fn_name} must elide ManuallyDrop Drop to Goto: {body}");
    }
}

#[test]
fn profile_v2_refuses_unsupported_manually_drop_uses() {
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "manually_drop_unsafe_cell",
            b"use core::cell::UnsafeCell;\n\
              use core::mem::ManuallyDrop;\n\
              pub fn selected(x: u32) -> ManuallyDrop<UnsafeCell<u32>> {\n\
                  ManuallyDrop::new(UnsafeCell::new(x))\n\
              }\n",
            "interior-mutable",
        ),
        (
            "manually_drop_take",
            b"use core::mem::ManuallyDrop;\n\
              pub unsafe fn selected(m: &mut ManuallyDrop<u32>) -> u32 {\n\
                  unsafe { ManuallyDrop::take(m) }\n\
              }\n",
            "ManuallyDrop",
        ),
        (
            "manually_drop_unsized_deref",
            b"use core::mem::ManuallyDrop;\n\
              pub fn selected(m: &ManuallyDrop<[u8]>) -> &[u8] {\n\
                  &*m\n\
              }\n",
            "unsized",
        ),
        (
            "manually_drop_box_in_live_box",
            b"extern crate alloc;\n\
              use alloc::boxed::Box;\n\
              use core::mem::ManuallyDrop;\n\
              pub fn selected(_b: Box<ManuallyDrop<Box<u8>>>) {}\n",
            "ManuallyDrop",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_captures_fmt_formatter_write_str_and_zerocopy_debug_display() {
    // Mirrors the 8 unmodified `zerocopy` impls unblocked by `FmtFormatter` +
    // `CoreCallOp::FmtWriteStr`: empty-enum `Debug`/`Display` (`BigEndian`,
    // `LittleEndian`, `BecauseExclusive`, `BecauseImmutable`), unit-struct
    // `Debug` (`AllocError`), fieldless-enum `Debug` (`Order`), and direct
    // `Formatter::write_str` calls.
    let fixture = Capture::new(
        b"use core::fmt;\n\
          #[derive(Debug)]\n\
          pub enum BigEndian {}\n\
          impl fmt::Display for BigEndian {\n\
              fn fmt(&self, _f: &mut fmt::Formatter<'_>) -> fmt::Result {\n\
                  match *self {}\n\
              }\n\
          }\n\
          #[derive(Debug)]\n\
          pub struct AllocError;\n\
          #[derive(Debug)]\n\
          pub enum Order { BigEndian, LittleEndian }\n\
          pub fn direct_write(f: &mut fmt::Formatter<'_>, s: &str) -> fmt::Result {\n\
              f.write_str(s)\n\
          }\n",
    );
    let out = fixture.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "Formatter::write_str and zerocopy-style Debug/Display impls should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(
        lean.contains("Trusted.MirAst.MirTy.fmtFormatter"),
        "missing MirTy.fmtFormatter in:\n{lean}"
    );
    assert!(
        lean.contains("Trusted.MirAst.CoreCallOp.fmtWriteStr"),
        "missing CoreCallOp.fmtWriteStr in:\n{lean}"
    );
    let cap: Value = serde_json::from_slice(
        &std::fs::read(fixture.output.join("capture.json")).unwrap(),
    )
    .unwrap();
    let bodies = cap["program"]["bodies"].as_array().expect("bodies array");
    for needle in ["AllocError", "Order", "direct_write"] {
        let body = bodies
            .iter()
            .find(|b| {
                let id = b["identity"].as_str().unwrap_or("");
                id.contains(needle) && (id.ends_with("::fmt") || id.ends_with("direct_write"))
            })
            .unwrap_or_else(|| panic!("missing captured body for {needle}"));
        assert!(
            body["blocks"].as_array().expect("blocks").iter().any(|blk| {
                blk["terminator"]["kind"] == "core_call"
                    && blk["terminator"]["op"]["kind"] == "fmt_write_str"
            }),
            "{needle} must lower Formatter::write_str to fmt_write_str: {body}"
        );
    }
    for trait_kw in ["Debug", "Display"] {
        assert!(
            bodies.iter().any(|b| {
                let id = b["identity"].as_str().unwrap_or("");
                id.contains("BigEndian") && id.contains(trait_kw) && id.ends_with("::fmt")
            }),
            "missing captured BigEndian {trait_kw}::fmt body"
        );
    }
}

#[test]
fn profile_v2_refuses_unmodeled_fmt_formatter_uses() {
    let refused_cases: &[(&str, &[u8])] = &[
        (
            "shared_formatter_ref",
            b"pub fn selected(_f: &core::fmt::Formatter<'_>) {}\n",
        ),
        (
            "raw_mut_formatter_ptr",
            b"pub fn selected(_f: *mut core::fmt::Formatter<'_>) {}\n",
        ),
        (
            "option_mut_formatter",
            b"pub fn selected(_f: Option<&mut core::fmt::Formatter<'_>>) {}\n",
        ),
        (
            "formatter_pad_unsupported",
            b"pub fn selected(f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                  f.pad(\"hi\")\n\
              }\n",
        ),
        (
            "write_macro_unsupported",
            b"pub fn selected(f: &mut core::fmt::Formatter<'_>, x: u8) -> core::fmt::Result {\n\
                  core::write!(f, \"{x}\")\n\
              }\n",
        ),
    ];
    for (name, source) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

#[cfg(target_arch = "x86_64")]
#[test]
fn profile_v2_captures_zerocopy_x86_64_simd_known_layout_bodies() {
    let fixture = Capture::new(
        br#"
use core::arch::x86_64::{
    __m128, __m128d, __m128i, __m256, __m256d, __m256i, __m512, __m512bh, __m512d, __m512i,
};
use core::ptr::NonNull;

macro_rules! simd_kl_pair {
    ($meta_fn:ident, $raw_fn:ident, $ty:ty) => {
        pub fn $meta_fn(_ptr: *mut $ty) -> () {}
        pub fn $raw_fn(bytes: NonNull<u8>, _meta: ()) -> NonNull<$ty> {
            bytes.cast::<$ty>()
        }
    };
}

simd_kl_pair!(m128_meta, m128_raw, __m128);
simd_kl_pair!(m128d_meta, m128d_raw, __m128d);
simd_kl_pair!(m128i_meta, m128i_raw, __m128i);
simd_kl_pair!(m256_meta, m256_raw, __m256);
simd_kl_pair!(m256d_meta, m256d_raw, __m256d);
simd_kl_pair!(m256i_meta, m256i_raw, __m256i);
simd_kl_pair!(m512_meta, m512_raw, __m512);
simd_kl_pair!(m512d_meta, m512d_raw, __m512d);
simd_kl_pair!(m512i_meta, m512i_raw, __m512i);
simd_kl_pair!(m512bh_meta, m512bh_raw, __m512bh);
"#,
    );
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let json = fixture.manifest();
    let bodies = json["program"]["bodies"].as_array().expect("bodies");
    assert_eq!(bodies.len(), 20, "expected 20 x86_64 SIMD KnownLayout bodies: {json}");
    for body in bodies {
        let has_simd = body["local_tys"].to_string().contains("\"kind\":\"simd\"");
        assert!(has_simd, "expected Ty::Simd in body local_tys: {body}");
    }
}

#[test]
fn profile_v2_captures_portable_simd_splat_and_array_conversions() {
    let fixture = Capture::new(
        br#"
#![feature(portable_simd)]
use core::simd::Simd;

pub fn splat_u32x4(x: u32) -> Simd<u32, 4> {
    Simd::splat(x)
}

pub fn roundtrip_u32x3_packed(a: [u32; 3]) -> [u32; 3] {
    Simd::from_array(a).to_array()
}
"#,
    );
    let output = fixture
        .command()
        .args(["--scope=crate", "--allow-unstable-feature=portable_simd"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let json = fixture.manifest();
    let text = json.to_string();
    assert!(text.contains("\"kind\":\"simd_splat\""), "missing simd_splat: {json}");
    assert!(text.contains("\"kind\":\"simd_from_array\""), "missing simd_from_array: {json}");
    assert!(text.contains("\"kind\":\"simd_to_array\""), "missing simd_to_array: {json}");
}

#[test]
fn profile_v2_refuses_unmodeled_simd_types_and_ops() {
    let pointer_lanes = Capture::new(
        br#"
#![feature(portable_simd)]
use core::simd::Simd;

pub fn selected(x: Simd<*const u8, 4>) -> Simd<*const u8, 4> {
    x
}
"#,
    );
    let out_ptr = pointer_lanes
        .selected_command()
        .arg("--allow-unstable-feature=portable_simd")
        .output()
        .unwrap();
    assert_eq!(out_ptr.status.code(), Some(1), "{out_ptr:?}");
    let failure = status(&out_ptr);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    let ptr_reason = failure["unsupported"][0]["reason"].as_str().unwrap_or_default();
    assert!(
        ptr_reason.contains("unsupported SIMD lane type"),
        "expected SIMD lane refusal reason, got: {failure}"
    );
    pointer_lanes.assert_no_capture_artifacts();

    let simd_add = Capture::new(
        br#"
#![feature(portable_simd)]
use core::simd::Simd;

pub fn selected(a: Simd<u32, 4>, b: Simd<u32, 4>) -> Simd<u32, 4> {
    a + b
}
"#,
    );
    let out_add = simd_add
        .selected_command()
        .arg("--allow-unstable-feature=portable_simd")
        .output()
        .unwrap();
    assert_eq!(out_add.status.code(), Some(1), "{out_add:?}");
    let failure = status(&out_add);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    let add_reason = failure["unsupported"][0]["reason"].as_str().unwrap_or_default();
    assert!(
        add_reason.contains("unsupported core/alloc call"),
        "expected unmodeled SIMD call refusal reason, got: {failure}"
    );
    simd_add.assert_no_capture_artifacts();
}

/// Pointer-free `core::mem::MaybeUninit<T>`: the inherent `uninit`, `new`,
/// `zeroed`, `write`, `assume_init`, `assume_init_read`, `assume_init_ref`,
/// and `assume_init_mut` calls capture as `CoreCallOp`s in Profile v2, the
/// type lowers to the `.union_` `[(), ManuallyDrop<T>]`,
/// `[u8; 4] <-> [MaybeUninit<u8>; 4]` transmutes are admitted, and
/// `Option<MaybeUninit<NonZero<u64>>>` keeps `rustc`'s 16-byte layout (a union
/// has no niche).
#[test]
fn profile_v2_captures_maybe_uninit_pointer_free_ops() {
    let fixture = Capture::new(
        b"use core::mem::MaybeUninit;\n\
          use core::num::NonZero;\n\
          #[derive(Copy, Clone)]\n\
          pub struct Pair { pub a: u16, pub b: u32 }\n\
          pub fn mu_uninit_write(x: u32) -> u32 {\n\
              let mut m = MaybeUninit::<u32>::uninit();\n\
              let r: &mut u32 = m.write(x);\n\
              *r = r.wrapping_add(1);\n\
              unsafe { m.assume_init() }\n\
          }\n\
          pub fn mu_new_read(p: Pair) -> u32 {\n\
              let m = MaybeUninit::new(p);\n\
              let q = unsafe { m.assume_init_read() };\n\
              q.b\n\
          }\n\
          pub fn mu_zeroed_ref() -> u64 {\n\
              let m = MaybeUninit::<u64>::zeroed();\n\
              unsafe { *m.assume_init_ref() }\n\
          }\n\
          pub fn mu_assume_init_mut(x: u8) -> u8 {\n\
              let mut m = MaybeUninit::new(x);\n\
              let r = unsafe { m.assume_init_mut() };\n\
              *r = r.wrapping_mul(2);\n\
              unsafe { m.assume_init() }\n\
          }\n\
          pub fn mu_bytes_roundtrip(b: [u8; 4]) -> [u8; 4] {\n\
              let m: [MaybeUninit<u8>; 4] = unsafe { core::mem::transmute(b) };\n\
              unsafe { core::mem::transmute::<[MaybeUninit<u8>; 4], [u8; 4]>(m) }\n\
          }\n\
          pub fn mu_option_nonzero_size() -> usize {\n\
              core::mem::size_of::<Option<MaybeUninit<NonZero<u64>>>>()\n\
          }\n",
    );
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        out.status.success(),
        "MaybeUninit ops should capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean_path = fixture.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.maybeUninitUninit",
        "Trusted.MirAst.CoreCallOp.maybeUninitNew",
        "Trusted.MirAst.CoreCallOp.maybeUninitZeroed",
        "Trusted.MirAst.CoreCallOp.maybeUninitWrite",
        "Trusted.MirAst.CoreCallOp.maybeUninitAssumeInit ",
        "Trusted.MirAst.CoreCallOp.maybeUninitAssumeInitRead",
        "Trusted.MirAst.CoreCallOp.maybeUninitAssumeInitRef",
        "Trusted.MirAst.CoreCallOp.maybeUninitAssumeInitMut",
        "Trusted.MirAst.CastKind.transmute",
        "Trusted.MirAst.MirTy.union_",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
    let cap: Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture.json")).unwrap())
            .unwrap();
    let bodies = cap["program"]["bodies"].as_array().expect("bodies array");
    let body = |fn_name: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(fn_name))
            .unwrap_or_else(|| panic!("missing captured body {fn_name}"))
            .clone()
    };
    // `MaybeUninit<u32>` is the union `[(), ManuallyDrop<u32>]` with `u32`'s
    // layout.
    let uninit = body("mu_uninit_write");
    let mu_u32 = uninit["blocks"]
        .as_array()
        .unwrap()
        .iter()
        .find_map(|blk| {
            let term = &blk["terminator"];
            (term["kind"] == "core_call" && term["op"]["kind"] == "maybe_uninit_uninit")
                .then(|| term["op"]["ty"].clone())
        })
        .expect("maybe_uninit_uninit core call");
    assert_eq!(mu_u32["kind"], "int", "{mu_u32}");
    let local_tys = uninit["local_tys"].as_array().expect("local_tys");
    let mu = local_tys
        .iter()
        .find(|t| t["kind"] == "union")
        .unwrap_or_else(|| panic!("no union local in {uninit}"));
    assert_eq!(mu["layout"]["size"], 4, "{mu}");
    assert_eq!(mu["layout"]["align_log2"], 2, "{mu}");
    let fields = mu["fields"].as_array().expect("union fields");
    assert_eq!(fields.len(), 2, "{mu}");
    assert_eq!(fields[0]["kind"], "unit", "{mu}");
    assert_eq!(fields[1]["kind"], "struct", "{mu}");
    // `size_of::<Option<MaybeUninit<NonZero<u64>>>>()` is 16: the union has
    // no niche, so `Option` adds a separate tag.
    let size_body = body("mu_option_nonzero_size");
    let size_ty = size_body["blocks"]
        .as_array()
        .unwrap()
        .iter()
        .find_map(|blk| {
            let term = &blk["terminator"];
            (term["kind"] == "core_call" && term["op"]["kind"] == "mem_size_of")
                .then(|| term["op"]["ty"].clone())
        })
        .expect("mem_size_of core call");
    assert_eq!(size_ty["kind"], "adt_enum", "{size_ty}");
    assert_eq!(size_ty["layout"]["size"], 16, "{size_ty}");
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

/// Under `--experimental-tree-borrows`, `MaybeUninit::{as_ptr, as_mut_ptr}`
/// capture as `CoreCallOp`s (Profile v2 refuses bodies mixing references and
/// raw pointers).
#[test]
fn tree_borrows_captures_maybe_uninit_as_ptr_ops() {
    let fixture = Capture::new(
        b"use core::mem::MaybeUninit;\n\
          pub fn selected(x: u32) -> u32 {\n\
              let mut m = MaybeUninit::<u32>::uninit();\n\
              let p: *mut u32 = m.as_mut_ptr();\n\
              unsafe { p.write(x) };\n\
              let q: *const u32 = m.as_ptr();\n\
              unsafe { q.read() }\n\
          }\n",
    );
    let out = fixture
        .selected_command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "MaybeUninit raw-pointer ops should capture under Tree Borrows:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = fixture.lean_source();
    for needle in [
        "Trusted.MirAst.CoreCallOp.maybeUninitUninit",
        "Trusted.MirAst.CoreCallOp.maybeUninitAsMutPtr",
        "Trusted.MirAst.CoreCallOp.maybeUninitAsPtr",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
}

/// `MaybeUninit<T>` of a payload that is not pointer-free data, and inherent
/// `MaybeUninit` methods outside the admitted table, fail closed with specific
/// errors.
#[test]
fn profile_v2_refuses_maybe_uninit_of_non_pointer_free_payloads() {
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "maybe_uninit_mut_ref",
            b"use core::mem::MaybeUninit;\n\
              pub fn selected(r: &mut u8) -> MaybeUninit<&mut u8> {\n\
                  MaybeUninit::new(r)\n\
              }\n",
            "MaybeUninit of a type holding a reference or raw pointer",
        ),
        (
            "maybe_uninit_raw_ptr",
            b"use core::mem::MaybeUninit;\n\
              pub fn selected() -> MaybeUninit<*const u8> {\n\
                  MaybeUninit::uninit()\n\
              }\n",
            "MaybeUninit of a type holding a reference or raw pointer",
        ),
        (
            "maybe_uninit_cell",
            b"use core::cell::Cell;\n\
              use core::mem::MaybeUninit;\n\
              pub fn selected(x: u8) -> MaybeUninit<Cell<u8>> {\n\
                  MaybeUninit::new(Cell::new(x))\n\
              }\n",
            "MaybeUninit of an interior-mutable",
        ),
        (
            "maybe_uninit_fn_ptr",
            b"use core::mem::MaybeUninit;\n\
              pub fn selected(f: fn()) -> MaybeUninit<fn()> {\n\
                  MaybeUninit::new(f)\n\
              }\n",
            "outside the pointer-free Profile v2 data fragment",
        ),
        (
            "maybe_uninit_unadmitted_method",
            b"use core::mem::MaybeUninit;\n\
              pub fn selected(m: &mut MaybeUninit<u8>) {\n\
                  unsafe { m.assume_init_drop() }\n\
              }\n",
            "unsupported MaybeUninit inherent method",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

/// `const` items of pointer-free `MaybeUninit<T>` type capture as `.union_`
/// byte images, keeping uninitialized bytes.
#[test]
fn profile_v2_captures_maybe_uninit_constants() {
    let fixture = Capture::new(
        b"use core::mem::MaybeUninit;\n\
          pub const MU_SEVEN: MaybeUninit<u32> = MaybeUninit::new(7);\n\
          pub fn mu_const_item() -> u32 {\n\
              unsafe { MU_SEVEN.assume_init() }\n\
          }\n\
          pub const MU_UNINIT: MaybeUninit<u8> = MaybeUninit::uninit();\n\
          pub fn mu_uninit_const(x: u8) -> u8 {\n\
              let mut m = MU_UNINIT;\n\
              m.write(x);\n\
              unsafe { m.assume_init() }\n\
          }\n",
    );
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        out.status.success(),
        "MaybeUninit constants should capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.maybeUninitWrite",
        "Trusted.MirAst.CoreCallOp.maybeUninitAssumeInit ",
        "Trusted.MirAst.MirTy.union_",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
    let cap: Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture.json")).unwrap())
            .unwrap();
    let text = cap.to_string();
    assert!(text.contains("\"uninit\""), "expected an uninitialized rodata byte in {text}");
}

/// Lossless integer `From` widenings, `RangeInclusive::new` (including the
/// `a..=b` desugaring), `<[T; N] as Clone>::clone` on `TrivialClone` data,
/// and `str::trim_end_matches` with a `char` pattern capture as
/// `CoreCallOp`s in Profile v2.
#[test]
fn profile_v2_captures_primitive_from_range_clone_and_trim_ops() {
    let fixture = Capture::new(
        b"use core::ops::RangeInclusive;\n\
          pub fn widen_u8_usize(x: u8) -> usize { usize::from(x) }\n\
          pub fn widen_i16_i64(x: i16) -> i64 { i64::from(x) }\n\
          pub fn widen_u16_i32(x: u16) -> i32 { i32::from(x) }\n\
          pub fn inc_range_sugar(a: usize, b: usize) -> RangeInclusive<usize> { a..=b }\n\
          pub fn inc_range_new(a: u8, b: u8) -> RangeInclusive<u8> { RangeInclusive::new(a, b) }\n\
          pub fn clone_bytes(a: &[u8; 4]) -> [u8; 4] { a.clone() }\n\
          pub fn clone_nested(a: &[[u16; 2]; 3]) -> [[u16; 2]; 3] { a.clone() }\n\
          pub fn trim_nul(s: &str) -> &str { s.trim_end_matches('\\0') }\n\
          pub fn trim_char(s: &str, c: char) -> &str { s.trim_end_matches(c) }\n",
    );
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        out.status.success(),
        "primitive core ops should capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean_path = fixture.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "(Trusted.MirAst.CoreCallOp.intFromWiden Trusted.MirAst.IntWidth.i8 false \
         Trusted.MirAst.IntWidth.isize false)",
        "(Trusted.MirAst.CoreCallOp.intFromWiden Trusted.MirAst.IntWidth.i16 true \
         Trusted.MirAst.IntWidth.i64 true)",
        "(Trusted.MirAst.CoreCallOp.intFromWiden Trusted.MirAst.IntWidth.i16 false \
         Trusted.MirAst.IntWidth.i32 true)",
        "Trusted.MirAst.CoreCallOp.rangeInclusiveNew",
        "Trusted.MirAst.CoreCallOp.arrayCopyClone",
        "Trusted.MirAst.CoreCallOp.strTrimEndMatchesChar",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
    let cap: Value =
        serde_json::from_slice(&std::fs::read(fixture.output.join("capture.json")).unwrap())
            .unwrap();
    let bodies = cap["program"]["bodies"].as_array().expect("bodies array");
    let body = |fn_name: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(fn_name))
            .unwrap_or_else(|| panic!("missing captured body {fn_name}"))
            .clone()
    };
    let core_op = |fn_name: &str, kind: &str| {
        let b = body(fn_name);
        b["blocks"]
            .as_array()
            .unwrap()
            .iter()
            .find_map(|blk| {
                let term = &blk["terminator"];
                (term["kind"] == "core_call" && term["op"]["kind"] == kind)
                    .then(|| term["op"].clone())
            })
            .unwrap_or_else(|| panic!("missing {kind} core call in {fn_name}: {b}"))
    };
    // `a..=b` desugars to `RangeInclusive::new(a, b)`, whose result is the
    // `rustc`-verified synthetic struct `{ start, end, exhausted: bool }`.
    for (fn_name, idx_width, size) in [("inc_range_sugar", "isize", 24), ("inc_range_new", "i8", 3)]
    {
        let op = core_op(fn_name, "range_inclusive_new");
        assert_eq!(op["idx"]["kind"], "int", "{op}");
        assert_eq!(op["idx"]["width"], idx_width, "{op}");
        let b = body(fn_name);
        let ret = &b["local_tys"].as_array().expect("local_tys")[0];
        assert_eq!(ret["kind"], "struct", "{ret}");
        assert_eq!(ret["layout"]["size"], size, "{ret}");
        let fields = ret["fields"].as_array().expect("struct fields");
        assert_eq!(fields.len(), 3, "{ret}");
        assert_eq!(fields[0], op["idx"], "{ret}");
        assert_eq!(fields[1], op["idx"], "{ret}");
        assert_eq!(fields[2]["kind"], "bool", "{ret}");
    }
    let clone_op = core_op("clone_nested", "array_copy_clone");
    assert_eq!(clone_op["len"], 3, "{clone_op}");
    assert_eq!(clone_op["elem"]["kind"], "array", "{clone_op}");
    core_op("clone_bytes", "array_copy_clone");
    core_op("trim_nul", "str_trim_end_matches_char");
    core_op("trim_char", "str_trim_end_matches_char");
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

/// Under `--experimental-tree-borrows`, `str::as_ptr` captures as
/// `CoreCallOp.strAsPtr` (Profile v2 refuses bodies mixing references and raw
/// pointers), next to `trim_end_matches`.
#[test]
fn tree_borrows_captures_str_as_ptr_and_trim_end_matches() {
    let fixture = Capture::new(
        b"pub fn selected(s: &str) -> *const u8 {\n\
              s.trim_end_matches('\\0').as_ptr()\n\
          }\n",
    );
    let out = fixture
        .selected_command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "str::as_ptr should capture under Tree Borrows:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = fixture.lean_source();
    for needle in
        ["Trusted.MirAst.CoreCallOp.strAsPtr", "Trusted.MirAst.CoreCallOp.strTrimEndMatchesChar"]
    {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
}

/// Non-`char` `trim_end_matches` patterns, array clones of non-`TrivialClone`
/// elements, and integer `From` calls that are not lossless
/// `core::convert::num` widenings fail closed with specific errors.
#[test]
fn profile_v2_refuses_unmodeled_from_clone_and_trim_calls() {
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "trim_end_matches_str_pattern",
            b"pub fn selected(s: &str) -> &str { s.trim_end_matches(\"ab\") }\n",
            "only `char`",
        ),
        (
            "array_clone_non_trivial_clone",
            b"#[derive(Clone)]\n\
              pub struct S(pub u8);\n\
              pub fn selected(a: &[S; 2]) -> [S; 2] { a.clone() }\n",
            "not `TrivialClone`",
        ),
        (
            "reflexive_int_from",
            b"pub fn selected(x: u8) -> u8 { u8::from(x) }\n",
            "only lossless widenings are modeled",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains(expected),
            "{name}: expected {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

/// `<[T]>::{copy_from_slice, copy_within, fill}` and `mem::{take, align_of,
/// forget}` capture as `CoreCallOp`s and compile against the trusted Lean
/// sources. `align_matches` is the `mem::align_of::<T>()` comparison in
/// `zerocopy`'s `DstLayout::for_type` tests (`src/layout.rs`), at `T = u64`.
/// `sum_end` is the `unchecked_add` steps of `zerocopy`'s
/// `TrailingSliceLayout::size_for_elems_unchecked`, with its `unchecked_mul`
/// replaced by a parameter; `usize::unchecked_add` already lowers to a
/// verified `sysrootCall`, so it needs no `CoreCallOp`.
#[test]
fn profile_v2_captures_slice_copy_fill_and_mem_take_align_forget() {
    let src = br#"#![no_std]
pub fn copy_all(dst: &mut [u8], src: &[u8]) {
    dst.copy_from_slice(src)
}

pub fn copy_ranges(buf: &mut [u16], a: usize, b: usize, d: usize) {
    buf.copy_within(a..b, d);
    buf.copy_within(a.., 0);
    buf.copy_within(..b, d);
}

pub fn fill_all(buf: &mut [u32], v: u32, flags: &mut [bool]) {
    buf.fill(v);
    flags.fill(false);
}

pub fn take_all(x: &mut u64, o: &mut Option<u32>, b: &mut bool) -> (u64, Option<u32>, bool) {
    (core::mem::take(x), core::mem::take(o), core::mem::take(b))
}

pub fn aligns() -> (usize, usize) {
    (core::mem::align_of::<u64>(), core::mem::align_of::<[u16; 3]>())
}

pub fn align_matches(align: usize) -> bool {
    align == core::mem::align_of::<u64>()
}

pub fn forget_it(x: u32) {
    core::mem::forget(x)
}

pub struct TrailingSliceLayout {
    pub offset: usize,
    pub elem_size: usize,
}

pub unsafe fn sum_end(layout: &TrailingSliceLayout, trailing_size: usize, padding: usize) -> usize {
    let trailing_end = unsafe { layout.offset.unchecked_add(trailing_size) };
    unsafe { trailing_end.unchecked_add(padding) }
}
"#;
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let body_ops: Vec<String> = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|b| b["blocks"].as_array().unwrap().iter())
        .filter_map(|bb| bb["terminator"]["op"]["kind"].as_str().map(str::to_owned))
        .collect();
    for (expected, count) in [
        ("slice_copy_from_slice", 1),
        ("slice_copy_within", 3),
        ("slice_fill", 2),
        ("mem_take", 3),
        ("mem_align_of", 3),
        ("mem_forget", 1),
    ] {
        assert_eq!(
            body_ops.iter().filter(|k| *k == expected).count(),
            count,
            "{expected} in {body_ops:?}"
        );
    }
    let lean = cap.lean_source();
    for needle in [
        "CoreCallOp.sliceCopyFromSlice",
        "CoreCallOp.sliceCopyWithin",
        "CoreCallOp.sliceFill",
        "CoreCallOp.memTake",
        "CoreCallOp.memAlignOf",
        "CoreCallOp.memForget",
        // `usize::unchecked_add` keeps its existing `sysrootCall` lowering.
        "SysrootNumKind.uncheckedAdd",
        "MirTy.rangeFrom",
        "MirTy.rangeTo",
    ] {
        assert!(lean.contains(needle), "missing {needle} in Captured.lean");
    }
    compile_captured_lean_if_trusted_sources_present(&cap.output.join("Captured.lean"));

    // Element and value types outside the modeled set fail closed.
    for (name, bad_src) in [
        ("fill-tuple-elem", "pub fn selected(s: &mut [(u8, u8)]) { s.fill((0, 0)) }\n"),
        (
            "take-user-default",
            "#[derive(Default)] pub struct S(pub u8);\n\
             pub fn selected(s: &mut S) -> S { core::mem::take(s) }\n",
        ),
        (
            "forget-drop-type",
            "pub struct G(pub u8);\n\
             impl Drop for G { fn drop(&mut self) {} }\n\
             pub fn selected(g: G) { core::mem::forget(g) }\n",
        ),
        (
            "copy-within-inclusive",
            "pub fn selected(s: &mut [u8], a: usize, b: usize) { s.copy_within(a..=b, 0) }\n",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let bad_out = bad.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        assert_eq!(status(&bad_out)["status"], "unsupported", "{name}");
        bad.assert_no_capture_artifacts();
    }
}

/// Under `--experimental-tree-borrows`, `copy_from_slice`, `copy_within`,
/// `fill`, and `mem::take` through references capture and compile.
#[test]
fn tree_borrows_captures_slice_copy_fill_and_mem_take() {
    let fixture = Capture::new(
        b"pub fn selected(dst: &mut [u8; 8], src: &[u8; 4], x: &mut u32) -> u32 {\n\
              dst[..4].copy_from_slice(src);\n\
              dst.copy_within(0..4, 4);\n\
              dst[..2].fill(7);\n\
              core::mem::take(x)\n\
          }\n",
    );
    let out = fixture
        .selected_command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "slice ops should capture under Tree Borrows:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = fixture.lean_source();
    for needle in [
        "Trusted.MirAst.CoreCallOp.sliceCopyFromSlice",
        "Trusted.MirAst.CoreCallOp.sliceCopyWithin",
        "Trusted.MirAst.CoreCallOp.sliceFill",
        "Trusted.MirAst.CoreCallOp.memTake",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}
