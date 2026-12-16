// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Structs, tuples, field moves, layout lowering, and recursive ADT
//! capture/refusal.

use serde_json::Value;

use crate::common::*;

#[test]
fn tuple_aggregate_empty() {
    let fixture = Capture::new(b"pub fn selected() -> () { let x = (); x }\n");
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("(Trusted.MirAst.Rvalue.aggregateTuple [])"), "{lean}");
}

#[test]
fn tuple_aggregate_non_empty() {
    // `(int, bool)` stays `ir::Ty::Tuple` (`OverflowPair`), so constructing it
    // emits `Rvalue.aggregateTuple`; owned non-overflow primitive tuples such
    // as `(u64, u64)` lower to layout-verified synthetic structs
    // (`Rvalue.aggregateStruct`).
    let overflow_fixture =
        Capture::new(b"pub fn selected(x: u64, b: bool) -> (u64, bool) { (x, b) }\n");
    let overflow_output = overflow_fixture.selected_command().output().unwrap();
    assert!(overflow_output.status.success(), "{overflow_output:?}");
    assert_eq!(overflow_fixture.manifest()["program"]["mir_profile_version"], 2);
    let overflow_lean =
        std::fs::read_to_string(overflow_fixture.output.join("Captured.lean")).unwrap();
    assert!(overflow_lean.contains("Trusted.MirAst.Rvalue.aggregateTuple"), "{overflow_lean}");

    let pair_fixture = Capture::new(b"pub fn selected(x: u64) -> (u64, u64) { (x, x) }\n");
    let pair_output = pair_fixture.selected_command().output().unwrap();
    assert!(pair_output.status.success(), "{pair_output:?}");
    assert_eq!(pair_fixture.manifest()["program"]["mir_profile_version"], 2);
    let pair_lean = std::fs::read_to_string(pair_fixture.output.join("Captured.lean")).unwrap();
    assert!(pair_lean.contains("Trusted.MirAst.Rvalue.aggregateStruct"), "{pair_lean}");
}

#[test]
fn overflow_pairs_are_not_addressable_under_profile_v2() {
    for (name, source) in [
        (
            "raw-borrow-of-overflow-pair-local",
            "pub unsafe fn selected(a: u8, b: u8) -> u8 {\n\
                 let pair: (u8, bool) = (a, b == 0);\n\
                 let p = &raw const pair;\n\
                 unsafe { *(p as *const u8) }\n\
             }\n",
        ),
        (
            "borrow-of-overflow-pair-local",
            "pub fn selected(a: u8, b: u8) -> bool {\n\
                 let pair: (u8, bool) = (a, b == 0);\n\
                 let r = &pair;\n\
                 r.1\n\
             }\n",
        ),
        (
            "raw-pointer-to-overflow-pair-argument",
            "pub unsafe fn selected(p: *const (u8, bool)) -> *const (u8, bool) {\n\
                 unsafe { p.add(1) }\n\
             }\n",
        ),
        (
            "reference-to-overflow-pair-argument",
            "pub fn selected(r: &(u32, bool)) -> &(u32, bool) { r }\n",
        ),
        (
            "ptr-to-ptr-cast-to-overflow-pair",
            "pub unsafe fn selected(p: *const u16) -> bool {\n\
                 unsafe { (*(p as *const (u8, bool))).1 }\n\
             }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let text = failure.to_string();
        assert!(
            text.contains("OverflowPair") || text.contains("overflow pair"),
            "{name}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn tuple_local_field_moves_are_captured() {
    // `t.0` of a non-`Copy` tuple field lowers to `move (_1.0)`, which
    // Profile v2 models by deinitializing just that field. Moving out of
    // `*p` through a reference or raw pointer is a borrow-check error
    // (E0507), so the refused dereference form is covered by the `ir` unit
    // test.
    let fixture = Capture::new(
        b"pub fn selected(t: (core::ops::RangeFrom<usize>, usize)) \
          -> core::ops::RangeFrom<usize> { t.0 }\n",
    );
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.Operand.move"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.ProjectionElem.field 0"), "{lean}");
}

#[test]
fn overflow_pairs_are_refused_as_vec_box_and_slice_elements() {
    // Like pointees, `Vec`, `Box`, and slice elements are addressable, so an
    // overflow pair, whose layout capture never checks, may not be one.
    for (name, source) in [
        ("vec-of-overflow-pair", "pub fn selected(v: Vec<(u8, bool)>) -> Vec<(u8, bool)> { v }\n"),
        (
            "box-of-overflow-pair",
            "pub fn selected(b: Box<(u32, bool)>) -> Box<(u32, bool)> { b }\n",
        ),
        (
            "box-slice-of-overflow-pair",
            "pub fn selected(b: Box<[(u8, bool)]>) -> Box<[(u8, bool)]> { b }\n",
        ),
        ("slice-of-overflow-pair", "pub fn selected(s: &[(u8, bool)]) -> &[(u8, bool)] { s }\n"),
        (
            "ref-to-vec-of-overflow-pair",
            "pub fn selected(v: &Vec<(u8, bool)>) -> &Vec<(u8, bool)> { v }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let text = failure.to_string();
        assert!(
            text.contains("OverflowPair") || text.contains("overflow pair"),
            "{name}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_captures_structs_index_projections_and_intra_crate_calls() {
    let src = b"\
        #[derive(Clone, Copy, PartialEq)]\n\
        pub struct Pair { pub a: u8, pub b: u32 }\n\
        pub struct Unit;\n\
        pub struct Nested { pub pair: Pair, pub tag: u16, pub bytes: [u8; 3] }\n\
        pub struct Overrides(pub u8);\n\
        impl PartialEq for Overrides {\n\
            fn eq(&self, other: &Self) -> bool { self.0 == other.0 }\n\
            fn ne(&self, other: &Self) -> bool { self.0 != other.0 }\n\
        }\n\
        pub const ORIGIN: Pair = Pair { a: 1, b: 2 };\n\
        fn helper(x: u32) -> u32 { x ^ 1 }\n\
        pub fn make_pair(a: u8, b: u32) -> Pair { Pair { a, b: helper(b) } }\n\
        pub fn nest(pair: Pair) -> Nested { Nested { pair, tag: 7, bytes: [1, 2, 3] } }\n\
        pub fn get_b(p: Pair) -> u32 { p.b }\n\
        pub fn origin_b() -> u32 { ORIGIN.b }\n\
        pub const UNIT: Unit = Unit;\n\
        pub fn unit() -> Unit { Unit }\n\
        pub fn unit_const() -> Unit { UNIT }\n\
        pub fn index(arr: [u8; 4], i: usize) -> u8 { arr[i] }\n\
        pub fn index_pairs(arr: &[Pair; 2], i: usize) -> u8 { arr[i].a }\n\
        pub fn index_slice(s: &[u8], i: usize) -> u8 { s[i] }\n\
        pub fn differ(x: &Pair, y: &Pair) -> bool { *x != *y }\n\
        pub fn overridden(x: &Overrides, y: &Overrides) -> bool { *x != *y }\n\
        pub fn array_ne(a: &[u8; 4], b: &[u8; 4]) -> bool { *a != *b }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "struct/index/call crate capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.MirTy.struct_ (Trusted.MirAst.StructLayout.mk ",
        "Trusted.MirAst.Rvalue.aggregateStruct",
        "Trusted.MirAst.ProjectionElem.index",
        "Trusted.MirAst.TerminatorKind.call\n",
        "Trusted.MirAst.TerminatorKind.callNe\n",
        "Trusted.MirAst.CoreCallOp.partialEqNe",
        "Trusted.MirAst.ConstLit.rodataBytes",
        "Trusted.MirAst.ConstLit.zeroSized",
    ] {
        assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    }
    assert!(body_terminator_kinds(&manifest, "rust-path-v1::make_pair").contains(&"call".into()));
    assert!(body_terminator_kinds(&manifest, "rust-path-v1::differ").contains(&"call_ne".into()));
    let overridden = body_terminator_kinds(&manifest, "rust-path-v1::overridden");
    assert!(overridden.contains(&"call".into()), "{overridden:?}");
    assert!(!overridden.contains(&"call_ne".into()), "{overridden:?}");
    assert!(
        body_terminator_kinds(&manifest, "rust-path-v1::array_ne").contains(&"core_call".into())
    );
    // Every call names the captured body it executes.
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let helper_index =
        bodies.iter().position(|body| body["identity"] == "rust-path-v1::helper").unwrap();
    let make_pair =
        bodies.iter().find(|body| body["identity"] == "rust-path-v1::make_pair").unwrap();
    assert!(
        make_pair["blocks"].as_array().unwrap().iter().any(|block| {
            block["terminator"]["kind"] == "call" && block["terminator"]["callee"] == helper_index
        }),
        "{make_pair}"
    );
}

#[test]
fn profile_v2_refuses_unsupported_structs_and_calls() {
    for (name, source, expected) in [
        (
            "generic-struct-nested-ref-field",
            "pub struct W<'a, T: Copy>(pub &'a &'a T);\npub fn selected(w: W<'_, u8>) -> u8 { **w.0 }\n",
            "outside the Profile v2 owned data fragment",
        ),
        (
            "nested-ref-struct",
            "pub struct R<'a>(pub &'a &'a u8);\npub fn selected(r: R<'_>) -> u8 { **r.0 }\n",
            "outside the Profile v2 owned data fragment: R<",
        ),
        (
            "unsafecell-struct",
            "pub struct C(pub core::cell::UnsafeCell<u8>);\npub fn selected(c: C) -> u8 { 0 }\n",
            "interior-mutable",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let reason = failure["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            reason.contains(expected),
            "{name}: expected unsupported[0].reason containing {expected:?}, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_captures_bounded_local_generic_struct() {
    let fixture =
        Capture::new(b"pub struct W<T: Copy>(pub T);\npub fn selected(w: W<u8>) -> u8 { w.0 }\n");
    let output = fixture.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let captured = status(&output);
    assert_eq!(captured["status"], "captured", "{captured}");
}

#[test]
fn profile_v2_admits_packed_structs() {
    let fixture = Capture::new(
        b"#[repr(packed)]\n\
          pub struct PackedRust { pub a: u8, pub b: u32 }\n\
          #[repr(C, packed)]\n\
          pub struct PackedC { pub a: u8, pub b: u32 }\n\
          #[repr(C, packed(2))]\n\
          pub struct Packed2 { pub a: u8, pub b: u32 }\n\
          pub fn selected(mut p: PackedC, p2: &mut Packed2, pr: PackedRust, s: &[PackedC]) -> u32 {\n\
              p.b = p.b.wrapping_add(p.a as u32);\n\
              let pa: &u8 = &p.a;\n\
              p2.b = p2.b.wrapping_add(p2.a as u32);\n\
              let head = if s.len() == 0 { 0 } else { s[0].b };\n\
              p.b.wrapping_add(p2.b).wrapping_add(pr.b).wrapping_add(*pa as u32).wrapping_add(head)\n\
          }\n\
          pub unsafe fn raw_packed(p: *mut PackedC) -> u32 {\n\
              let b_ptr: *mut u32 = unsafe { &raw mut (*p).b };\n\
              let v = unsafe { core::ptr::read_unaligned(b_ptr) };\n\
              unsafe { core::ptr::write_unaligned(b_ptr, v.wrapping_add(1)) };\n\
              unsafe { (*p).b }\n\
          }\n\
          pub fn mut_packed_slice(s: &mut [PackedC], idx: usize) -> u32 {\n\
              s[idx].b = s[idx].b.wrapping_add(s[idx].a as u32);\n\
              s[idx].b\n\
          }\n",
    );
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let selected =
        bodies.iter().find(|b| b["identity"] == "rust-path-v1::selected").expect("selected body");
    let local_tys = selected["local_tys"].as_array().unwrap();
    // Argument 1: `PackedC` (`size = 5`, `align_log2 = 0`, offsets `[0, 1]`).
    assert_eq!(local_tys[1]["kind"], "struct");
    assert_eq!(local_tys[1]["layout"]["size"], 5);
    assert_eq!(local_tys[1]["layout"]["align_log2"], 0);
    assert_eq!(local_tys[1]["layout"]["field_offsets"], serde_json::json!([0, 1]));
    // Argument 2: `&mut Packed2` (`size = 6`, `align_log2 = 1`,
    // `field_offsets = [0, 2]`).
    assert_eq!(local_tys[2]["kind"], "ref");
    assert_eq!(local_tys[2]["pointee"]["kind"], "struct");
    assert_eq!(local_tys[2]["pointee"]["layout"]["size"], 6);
    assert_eq!(local_tys[2]["pointee"]["layout"]["align_log2"], 1);
    assert_eq!(local_tys[2]["pointee"]["layout"]["field_offsets"], serde_json::json!([0, 2]));
    // Argument 3: `PackedRust` (`size = 5`, `align_log2 = 0`).
    assert_eq!(local_tys[3]["kind"], "struct");
    assert_eq!(local_tys[3]["layout"]["size"], 5);
    assert_eq!(local_tys[3]["layout"]["align_log2"], 0);
    assert!(
        bodies.iter().any(|b| b["identity"] == "rust-path-v1::raw_packed"),
        "missing raw_packed body: {manifest}"
    );
    assert!(
        bodies.iter().any(|b| b["identity"] == "rust-path-v1::mut_packed_slice"),
        "missing mut_packed_slice body: {manifest}"
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.MirTy.struct_"), "{lean}");
}

#[test]
fn profile_v2_refuses_recursive_structs_without_overflow() {
    // Structs that reach themselves through a pointer, or through a handle in
    // a shape other than a direct `Box<Self>`/`Vec<Self>` field, must fail
    // closed under both `--select` and `--scope=crate` instead of recursing
    // without bound.
    let sources: [(&str, &[u8]); 4] = [
        (
            "self-raw-pointer",
            b"pub struct Node { pub next: *const Node, pub v: u8 }\n\
              pub fn selected(n: &Node) -> u8 { n.v }\n",
        ),
        (
            "self-static-ref",
            b"pub struct Node { pub next: &'static Node, pub v: u8 }\n\
              pub fn selected(n: &Node) -> u8 { n.v }\n",
        ),
        (
            "self-pointer-in-tuple",
            b"pub struct Node { pub link: (*const Node, u8) }\n\
              pub fn selected(n: &Node) -> u8 { n.link.1 }\n",
        ),
        (
            "mutual-raw-pointer",
            b"pub struct A { pub b: *const B, pub v: u8 }\n\
              pub struct B { pub a: *const A }\n\
              pub fn selected(a: &A) -> u8 { a.v }\n",
        ),
    ];
    for (name, source) in sources {
        let selected = Capture::new(source);
        let output = selected.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("outside the Profile v2 data fragment")
                || failure.to_string().contains("outside the Profile v2 owned data fragment")
                || failure.to_string().contains("recursive struct"),
            "{name}: {failure}"
        );
        selected.assert_no_capture_artifacts();

        let crate_scope = Capture::new(source);
        let output = crate_scope.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name} (crate): {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name} (crate): {failure}");
        crate_scope.assert_no_capture_artifacts();
    }

    // Recursion through an owning handle other than a direct `Box<Self>` or
    // `Vec<Self>` field (`Trusted.MirSemantics.recTyWfV2`), and mutual
    // recursion, must hit the re-entry checks instead.
    let heap_sources: [(&str, &[u8], &str); 3] = [
        (
            "self-boxed-slice",
            b"pub struct Tree { pub children: Box<[Tree]>, pub v: u8 }\n\
              pub fn selected(t: &Tree) -> u8 { t.v }\n",
            "recursive struct types are unsupported except through a direct",
        ),
        (
            "self-vec-option",
            b"pub struct Tree { pub children: Vec<Option<Tree>>, pub v: u8 }\n\
              pub fn selected(t: &Tree) -> u8 { t.v }\n",
            "recursive struct types are unsupported except through a direct",
        ),
        (
            "mutual-option-box",
            b"pub struct A { pub b: Option<Box<B>>, pub v: u8 }\n\
              pub struct B { pub a: Option<Box<A>>, pub v: u8 }\n\
              pub fn selected(a: &A) -> u8 { a.v }\n",
            "mutually recursive struct types are unsupported",
        ),
    ];
    for (name, source, needle) in heap_sources {
        let selected = Capture::new(source);
        let output = selected.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        selected.assert_no_capture_artifacts();

        let crate_scope = Capture::new(source);
        let output = crate_scope.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name} (crate): {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name} (crate): {failure}");
        crate_scope.assert_no_capture_artifacts();
    }
}

/// Collect every `rec_adt` type object (`Trusted.MirAst.MirTy.recAdt`) in a
/// capture manifest, keyed by binder id.
fn collect_rec_adts(v: &Value, out: &mut Vec<(u64, Value)>) {
    match v {
        Value::Object(map) => {
            if map.get("kind").and_then(Value::as_str) == Some("rec_adt") {
                out.push((map["id"].as_u64().expect("rec_adt id"), v.clone()));
            }
            for child in map.values() {
                collect_rec_adts(child, out);
            }
        }
        Value::Array(items) => {
            for child in items {
                collect_rec_adts(child, out);
            }
        }
        _ => {}
    }
}

/// A tuple that owns a heap buffer has no `.tuple` memory layout, so capture
/// lowers it to a struct with `rustc`'s field offsets, keeping its fields in
/// source order (`.1` stays the second element even where `rustc` places it
/// first), and keys it by that layout, so every occurrence is the same term.
/// A reference inside such a tuple, or a recursive occurrence, fails closed.
#[test]
fn profile_v2_lowers_heap_owning_tuples_to_layout_structs() {
    let src = br#"
        pub struct Node {
            pub id: u64,
            pub parent: Option<Box<Node>>,
        }

        pub struct Bounds {
            pub entries: Vec<(Node, u64)>,
        }

        pub fn count(b: &Bounds) -> usize {
            b.entries.len()
        }

        pub fn count_again(b: &Bounds) -> usize {
            b.entries.len()
        }

        pub fn second_len(t: &(u8, Vec<u8>, u16)) -> usize {
            t.1.len()
        }

        pub fn make_triple(a: u8, v: Vec<u8>, b: u16) -> (u8, Vec<u8>, u16) {
            (a, v, b)
        }

        pub fn make_ref_pair(a: &u8, b: u16) -> (&u8, u16) {
            (a, b)
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);
    let offsets = |s: &Value| s["layout"]["field_offsets"].clone();
    // `(Node, u64)`: rustc's 24-byte layout, `Node` at 0 and the `u64` at 16.
    let pair: Vec<&Value> = structs
        .iter()
        .filter(|s| {
            s["fields"].as_array().is_some_and(|f| f.len() == 2 && f[0]["kind"] == "rec_adt")
        })
        .collect();
    assert!(!pair.is_empty(), "{manifest}");
    for s in &pair {
        assert_eq!(*s, pair[0], "tuple struct is not canonical");
        assert_eq!(s["layout"]["size"], 24, "{s}");
        assert_eq!(offsets(s), serde_json::json!([0, 16]), "{s}");
    }
    // `(u8, Vec<u8>, u16)`: rustc puts the `Vec` first, but it stays field 1.
    let triple = structs
        .iter()
        .find(|s| s["fields"].as_array().is_some_and(|f| f.len() == 3))
        .unwrap_or_else(|| panic!("{manifest}"));
    assert_eq!(triple["fields"][1]["kind"], "vec", "{triple}");
    assert_eq!(offsets(triple), serde_json::json!([24, 0, 26]), "{triple}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("[24, 0, 26]"), "{lean}");
    // Building the triple builds that struct; a tuple holding a reference
    // stays built as a tuple.
    let triple_ty = ty_def_named(&lean, "[24, 0, 26]");
    assert!(
        lean.lines().any(|l| l.contains("Rvalue.aggregateStruct") && l.contains(&triple_ty)),
        "{lean}"
    );
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateTuple"), "{lean}");

    for (name, source, needle) in [
        (
            "ref-in-heap-tuple",
            &b"pub fn f(t: &(&u8, Vec<u8>)) -> usize { t.1.len() }\n"[..],
            "outside the Profile v2",
        ),
        (
            "recursive-in-tuple",
            &b"pub struct T { pub kids: Vec<(Box<T>, u8)> }\n\
               pub fn f(t: &T) -> usize { t.kids.len() }\n"[..],
            "recursive occurrence inside the tuple",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// Every inhabited non-empty owned-data tuple (primitives, scalar `Option`s,
/// enums, structs) is lowered to a layout-verified synthetic struct so it can
/// appear behind references or as an `Option`/`Result` payload, as in
/// `Option<(usize, u8, VerifierLogEvent)>`. A tuple holding a reference stays
/// `.tuple`, and an `(int, bool)` checked-arithmetic pair stays
/// `.overflow_pair`.
#[test]
fn profile_v2_lowers_owned_data_tuples_to_layout_structs() {
    let src = br#"
        #[derive(Clone, Copy)]
        pub enum Kind { A, B }

        pub struct P { pub x: u32 }

        pub struct Log {
            pub last: Option<(usize, u8, Kind)>,
            pub pair: (P, u16),
        }

        pub fn last_kind_is_some(l: &Log) -> bool {
            l.last.is_some()
        }

        pub fn prims(a: u8, b: u16) -> u16 {
            let t = (a, b);
            t.1
        }

        pub fn with_ref(a: &u8, b: u8) -> u8 {
            let t = (a, b);
            *t.0 + t.1
        }

        pub fn opt_pair(a: bool, b: Option<u64>) -> bool {
            let t = (a, b);
            t.0
        }

        pub fn overflow_pair(a: u32, b: u32) -> bool {
            a.overflowing_add(b).1
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);
    // `(usize, u8, Kind)` and `(P, u16)` are lowered.
    assert!(
        structs.iter().any(|s| s["fields"]
            .as_array()
            .is_some_and(|f| { f.len() == 3 && f[2]["kind"] == "enum" })),
        "{manifest}"
    );
    assert!(
        structs.iter().any(|s| s["fields"]
            .as_array()
            .is_some_and(|f| { f.len() == 2 && f[0]["kind"] == "struct" })),
        "{manifest}"
    );
    // `(u8, u16)` and `(bool, Option<u64>)` are owned-data tuples lowered to
    // layout structs; `(&u8, u8)` stays `.tuple` and `(u32, bool)` stays
    // `.overflow_pair`.
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"))
    };
    for name in ["prims", "opt_pair"] {
        let tys = body(name)["local_tys"].as_array().unwrap();
        assert!(tys.iter().any(|t| t["kind"] == "struct"), "{name}: {tys:?}");
        assert!(tys.iter().all(|t| t["kind"] != "tuple"), "{name}: {tys:?}");
    }
    for (name, kind) in [("with_ref", "tuple"), ("overflow_pair", "overflow_pair")] {
        let tys = body(name)["local_tys"].as_array().unwrap();
        assert!(tys.iter().any(|t| t["kind"] == kind), "{name}: {tys:?}");
        assert!(tys.iter().all(|t| t["kind"] != "struct"), "{name}: {tys:?}");
    }
}

/// Self-recursive structs reached through a direct `Box<Self>`,
/// `Option<Box<Self>>`, or `Vec<Self>` field capture as the closed
/// `MirTy.recAdt id defn` with `MirTy.recSelf id` back edges. Every
/// occurrence of a struct, in any body or nested as a field of another
/// recursive struct, is the same term, so `MirTy.beq` is type equality.
#[test]
fn profile_v2_captures_self_recursive_structs_canonically() {
    let src = br#"
        pub struct Node {
            pub id: u64,
            pub parent: Option<Box<Node>>,
        }

        impl Node {
            pub fn id(&self) -> u64 {
                self.id
            }

            pub fn parent(&self) -> &Option<Box<Node>> {
                &self.parent
            }

            pub fn leaf(id: u64) -> Node {
                Node { id, parent: None }
            }
        }

        pub struct List {
            pub v: u8,
            pub next: Box<List>,
        }

        pub fn list_v(l: &List) -> u8 {
            l.v
        }

        pub struct Tree {
            pub v: u8,
            pub children: Vec<Tree>,
        }

        pub fn tree_children(t: &Tree) -> &Vec<Tree> {
            &t.children
        }

        pub struct Outer {
            pub inner: Node,
            pub next: Option<Box<Outer>>,
        }

        pub fn outer_inner_id(o: &Outer) -> u64 {
            o.inner.id
        }

        pub struct Forest {
            pub kids: Vec<Box<Forest>>,
        }

        pub fn forest_kids(f: &Forest) -> &Vec<Box<Forest>> {
            &f.kids
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "self-recursive structs should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    for needle in ["MirTy.recAdt", "MirTy.recSelf"] {
        assert!(lean.contains(needle), "missing {needle} in Captured.lean:\n{lean}");
    }
    let mut binders = Vec::new();
    collect_rec_adts(&fixture.manifest(), &mut binders);
    let ids: std::collections::BTreeSet<u64> = binders.iter().map(|(id, _)| *id).collect();
    // `Node`, `List`, `Tree`, `Outer`, and `Forest` (whose back edge sits
    // behind two handles) are each recursive.
    assert_eq!(ids.len(), 5, "{binders:?}");
    for (id, term) in &binders {
        let first = &binders.iter().find(|(other, _)| other == id).unwrap().1;
        assert_eq!(term, first, "binder {id} is not canonical");
    }
    // `Node` occurs on its own and also nested, closed, as a field of
    // `Outer`'s definition; both occurrences are the same term.
    let nested: Vec<u64> = binders
        .iter()
        .flat_map(|(_, t)| t["defn"]["fields"].as_array().cloned().unwrap_or_default())
        .filter(|f| f["kind"] == "rec_adt")
        .map(|f| f["id"].as_u64().unwrap())
        .collect();
    assert_eq!(nested.len(), 1, "{binders:?}");
    let node_id = nested[0];
    assert!(binders.iter().filter(|(id, _)| *id == node_id).count() >= 3, "{binders:?}");
}

#[test]
fn profile_v2_captures_unit_tuple_aggregate() {
    let fixture = Capture::new(
        b"pub fn make_unit() -> () {\n\
              let x: () = ();\n\
              x\n\
          }\n\
          pub fn write_unit(p: &mut ()) {\n\
              *p = ();\n\
          }\n\
          pub fn tuple_with_unit(x: u32) -> (u32, ()) {\n\
              (x, ())\n\
          }\n\
          pub fn option_unit(b: bool) -> Option<()> {\n\
              if b { Some(()) } else { None }\n\
          }\n\
          pub fn array_unit() -> [(); 2] {\n\
              [(), ()]\n\
          }\n",
    );
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(fixture.manifest()["program"]["mir_profile_version"], 2);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("(Trusted.MirAst.Rvalue.aggregateTuple [])"), "{lean}");
}

/// Captures field assignment on an immediate self-recursive struct local
/// (`mut n: Node; n.id = 42; n`) and `Option<Vec<u8>>` `None`/`Some(v)`
/// construction under `--panic=abort`.
#[test]
fn captures_rec_struct_field_assign_and_option_vec_aggregates() {
    let src = b"\
        extern crate alloc;\n\
        use alloc::boxed::Box;\n\
        use alloc::vec::Vec;\n\
        pub struct Node { pub id: u64, pub next: Option<Box<Node>> }\n\
        pub fn with_id(mut n: Node) -> Node { n.id = 42; n }\n\
        pub fn none_vec() -> Option<Vec<u8>> { None }\n\
        pub fn some_vec(v: Vec<u8>) -> Option<Vec<u8>> { Some(v) }\n";
    let cap = Capture::new(src);
    let out = cap.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "rec struct field write and Option<Vec<u8>> capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = cap.lean_source();
    assert!(lean.contains("MirTy.recAdt"), "{lean}");
    assert!(lean.contains("Rvalue.aggregateOption"), "{lean}");
}

#[test]
fn captures_rec_adt_rodata_consts() {
    let src = br#"
pub enum Node {
    Unknown,
    Child(Box<Node>),
    Owned(Vec<u8>),
}

pub const DEFAULT_NODE: Node = Node::Unknown;
pub const DEFAULT_NODE_REF: &Node = &Node::Unknown;
pub const OPT_RES: Result<Option<u32>, ()> = Ok(Some(5));

pub fn probe(pick: bool) -> u8 {
    let n = DEFAULT_NODE;
    let r = if pick { DEFAULT_NODE_REF } else { &n };
    let extra = match OPT_RES {
        Ok(Some(_)) => 0,
        _ => 2,
    };
    match r {
        Node::Unknown => extra,
        Node::Child(_) | Node::Owned(_) => 1,
    }
}
"#;
    let good = Capture::new(src);
    let out = good
        .command()
        .arg("--panic=abort")
        .arg("--select=probe")
        .output()
        .expect("capture RecAdt rodata consts in closed Profile v2");
    assert_eq!(out.status.code(), Some(0), "expected capture success: {out:?}");
    let env = status(&out);
    assert_eq!(env["status"], "captured", "{env}");
    let captured_lean = good.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(lean_text.contains("ConstLit.rodataBytes"), "{lean_text}");
    assert!(lean_text.contains("ConstLit.rodataRef"), "{lean_text}");
    assert!(compile_captured_lean_if_trusted_sources_present(&captured_lean));

    // Selecting a heap-owning variant (`Vec::new()`) of a recursive payload
    // enum constant, or a raw pointer into recursive enum `.rodata`, must fail
    // closed at capture time.
    for (name, bad_src) in [
        (
            "heap-variant",
            br#"
pub enum Node {
    Unknown,
    Child(Box<Node>),
    Owned(Vec<u8>),
}
pub const BAD_NODE: Node = Node::Owned(Vec::new());
pub fn bad() -> Node { BAD_NODE }
"# as &[u8],
        ),
        (
            "raw-ptr-rodata",
            br#"
pub enum Node {
    Unknown,
    Child(Box<Node>),
}
pub const BAD_RAW: *const Node = &Node::Unknown;
pub fn bad() -> *const Node { BAD_RAW }
"#,
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad.command().arg("--panic=abort").arg("--select=bad").output().unwrap();
        assert_ne!(bad_out.status.code(), Some(0), "{name}: expected refusal");
        let bad_env = status(&bad_out);
        assert_eq!(bad_env["status"], "unsupported", "{name}: {bad_env}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn tree_borrows_v3_admits_unsafe_cell_and_emits_freeze_maps() {
    let src = br#"
use core::cell::{Cell, UnsafeCell};

#[repr(C)]
pub struct Mixed {
    pub frozen: u32,
    pub cell: UnsafeCell<u32>,
}

#[repr(C)]
pub struct PaddedMixed {
    pub tag: u8,
    pub cell: UnsafeCell<u32>,
}

#[repr(transparent)]
pub struct ZcCellWrap(pub UnsafeCell<u32>);

pub fn uc_write_shared(c: &UnsafeCell<u32>, v: u32) -> u32 {
    unsafe {
        *c.get() = v;
        *c.get()
    }
}

pub fn uc_lifecycle(x: u32) -> u32 {
    let mut c = UnsafeCell::new(x);
    *c.get_mut() = x.wrapping_add(1);
    let p = UnsafeCell::raw_get(&raw const c);
    unsafe { *p = (*p).wrapping_add(2); }
    c.into_inner()
}

pub fn mixed_write(m: &Mixed, v: u32) -> u32 {
    unsafe {
        *m.cell.get() = v;
        m.frozen.wrapping_add(*m.cell.get())
    }
}

pub fn padded_mixed_read(m: &PaddedMixed) -> u32 {
    unsafe { (m.tag as u32).wrapping_add(*m.cell.get()) }
}

pub fn tuple_write(p: &(u32, UnsafeCell<u32>), v: u32) -> u32 {
    unsafe {
        *p.1.get() = v;
        p.0.wrapping_add(*p.1.get())
    }
}

pub fn slice_cells_write(s: &[UnsafeCell<u32>], v: u32) -> u32 {
    unsafe {
        *s[0].get() = v;
        *s[0].get()
    }
}

pub fn cell_roundtrip(c: &Cell<u32>, v: u32) -> u32 {
    let old = c.replace(v);
    c.set(old.wrapping_add(v));
    c.get()
}

pub fn zc_wrap_write(w: &ZcCellWrap, v: u32) -> u32 {
    unsafe {
        *w.0.get() = v;
        *w.0.get()
    }
}

pub fn freeze_read_only(x: &u32) -> u32 {
    *x
}
"#;
    let good = Capture::new(src);
    let mut cmd = good.command();
    cmd.arg("--experimental-tree-borrows").arg("--panic=abort");
    for name in [
        "uc_write_shared",
        "uc_lifecycle",
        "mixed_write",
        "padded_mixed_read",
        "tuple_write",
        "slice_cells_write",
        "cell_roundtrip",
        "zc_wrap_write",
        "freeze_read_only",
    ] {
        cmd.arg(format!("--select={name}"));
    }
    let out = cmd.output().expect("capture UnsafeCell/Cell under TreeBorrowsV3");
    assert_eq!(
        out.status.code(),
        Some(0),
        "expected TB capture success:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let env = status(&out);
    assert_eq!(env["status"], "captured", "{env}");

    let cap_doc: serde_json::Value =
        serde_json::from_slice(&std::fs::read(good.output.join("capture.json")).unwrap()).unwrap();
    assert_eq!(cap_doc["program"]["mir_profile_version"], 3);
    assert_eq!(cap_doc["configuration"]["experimental_tree_borrows"], true);

    let bodies = cap_doc["program"]["bodies"].as_array().unwrap();
    let body_by_name = |name: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body {name}"))
    };

    // `&UnsafeCell<u32>` local 1 is uniformly unfrozen (`is_freeze: false`,
    // empty `freeze_spans`).
    let uc_facts = body_by_name("uc_write_shared")["tb_local_facts"].as_array().unwrap();
    let uc_param1 = uc_facts.iter().find(|e| e[0] == 1).expect("param 1 facts");
    assert_eq!(uc_param1[1]["is_freeze"], false);
    assert!(uc_param1[1].get("freeze_spans").is_none());

    // `&Mixed` local 1 has exact per-byte freeze spans: [0..4) frozen,
    // [4..8) unfrozen.
    let mixed_facts = body_by_name("mixed_write")["tb_local_facts"].as_array().unwrap();
    let mixed_param1 = mixed_facts.iter().find(|e| e[0] == 1).expect("mixed param 1 facts");
    assert_eq!(mixed_param1[1]["is_freeze"], false);
    assert_eq!(
        mixed_param1[1]["freeze_spans"],
        serde_json::json!([
            {"offset": 0, "size": 4, "frozen": true},
            {"offset": 4, "size": 4, "frozen": false}
        ])
    );

    // `&PaddedMixed` local 1 treats leading u8 + 3 padding bytes [0..4) as
    // frozen and [4..8) as unfrozen.
    let pad_facts = body_by_name("padded_mixed_read")["tb_local_facts"].as_array().unwrap();
    let pad_param1 = pad_facts.iter().find(|e| e[0] == 1).expect("padded param 1 facts");
    assert_eq!(
        pad_param1[1]["freeze_spans"],
        serde_json::json!([
            {"offset": 0, "size": 4, "frozen": true},
            {"offset": 4, "size": 4, "frozen": false}
        ])
    );

    // `&[UnsafeCell<u32>]` is uniformly unfrozen across dynamic slice length.
    let slice_facts = body_by_name("slice_cells_write")["tb_local_facts"].as_array().unwrap();
    let slice_param1 = slice_facts.iter().find(|e| e[0] == 1).expect("slice param 1 facts");
    assert_eq!(slice_param1[1]["is_freeze"], false);
    assert!(slice_param1[1].get("freeze_spans").is_none());

    let captured_lean = good.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(lean_text.contains("public import Trusted.MirSemantics.State"));
    assert!(lean_text.contains("def tbProgramMeta : Trusted.MirSemantics.TbProgramMeta :="));
    assert!(lean_text.contains("CoreCallOp.unsafeCellGet"));
    assert!(lean_text.contains("CoreCallOp.cellReplace"));

    // Verify `Body.tbMeta` is emitted directly on `!Freeze` captured bodies
    // (and omitted on ordinary `Freeze` bodies).
    let body_idx_of = |name: &str| {
        bodies
            .iter()
            .position(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body index for {name}"))
    };
    let body_lean_slice = |idx: usize| -> &str {
        let header = format!("def body_{idx} : Trusted.MirAst.Body :=");
        let start = lean_text.find(&header).unwrap_or_else(|| panic!("missing {header}"));
        let rest = &lean_text[start + header.len()..];
        let end_rel = rest
            .find("\ndef body_")
            .or_else(|| rest.find("\ndef program :"))
            .unwrap_or(rest.len());
        &lean_text[start..start + header.len() + end_rel]
    };
    let uc_body_lean = body_lean_slice(body_idx_of("uc_write_shared"));
    assert!(
        uc_body_lean.contains("tbMeta := { localFacts := [(1, { isFreeze := false,"),
        "expected Body.tbMeta on uc_write_shared:\n{uc_body_lean}"
    );
    let mixed_body_lean = body_lean_slice(body_idx_of("mixed_write"));
    assert!(
        mixed_body_lean.contains("tbMeta := { localFacts := [(1, { isFreeze := false,")
            && mixed_body_lean.contains(
                "freezeSpans := [{ offset := 0, size := 4, frozen := true }, \
                 { offset := 4, size := 4, frozen := false }]"
            ),
        "expected Body.tbMeta with freezeSpans on mixed_write:\n{mixed_body_lean}"
    );
    let freeze_body_lean = body_lean_slice(body_idx_of("freeze_read_only"));
    assert!(
        !freeze_body_lean.contains("tbMeta :="),
        "expected Freeze body to omit Body.tbMeta:\n{freeze_body_lean}"
    );

    // Fail-closed negative capture checks under `--experimental-tree-borrows`:
    // 1. Composite local holding `&UnsafeCell<u32>` is refused until per-field
    //    TbTypeMeta lands.
    // 2. Slice of partially-frozen `!Freeze` elements
    //    `&[(u32, UnsafeCell<u32>)]` is refused.
    for (name, bad_src, expected) in [
        (
            "composite-ref-to-unsafecell",
            br#"
use core::cell::UnsafeCell;
pub fn bad(pair: (&UnsafeCell<u32>, &u32)) -> u32 { *pair.1 }
"# as &[u8],
            "TbTypeMeta",
        ),
        (
            "mixed-slice-unsafecell",
            br#"
use core::cell::UnsafeCell;
pub fn bad(s: &[(u32, UnsafeCell<u32>)]) -> usize { s.len() }
"# as &[u8],
            "partially-frozen",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad
            .command()
            .arg("--experimental-tree-borrows")
            .arg("--select=bad")
            .output()
            .unwrap();
        assert_ne!(bad_out.status.code(), Some(0), "{name}: expected refusal");
        let bad_env = status(&bad_out);
        assert_eq!(bad_env["status"], "unsupported", "{name}: {bad_env}");
        let reason = bad_env["unsupported"][0]["reason"].as_str().unwrap_or("");
        assert!(reason.contains(expected), "{name}: expected {expected:?} in {bad_env}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_admits_phantom_data_zst_and_preserves_unpin_freeze_refusals() {
    let src = br#"
        extern crate alloc;
        use alloc::boxed::Box;
        use alloc::vec::Vec;
        use core::cell::UnsafeCell;
        use core::marker::PhantomData;

        pub struct WithCellMarker {
            pub a: u8,
            pub _p: PhantomData<UnsafeCell<u8>>,
        }

        pub struct WithMutPtrMarker {
            pub a: u32,
            pub _p: PhantomData<*mut u8>,
        }

        pub struct WithMutRefMarker<'a> {
            pub a: u16,
            pub _p: PhantomData<&'a mut u8>,
        }

        pub struct WithDropAndMarker {
            pub v: Vec<u8>,
            pub _p: PhantomData<Box<u8>>,
        }

        pub fn read_cell_marker(s: WithCellMarker) -> u8 {
            s.a
        }

        pub fn make_cell_marker_from_arg(a: u8, _p: PhantomData<UnsafeCell<u8>>) -> WithCellMarker {
            WithCellMarker { a, _p }
        }

        pub fn make_cell_marker_const(a: u8) -> WithCellMarker {
            const PD: PhantomData<UnsafeCell<u8>> = PhantomData;
            WithCellMarker { a, _p: PD }
        }

        pub fn read_mut_ptr_marker(s: &WithMutPtrMarker) -> u32 {
            s.a
        }

        pub fn read_mut_ref_marker<'a>(s: &WithMutRefMarker<'a>) -> u16 {
            s.a
        }

        pub fn drop_with_marker(s: WithDropAndMarker) -> usize {
            s.v.len()
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        out.status.success(),
        "PhantomData structs should capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"))
    };
    let cell_ty = &body("read_cell_marker")["local_tys"][1];
    assert_eq!(cell_ty["kind"], "struct", "{cell_ty}");
    assert_eq!(cell_ty["layout"]["size"], 1, "{cell_ty}");
    assert_eq!(cell_ty["layout"]["align_log2"], 0, "{cell_ty}");
    assert_eq!(cell_ty["fields"][1]["kind"], "unit", "{cell_ty}");

    let ptr_ty = &body("read_mut_ptr_marker")["local_tys"][1]["pointee"];
    assert_eq!(ptr_ty["kind"], "struct", "{ptr_ty}");
    assert_eq!(ptr_ty["fields"][1]["kind"], "unit", "{ptr_ty}");

    let lt_ty = &body("read_mut_ref_marker")["local_tys"][1]["pointee"];
    assert_eq!(lt_ty["kind"], "struct", "{lt_ty}");
    assert_eq!(lt_ty["fields"][1]["kind"], "unit", "{lt_ty}");

    let lean = fixture.lean_source();
    assert!(lean.contains("Trusted.MirAst.MirTy.unit"), "{lean}");

    // Negative cases: `!Unpin` (`PhantomPinned`) and real `UnsafeCell` under
    // sequential Profile v2 must still fail closed.
    for (name, extra_args, bad_src, expected) in [
        (
            "struct-phantom-pinned",
            &["--select=selected"][..],
            br#"
                use core::marker::{PhantomData, PhantomPinned};
                pub struct Pinned { pub a: u8, pub _p: PhantomData<PhantomPinned> }
                pub fn selected(p: Pinned) -> u8 { p.a }
            "# as &[u8],
            "!Unpin",
        ),
        (
            "struct-phantom-pinned-tb",
            &["--experimental-tree-borrows", "--select=selected"][..],
            br#"
                use core::marker::{PhantomData, PhantomPinned};
                pub struct Pinned { pub a: u8, pub _p: PhantomData<PhantomPinned> }
                pub fn selected(p: Pinned) -> u8 { p.a }
            "# as &[u8],
            "!Unpin",
        ),
        (
            "standalone-phantom-pinned",
            &["--select=selected"][..],
            br#"
                use core::marker::{PhantomData, PhantomPinned};
                pub fn selected(_p: PhantomData<PhantomPinned>) -> u8 { 0 }
            "# as &[u8],
            "!Unpin",
        ),
        (
            "real-unsafe-cell-seq",
            &["--select=selected"][..],
            br#"
                use core::cell::UnsafeCell;
                pub struct RealCell { pub a: u8, pub c: UnsafeCell<u8> }
                pub fn selected(c: RealCell) -> u8 { c.a }
            "# as &[u8],
            "interior-mutable",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad.command().args(extra_args).arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        let reason = fail["unsupported"][0]["reason"].as_str().unwrap_or("");
        assert!(reason.contains(expected), "{name}: expected {expected:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn tree_borrows_v3_captures_nested_reference_structs_and_ref_ref_signatures() {
    // Shapes modeled on the zlib-rs inflate state: `InflateStream.state` is a
    // `&mut State`, and `State.head` is an `Option<&mut gz_header>`, which
    // Tree Borrows capture lowers to a null-niche payload enum.
    let src = br#"
pub struct GzHeader { pub done: i32, pub text: i32 }
pub struct State<'a> { pub head: Option<&'a mut GzHeader>, pub have: usize }
pub struct InflateStream<'a> { pub state: &'a mut State<'a>, pub avail_in: u32 }

pub fn mark_header_done(strm: &mut InflateStream<'_>) -> usize {
    strm.state.have = 5;
    if let Some(head) = &mut strm.state.head {
        head.done = -1;
    }
    strm.state.have
}

pub fn write_through_ref_ref(p: &mut &mut u64) -> u64 {
    **p = 3;
    **p
}
"#;
    let good = Capture::new(src);
    let out = good
        .command()
        .arg("--experimental-tree-borrows")
        .arg("--panic=abort")
        .arg("--select=mark_header_done")
        .arg("--select=write_through_ref_ref")
        .output()
        .expect("capture nested references under TreeBorrowsV3");
    assert_eq!(
        out.status.code(),
        Some(0),
        "expected TB capture success:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(status(&out)["status"], "captured");
    let cap_doc: serde_json::Value =
        serde_json::from_slice(&std::fs::read(good.output.join("capture.json")).unwrap()).unwrap();
    assert_eq!(cap_doc["program"]["mir_profile_version"], 3);
    let bodies = cap_doc["program"]["bodies"].as_array().unwrap();
    for name in ["mark_header_done", "write_through_ref_ref"] {
        assert!(
            bodies
                .iter()
                .any(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}"))),
            "missing body {name}"
        );
    }

    // Profile v2 refuses both: it admits neither references to structs with
    // reference fields nor `&&T` in signatures.
    for name in ["mark_header_done", "write_through_ref_ref"] {
        let v2 = Capture::new(src);
        let v2_out = v2.command().arg(format!("--select={name}")).output().unwrap();
        assert_ne!(v2_out.status.code(), Some(0), "{name}: expected Profile v2 refusal");
        assert_eq!(status(&v2_out)["status"], "unsupported", "{name}");
        v2.assert_no_capture_artifacts();
    }
}
