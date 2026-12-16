// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fieldless enums, discriminants, enum IDs, payload enums, Option borrows, and
//! uninhabited enums.

use sha2::{Digest, Sha256};

use crate::common::*;

#[test]
fn enum_representations_follow_admitted_zst_and_scalar_tag_rules() {
    let empty_source = b"pub enum Empty {}\npub fn selected(x: Empty) -> u64 { match x {} }\n";
    for crate_scope in [false, true] {
        let fixture = Capture::new(empty_source);
        let mut cmd = if crate_scope {
            let mut cmd = fixture.command();
            cmd.arg("--scope=crate");
            cmd
        } else {
            fixture.selected_command()
        };
        let output = cmd.output().unwrap();
        assert!(output.status.success(), "{output:?}");
        let manifest = fixture.manifest();
        assert_eq!(manifest["program"]["mir_profile_version"], 1, "{manifest}");
        let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
        assert_eq!(ty["kind"], "never", "{ty}");
    }

    let repr_single =
        b"#[repr(isize)]\npub enum ReprSingle { Only = 7 }\npub fn selected(x: ReprSingle) -> isize { match x { ReprSingle::Only => 7 } }\n";
    let fixture = Capture::new(repr_single);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["kind"], "enum", "{ty}");
    assert_eq!(ty["discr_width"], "isize", "{ty}");
    assert_eq!(ty["discr_signed"], true, "{ty}");
    assert_eq!(ty["tag_repr"]["kind"], "scalar", "{ty}");
    assert_eq!(ty["tag_repr"]["width"], "i64", "{ty}");
    assert_eq!(ty["discriminants"], serde_json::json!(["7"]), "{ty}");

    let zst_single =
        b"pub enum Single { Only = 42 }\npub fn selected(x: Single) -> isize { match x { Single::Only => 42 } }\n";
    let fixture = Capture::new(zst_single);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["kind"], "enum", "{ty}");
    assert_eq!(ty["tag_repr"]["kind"], "zero_sized", "{ty}");
    assert_eq!(ty["discriminants"], serde_json::json!(["42"]), "{ty}");

    let repr_u8 = b"#[repr(u8)]\npub enum ExplicitU8 { Ten = 10, Twenty = 20 }\npub fn selected(x: ExplicitU8) -> u8 { match x { ExplicitU8::Ten => 10, ExplicitU8::Twenty => 20 } }\n";
    let fixture = Capture::new(repr_u8);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["kind"], "enum", "{ty}");
    assert_eq!(ty["discr_width"], "i8", "{ty}");
    assert_eq!(ty["discr_signed"], false, "{ty}");
    assert_eq!(ty["tag_repr"]["width"], "i8", "{ty}");
    assert_eq!(ty["discriminants"], serde_json::json!(["10", "20"]), "{ty}");

    let empty_crate = Capture::new(b"");
    let output = empty_crate.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("captured program contains no executable bodies"),
        "{failure}"
    );
    empty_crate.assert_no_capture_artifacts();
}

#[test]
fn negative_isize_enum_discriminants_are_captured_as_64_bit_twos_complement() {
    let source = b"\
        #[repr(isize)]\n\
        pub enum Signed {\n\
            Neg = -1,\n\
            Zero = 0,\n\
            Pos = 1,\n\
        }\n\
        pub fn selected(s: Signed) -> isize {\n\
            match s {\n\
                Signed::Neg => -1,\n\
                Signed::Zero => 0,\n\
                Signed::Pos => 1,\n\
            }\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture.selected_command().output().expect("capture signed repr(isize) enum");
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let discriminants = manifest["program"]["bodies"][0]["local_tys"][1]["discriminants"]
        .as_array()
        .expect("enum discriminants");
    let values: Vec<&str> =
        discriminants.iter().map(|v| v.as_str().expect("decimal string discriminant")).collect();
    assert_eq!(values, vec!["18446744073709551615", "0", "1"]);
    let lean =
        std::fs::read_to_string(fixture.output.join("Captured.lean")).expect("read Captured.lean");
    assert!(
        lean.contains("[18446744073709551615, 0, 1]"),
        "expected 64-bit two's-complement discriminant list in Captured.lean:\n{lean}"
    );
}

#[test]
fn selected_unit_captures_explicit_fieldless_enum_discriminants_and_variant_aggregates() {
    // Default-repr narrow signed enum (`discr = isize`, `tag = i8`): in
    // `selected_unit` scope, `rustc`'s evaluated discriminants record the
    // 64-bit two's-complement discriminant alongside the signed 8-bit tag.
    let default_narrow = b"\
        pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
        pub fn read_discr(v: NarrowSigned) -> isize {\n\
            match v { NarrowSigned::Neg => -1, NarrowSigned::Pos => 1 }\n\
        }\n";
    let fixture = Capture::new(default_narrow);
    let output = fixture.command().arg("--select=read_discr").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("EnumTagRepr.scalar Trusted.MirAst.IntWidth.i8 true"), "{lean}");
    assert!(lean.contains("[18446744073709551615, 1]"), "{lean}");

    // `#[repr(i8)]` fieldless enum records 8-bit signed tag and 8-bit
    // discriminants `[255, 1]`.
    let repr_i8 = b"\
        #[repr(i8)]\n\
        pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
        pub fn read_discr(v: NarrowSigned) -> isize {\n\
            match v { NarrowSigned::Neg => -1, NarrowSigned::Pos => 1 }\n\
        }\n";
    let fixture = Capture::new(repr_i8);
    let output = fixture.command().arg("--select=read_discr").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("EnumTagRepr.scalar Trusted.MirAst.IntWidth.i8 true"), "{lean}");
    assert!(lean.contains("[255, 1]"), "{lean}");

    // 1-variant ZST fieldless enum with explicit discriminant captures cleanly
    // in `selected_unit` scope with `EnumTagRepr.zeroSized`.
    let single_zst = b"\
        pub enum SingleExplicit { Only = 42 }\n\
        pub fn read_discr(v: SingleExplicit) -> isize {\n\
            match v { SingleExplicit::Only => 42 }\n\
        }\n";
    let fixture = Capture::new(single_zst);
    let output = fixture.command().arg("--select=read_discr").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("EnumTagRepr.zeroSized"), "{lean}");
    assert!(lean.contains("[42]"), "{lean}");

    // Constructing a local fieldless enum's variant is
    // `Rvalue.aggregateAdtEnum` at the `.enum` type with the variant index
    // (not the discriminant) and no operands, for a direct tag and for a
    // 1-variant ZST alike.
    let variant_cases: &[(&str, &[u8], &[&str], &str)] = &[
        (
            "direct_narrow_signed_aggregate",
            b"#[repr(i8)]\n\
              pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
              pub fn make() -> NarrowSigned { NarrowSigned::Neg }\n",
            &["--select=make"],
            " 0 [])",
        ),
        (
            "direct_shifted_discr_aggregate",
            b"#[repr(u8)]\n\
              pub enum Shifted { A = 10, B = 20 }\n\
              pub fn make() -> Shifted { Shifted::B }\n",
            &["--select=make"],
            " 1 [])",
        ),
        (
            "direct_single_zst_aggregate",
            b"pub enum Single { Only }\n\
              pub fn make() -> Single { Single::Only }\n",
            &["--scope=crate"],
            " 0 [])",
        ),
    ];
    for (name, source, scope_args, variant) in variant_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().args(*scope_args).output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        let (_, aggregate) = lean
            .split_once("Rvalue.aggregateAdtEnum")
            .unwrap_or_else(|| panic!("{name}: missing aggregate: {lean}"));
        let aggregate = &aggregate[..aggregate
            .find(variant)
            .unwrap_or_else(|| panic!("{name}: expected variant {variant:?}: {lean}"))];
        // The aggregate names the enum's type definition (`abbrev ty_<k>`).
        let rhs = aggregate
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .find(|w| w.starts_with("ty_"))
            .map(|name| ty_def_rhs(&lean, name))
            .unwrap_or_else(|| panic!("{name}: no type definition: {lean}"));
        assert!(rhs.starts_with("(Trusted.MirAst.MirTy.enum "), "{name}: {lean}");
    }

    // Aggregates other than `()`, `core::cmp::Ordering`, admitted structs,
    // payload enums, and local fieldless enums (`AggregateKind::Adt`),
    // including non-local enums, must all fail closed.
    let refused_cases: &[(&str, &[u8], &[&str], &str)] = &[(
        "non_local_enum",
        b"pub fn f(x: core::sync::atomic::Ordering) -> core::sync::atomic::Ordering { x }\n",
        &["--scope=crate"],
        "unsupported type",
    )];
    for (name, source, scope_args, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().args(*scope_args).output().unwrap();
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
fn enum_ids_survive_unrelated_item_insertion() {
    // `EnumTy.id` enters Lean type equality, and reviewed specifications can
    // name it as a literal. Inserting items before the enum moves its compiler
    // index, which the census exposes, but must not move the captured key.
    const ENUM_AND_SELECTED: &str = "pub enum E { A, B }\n\
        pub fn selected(x: E) -> u8 { match x { E::A => 0, E::B => 1 } }\n";
    let capture_ids = |source: &str| {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert!(output.status.success(), "{output:?}");
        let manifest = fixture.manifest();
        let census_index = manifest["census"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| item["path"] == "E")
            .expect("the enum is inventoried")["def_id"]
            .as_u64()
            .unwrap();
        let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
        assert_eq!(ty["kind"], "enum", "{ty}");
        (ty["id"].as_u64().unwrap(), census_index)
    };
    let (before, before_index) = capture_ids(ENUM_AND_SELECTED);
    let inserted = format!(
        "pub enum Inserted {{ X }}\npub struct Other;\npub fn other() {{}}\n{ENUM_AND_SELECTED}"
    );
    let (after, after_index) = capture_ids(inserted.as_str());
    assert_ne!(before_index, after_index, "the insertion must move the DefIndex");
    assert_eq!(before, after);
    // Pin the documented scheme: the first four digest bytes, big-endian.
    let digest = Sha256::digest(b"anneal:enum:v1:rust-path-v1::E");
    let expected = u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]);
    assert_eq!(before, u64::from(expected));
}

#[test]
fn enum_id_collisions_between_distinct_local_enums_are_refused() {
    // Same-named enums in sibling blocks print the same semantic path, so
    // their keys collide although they are distinct types. Whole-crate scope
    // admits every local enum and refuses the collision even when no body uses
    // either enum; selected-unit scope refuses whenever a captured body
    // references the colliding enum.
    let unreferenced_source = b"pub fn selected() -> u64 {\n\
            { enum E { A } }\n\
            { enum E { B } }\n\
            0\n\
        }\n";
    let crate_fixture = Capture::new(unreferenced_source);
    let crate_output = crate_fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(crate_output.status.code(), Some(1), "{crate_output:?}");
    let failure = status(&crate_output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("enum identity collision"), "{failure}");
    crate_fixture.assert_no_capture_artifacts();

    let referenced_source = b"pub fn outer() {\n\
            {\n\
                pub enum E { A, B }\n\
                pub fn selected(x: E) -> u8 { match x { E::A => 0, E::B => 1 } }\n\
            }\n\
            { enum E { C, D } }\n\
        }\n";
    for scope in ["--select=outer::selected", "--scope=crate"] {
        let fixture = Capture::new(referenced_source);
        let output = fixture.command().arg(scope).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{scope}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{scope}: {failure}");
        assert!(failure.to_string().contains("enum identity collision"), "{scope}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn enum_id_collisions_outside_selected_scope_do_not_block_capture() {
    // Macro-expanded `const _: () = { enum ... }` blocks and sibling-block
    // enums elsewhere in a crate share printed paths (`_::CastToWrapper`,
    // `other::E`). Selected-unit capture must ignore collisions that do not
    // enter any captured body while still admitting non-colliding enums used
    // by the selected function.
    let source = b"\
        macro_rules! dup_const_enum {\n\
            () => {\n\
                const _: () = {\n\
                    #[allow(dead_code)]\n\
                    enum CastToWrapper {}\n\
                };\n\
            };\n\
        }\n\
        dup_const_enum!();\n\
        dup_const_enum!();\n\
        #[allow(dead_code)]\n\
        pub fn other() -> u64 {\n\
            { enum E { A } }\n\
            { enum E { B } }\n\
            0\n\
        }\n\
        pub enum Good { X, Y }\n\
        pub fn selected(g: Good) -> u8 {\n\
            match g { Good::X => 1, Good::Y => 2 }\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let ty = &manifest["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["kind"], "enum", "{ty}");
    let digest = Sha256::digest(b"anneal:enum:v1:rust-path-v1::Good");
    let expected = u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]);
    assert_eq!(ty["id"].as_u64().unwrap(), u64::from(expected));
}

#[test]
fn identically_named_enums_in_distinct_modules_capture_with_distinct_ids() {
    let source = b"\
        pub mod a { pub enum E { A } }\n\
        pub mod b { pub enum E { B } }\n\
        pub fn selected(_x: a::E, _y: b::E) -> u8 { 0 }\n";
    for scope in ["--select=selected", "--scope=crate"] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg(scope).output().unwrap();
        assert!(output.status.success(), "{scope}: {output:?}");
        let manifest = fixture.manifest();
        let ty_a = &manifest["program"]["bodies"][0]["local_tys"][1];
        let ty_b = &manifest["program"]["bodies"][0]["local_tys"][2];
        assert_eq!(ty_a["kind"], "enum", "{ty_a}");
        assert_eq!(ty_b["kind"], "enum", "{ty_b}");
        let id_a = ty_a["id"].as_u64().unwrap();
        let id_b = ty_b["id"].as_u64().unwrap();
        assert_ne!(id_a, id_b);
        let digest_a = Sha256::digest(b"anneal:enum:v1:rust-path-v1::a::E");
        let digest_b = Sha256::digest(b"anneal:enum:v1:rust-path-v1::b::E");
        assert_eq!(
            id_a,
            u64::from(u32::from_be_bytes([digest_a[0], digest_a[1], digest_a[2], digest_a[3],]))
        );
        assert_eq!(
            id_b,
            u64::from(u32::from_be_bytes([digest_b[0], digest_b[1], digest_b[2], digest_b[3],]))
        );
    }
}

#[test]
fn over_aligned_enums_capture_as_adt_enum_with_exact_layout_and_drop_fails_closed() {
    // Overaligned fieldless and zero-variant enums (`#[repr(uN, align(N))]`,
    // `#[repr(align(N))]`) have a layout size or alignment larger than their
    // tag, so capture lowers them to Profile v2 `MirTy.adtEnum` with their
    // exact `rustc` size, alignment, tag offset, and uninitialized padding.
    let src = br#"
        #[repr(u8, align(4))]
        #[derive(Copy, Clone)]
        pub enum A4 { X = 0, Y = 1 }

        #[repr(align(8))]
        #[derive(Copy, Clone)]
        pub enum A8 { X, Y }

        #[repr(align(16))]
        #[derive(Copy, Clone)]
        pub enum Z { Only }

        #[repr(u8, align(16))]
        #[derive(Copy, Clone)]
        pub enum SingleTag { Only = 7 }

        #[derive(Copy, Clone)]
        pub enum Empty {}

        #[repr(align(16))]
        #[derive(Copy, Clone)]
        pub struct Align16Zst;

        #[derive(Copy, Clone)]
        pub enum AlignEmpty { A(Align16Zst, Empty) }

        pub const C_A4: A4 = A4::X;

        pub fn match_a4(x: A4) -> u8 { match x { A4::X => 0, A4::Y => 1 } }
        pub fn make_a4() -> A4 { A4::Y }
        pub fn const_a4() -> A4 { C_A4 }
        pub fn match_a8(x: A8) -> u8 { match x { A8::X => 0, A8::Y => 1 } }
        pub unsafe fn ptr_add_a8(p: *const A8) -> *const A8 { unsafe { p.add(1) } }
        pub fn match_z(x: Z) -> u8 { match x { Z::Only => 0 } }
        pub fn match_single_tag(x: SingleTag) -> u8 { match x { SingleTag::Only => 7 } }
        pub fn match_align_empty(x: AlignEmpty) -> u8 { match x { AlignEmpty::A(_, e) => match e {} } }
    "#;
    let fixture = Capture::new(src);
    let output = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"))
    };

    let a4 = &body("match_a4")["local_tys"][1];
    assert_eq!(a4["kind"], "adt_enum", "{a4}");
    assert_eq!(a4["layout"]["size"], 4, "{a4}");
    assert_eq!(a4["layout"]["align_log2"], 2, "{a4}");
    assert_eq!(a4["layout"]["tag_offset"], 0, "{a4}");
    assert_eq!(a4["layout"]["encoding"]["kind"], "direct", "{a4}");
    assert_eq!(a4["layout"]["discriminants"], serde_json::json!(["0", "1"]), "{a4}");

    let a8 = &body("match_a8")["local_tys"][1];
    assert_eq!(a8["kind"], "adt_enum", "{a8}");
    assert_eq!(a8["layout"]["size"], 8, "{a8}");
    assert_eq!(a8["layout"]["align_log2"], 3, "{a8}");
    assert_eq!(a8["layout"]["encoding"]["kind"], "direct", "{a8}");

    let p_a8 = &body("ptr_add_a8")["local_tys"][1];
    assert_eq!(p_a8["kind"], "raw_ptr", "{p_a8}");
    assert_eq!(p_a8["pointee"]["kind"], "adt_enum", "{p_a8}");
    assert_eq!(p_a8["pointee"]["layout"]["size"], 8, "{p_a8}");
    assert_eq!(p_a8["pointee"]["layout"]["align_log2"], 3, "{p_a8}");

    let z = &body("match_z")["local_tys"][1];
    assert_eq!(z["kind"], "adt_enum", "{z}");
    assert_eq!(z["layout"]["size"], 0, "{z}");
    assert_eq!(z["layout"]["align_log2"], 4, "{z}");
    assert_eq!(z["layout"]["encoding"]["kind"], "single", "{z}");
    assert_eq!(z["layout"]["tag_valid_start"], "0", "{z}");

    let st = &body("match_single_tag")["local_tys"][1];
    assert_eq!(st["kind"], "adt_enum", "{st}");
    assert_eq!(st["layout"]["size"], 16, "{st}");
    assert_eq!(st["layout"]["align_log2"], 4, "{st}");
    assert_eq!(st["layout"]["encoding"]["kind"], "direct", "{st}");
    assert_eq!(st["layout"]["discriminants"], serde_json::json!(["7"]), "{st}");

    let ae = &body("match_align_empty")["local_tys"][1];
    assert_eq!(ae["kind"], "adt_enum", "{ae}");
    assert_eq!(ae["layout"]["size"], 0, "{ae}");
    assert_eq!(ae["layout"]["align_log2"], 4, "{ae}");
    assert_eq!(ae["layout"]["encoding"]["kind"], "empty", "{ae}");
    assert_eq!(ae["variants"].as_array().unwrap().len(), 1, "{ae}");

    let mut lean = fixture.lean_source();
    if let Ok(entries) = std::fs::read_dir(fixture.output.join("Captured")) {
        for entry in entries.flatten() {
            if entry.path().extension().is_some_and(|e| e == "lean") {
                lean.push_str(&std::fs::read_to_string(entry.path()).expect("read shard lean"));
            }
        }
    }
    assert!(lean.contains("AdtTagEncoding.empty"), "{lean}");

    // An alignment request that changes nothing keeps the v1 tag layout.
    let fixture = Capture::new(
        b"#[repr(u8, align(1))]\npub enum A1 { X = 0, Y = 1 }\n\
          pub fn selected(x: A1) -> u8 { match x { A1::X => 0, A1::Y => 1 } }\n",
    );
    let output = fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let ty = &fixture.manifest()["program"]["bodies"][0]["local_tys"][1];
    assert_eq!(ty["kind"], "enum", "{ty}");
    assert_eq!(ty["tag_repr"]["width"], "i8", "{ty}");

    // Inhabited overaligned enums with a custom `Drop` impl are admitted under
    // both `--panic=abort` and `-Cpanic=unwind`, while uninhabited enums with a
    // custom `Drop` impl stay refused fail-closed.
    let drop_a4_src = b"#[repr(u8, align(4))]\npub enum DropA4 { X = 0, Y = 1 }\n\
        impl Drop for DropA4 { fn drop(&mut self) {} }\n\
        pub fn selected(x: DropA4) -> u8 { match x { DropA4::X => 0, DropA4::Y => 1 } }\n";
    let drop_a4_abort = Capture::new(drop_a4_src);
    let out_abort = drop_a4_abort.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out_abort.status.success(), "drop-overaligned-fieldless abort: {out_abort:?}");
    let drop_a4_unwind = Capture::new(drop_a4_src);
    let out_unwind = drop_a4_unwind.selected_command().output().unwrap();
    assert!(out_unwind.status.success(), "drop-overaligned-fieldless unwind: {out_unwind:?}");
    assert_eq!(status(&out_unwind)["status"], "captured", "{out_unwind:?}");

    let bad_empty = Capture::new(
        b"pub enum Empty {}\n\
          #[repr(align(16))]\npub struct Align16Zst;\n\
          pub enum DropEmpty { A(Align16Zst, Empty) }\n\
          impl Drop for DropEmpty { fn drop(&mut self) {} }\n\
          pub fn selected(x: DropEmpty) -> u8 { match x { DropEmpty::A(_, ref e) => match *e {} } }\n",
    );
    let out_empty = bad_empty.selected_command().arg("--panic=abort").output().unwrap();
    assert_eq!(status(&out_empty)["status"], "unsupported", "{out_empty:?}");
    assert_refused(
        "drop-overaligned-empty",
        &bad_empty,
        &out_empty,
        "enums with a Drop impl are unsupported",
    );
}

/// A payload enum whose fields are shared references or heap-free owned
/// data, such as Starnix eBPF's `Result<&Type, VerifierErrorKind>` returned by
/// `Type::inner`, is a local, argument, and return type: it is built, matched,
/// and its reference copied out. It is not owned data, so it may not be a
/// heap element, a pointee, or an `Option` payload, and a mutable reference
/// or a heap handle beside a reference keeps the enum out.
#[test]
fn profile_v2_admits_payload_enums_with_shared_reference_fields() {
    let src = br#"
        pub struct Big { pub x: u64 }

        #[derive(Clone, Copy)]
        pub enum E { A, B(u8) }

        pub fn inner(b: &Big, ok: bool) -> Result<&Big, E> {
            if ok { Ok(b) } else { Err(E::B(1)) }
        }

        pub fn user(b: &Big, ok: bool) -> u64 {
            match inner(b, ok) {
                Ok(r) => r.x,
                Err(_) => 0,
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for name in ["inner", "user"] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        let tys = body["local_tys"].as_array().unwrap();
        assert!(
            tys.iter().any(|t| t["kind"] == "adt_enum"
                && t["variants"].as_array().is_some_and(|vs| vs.iter().any(|v| {
                    v["fields"].as_array().is_some_and(|fs| fs.iter().any(|f| f["kind"] == "ref"))
                }))),
            "{name}: {tys:?}"
        );
    }

    for (name, source, needle) in [
        (
            "mut-ref-field",
            &b"pub fn f(b: &mut u8) -> Result<&mut u8, u8> { Ok(b) }\n"[..],
            "contains a reference or raw pointer",
        ),
        (
            "option-payload",
            &b"pub fn f(b: &u8) -> Option<Result<&u8, u8>> { Some(Ok(b)) }\n"[..],
            "outside the Profile v2",
        ),
        (
            "vec-elem",
            &b"pub fn f(v: &Vec<Result<&u8, u8>>) -> usize { v.len() }\n"[..],
            "outside the Profile v2",
        ),
        (
            "heap-beside-ref",
            &b"pub fn f(b: &u8) -> Result<&u8, Box<u8>> { Ok(b) }\n"[..],
            "outside the Profile v2",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// Borrowing or reading an `Option` payload through a reference
/// (`match &self.parent { Some(p) => ... }`, MIR `&((*r) as Some).0`)
/// captures for niche (`Box`) and direct-tag (`u32`) payloads, whose offset
/// `Trusted.MirSemantics.optionSomeOffsetV2` models. The in-memory payloads
/// of `Option<bool>`, `Option<()>`, and `Option<Vec<()>>` are not modeled
/// and fail closed.
#[test]
fn profile_v2_captures_option_payload_borrows_through_references() {
    let fixture = Capture::new(
        b"pub struct Node { pub id: u64, pub parent: Option<Box<Node>> }\n\
          pub fn parent_id(n: &Node) -> u64 {\n\
              match &n.parent { Some(p) => { let _q: &Box<Node> = p; 1 } None => 0 }\n\
          }\n\
          pub fn payload(o: &Option<u32>) -> u32 {\n\
              match o { Some(x) => *x, None => 0 }\n\
          }\n",
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for name in ["parent_id", "payload"] {
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap().ends_with(name)),
            "missing {name}: {manifest}"
        );
    }
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("ProjectionElem.downcast 1"), "{lean}");

    for (name, source) in [
        (
            "bool",
            &b"pub fn payload(o: &Option<bool>) -> bool {\n\
                   match o { Some(x) => *x, None => false }\n\
               }\n"[..],
        ),
        (
            "unit",
            &b"pub fn payload(o: &Option<()>) -> u8 {\n\
                   match o { Some(x) => { let _y: &() = x; 1 } None => 0 }\n\
               }\n"[..],
        ),
        (
            "vec-zst",
            &b"pub fn payload(o: &Option<Vec<()>>) -> usize {\n\
                   match o { Some(v) => { let _w: &Vec<()> = v; 1 } None => 0 }\n\
               }\n"[..],
        ),
        (
            "vec-zst-move-local",
            &b"pub struct S { pub o: Option<Vec<()>>, pub n: u32 }\n\
               pub fn take(s: S) -> Vec<()> {\n\
                   match s.o { Some(v) => v, None => Vec::new() }\n\
               }\n"[..],
        ),
        (
            "bool-after-move-local",
            &b"pub struct S { pub o: Option<bool>, pub v: Vec<u8> }\n\
               pub fn f(s: S) -> bool {\n\
                   let _v = s.v;\n\
                   match s.o { Some(b) => b, None => false }\n\
               }\n"[..],
        ),
        (
            "bool-after-drop-local",
            &b"pub struct S { pub o: Option<bool>, pub v: Vec<u8> }\n\
               pub fn f(mut s: S) -> bool {\n\
                   s.v = Vec::new();\n\
                   match s.o { Some(b) => b, None => false }\n\
               }\n"[..],
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains("in-memory downcast"), "{name}: {failure}");
    }
}

/// Payload enums (`Trusted.MirAst.MirTy.adtEnum`): a crate-local enum with
/// fields, `Result<T, E>`, and an `Option<T>` without a `MirTy.option` layout
/// capture with `rustc`'s layout. Construction, `match`, field reads through a
/// reference, and the discriminant all capture; the `Result<u32, E>` niche is
/// `E`'s tag. `Option<T>` stays `MirTy.option` when the model gives
/// that a layout.
#[test]
fn profile_v2_captures_payload_enums() {
    let fixture = Capture::new(
        b"pub enum E { A(u32), B(u16), C(u32) }\n\
          pub struct S { pub a: u8, pub b: u32 }\n\
          pub fn make(x: u32) -> Result<u32, E> { if x > 5 { Err(E::A(x)) } else { Ok(x + 1) } }\n\
          pub fn get(r: Result<u32, E>) -> u32 {\n\
              match r { Ok(v) => v, Err(E::A(a)) => a, Err(_) => 0 }\n\
          }\n\
          pub fn get_ref(r: &Result<u32, E>) -> u32 { match r { Ok(v) => *v, Err(_) => 0 } }\n\
          pub fn opt_struct(o: Option<S>) -> u32 { match o { Some(s) => s.b, None => 0 } }\n\
          pub fn opt_enum(o: &Option<E>) -> bool { o.is_none() }\n\
          pub fn opt_box(o: &Option<Box<u32>>) -> u8 { match o { Some(_) => 1, None => 0 } }\n\
          pub fn opt_vec(o: &Option<Vec<u8>>) -> u8 { match o { Some(_) => 1, None => 0 } }\n\
          pub fn opt_u64(o: Option<u64>) -> u64 { match o { Some(x) => x, None => 0 } }\n",
    );
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let local_tys = |name: &str| -> Vec<serde_json::Value> {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        body["local_tys"].as_array().unwrap().clone()
    };
    // `Result<u32, E>`: `Err` is untagged and `Ok` is the niche 0xffff of
    // `E`'s `u16` tag.
    let ret = &local_tys("make")[0];
    assert_eq!(ret["kind"], "adt_enum", "{ret}");
    assert_eq!(ret["layout"]["encoding"]["kind"], "niche", "{ret}");
    assert_eq!(ret["layout"]["encoding"]["untagged"], 1, "{ret}");
    assert_eq!(ret["layout"]["encoding"]["start"], "65535", "{ret}");
    assert_eq!(ret["variants"][1]["fields"][0]["kind"], "adt_enum", "{ret}");
    assert_eq!(ret["variants"][1]["fields"][0]["layout"]["encoding"]["kind"], "direct");
    // `Option<S>` and `Option<E>` are payload enums; `Option<Box<u32>>`,
    // `Option<Vec<u8>>`, and `Option<u64>` keep the `MirTy.option` layout.
    assert_eq!(local_tys("opt_struct")[1]["kind"], "adt_enum");
    assert_eq!(local_tys("opt_enum")[1]["pointee"]["kind"], "adt_enum");
    assert_eq!(local_tys("opt_box")[1]["pointee"]["kind"], "option");
    assert_eq!(local_tys("opt_vec")[1]["pointee"]["kind"], "option");
    assert_eq!(local_tys("opt_u64")[1]["kind"], "option");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Rvalue.aggregateAdtEnum"), "{lean}");
    assert!(lean.contains("AdtTagEncoding.niche 1 0 0 65535"), "{lean}");
}

/// `core::mem::replace(&mut x, None)` on payload-enum `Option`s, some owning
/// `Vec` buffers and some heap-free, captures as `CoreCallOp.memReplace`
/// (`Trusted.MirSemantics.execMemReplace`), as a verifier's worklist does.
#[test]
fn profile_v2_captures_mem_replace_of_owned_payload_enums() {
    let fixture = Capture::new(
        b"pub struct Ctx { pub regs: Vec<u64>, pub pc: usize }\n\
          pub struct Log { pub pc: usize, pub op: u8, pub ev: u32 }\n\
          pub enum Ev { A(u16), B, C(u32) }\n\
          pub struct Slot {\n\
              pub ctx: Option<Ctx>,\n\
              pub log: Option<Log>,\n\
              pub pending: Option<(usize, u8, Ev)>,\n\
          }\n\
          pub enum WorkCtx { Empty, Active(Ctx) }\n\
          pub fn take_ctx(s: &mut Slot) -> Option<Ctx> {\n\
              core::mem::replace(&mut s.ctx, None)\n\
          }\n\
          pub fn take_log(s: &mut Slot) -> usize {\n\
              match core::mem::replace(&mut s.log, None) { Some(l) => l.pc, None => 0 }\n\
          }\n\
          pub fn take_pending(s: &mut Slot) -> usize {\n\
              match core::mem::replace(&mut s.pending, None) { Some((pc, _, _)) => pc, None => 0 }\n\
          }\n\
          pub fn take_entry(v: &mut Vec<Option<Ctx>>, i: usize) -> Option<Ctx> {\n\
              core::mem::replace(&mut v[i], None)\n\
          }\n",
    );
    let out = fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for name in ["take_ctx", "take_log", "take_pending", "take_entry"] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        let b = body.to_string();
        assert!(b.contains("mem_replace"), "{name}: {b}");
    }
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("CoreCallOp.memReplace"), "{lean}");

    // A named constant of a heap-owning payload enum in a heap-free active
    // variant (`Operand::Constant`) is also admitted as the `mem::replace`
    // source under `--select`.
    let const_fixture = Capture::new(
        b"pub struct Ctx { pub regs: Vec<u64>, pub pc: usize }\n\
          pub enum WorkCtx { Empty, Active(Ctx) }\n\
          pub const EMPTY_CTX: WorkCtx = WorkCtx::Empty;\n\
          pub fn clear_work_ctx(w: &mut WorkCtx) -> WorkCtx {\n\
              core::mem::replace(w, EMPTY_CTX)\n\
          }\n",
    );
    let const_out = const_fixture
        .command()
        .args(["--select", "clear_work_ctx", "--panic=abort"])
        .output()
        .unwrap();
    assert!(const_out.status.success(), "{}\n{}", stdout(&const_out), stderr(&const_out));
    let const_manifest = const_fixture.manifest();
    assert!(
        const_manifest["program"]["bodies"][0].to_string().contains("mem_replace"),
        "{const_manifest}"
    );
}

/// A payload enum that reaches itself through a direct `Box<Self>` field
/// (the shape of a verifier's `enum Type { .., NullOr { inner: Box<Type> } }`)
/// is the closed `MirTy.recAdt` binder over its `adtEnum` definition, with
/// the back edge `recSelf` under the `Box`. Matching on it, constructing it,
/// and dropping it capture. A non-recursive payload enum that owns a heap
/// buffer drops the fields of its active variant, and a self-recursive
/// struct or payload enum runs the fuelled drop glue.
#[test]
fn profile_v2_captures_recursive_payload_enums_and_enum_drop() {
    let fixture = Capture::new(
        b"pub enum T { Leaf(u8), Node { tag: u8, inner: Box<T> } }\n\
          pub fn rec(t: &T) -> u8 { match t { T::Leaf(x) => *x, T::Node { tag, .. } => *tag } }\n\
          pub fn wrap(b: Box<T>) -> T { T::Node { tag: 3, inner: b } }\n\
          pub fn drop_res(r: Result<Vec<u8>, u16>) -> u8 { match r { Ok(_) => 1, Err(_) => 0 } }\n\
          pub fn drop_t(t: T) -> u8 { match t { T::Leaf(x) => x, T::Node { tag, .. } => tag } }\n\
          pub struct Tree { pub v: u8, pub kids: Vec<Tree> }\n\
          pub fn drop_tree(t: Tree) -> u8 { t.v }\n",
    );
    let out = fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| -> &serde_json::Value {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"))
    };
    let t = &body("rec")["local_tys"][1]["pointee"];
    assert_eq!(t["kind"], "rec_adt", "{t}");
    assert_eq!(t["defn"]["kind"], "adt_enum", "{t}");
    assert_eq!(t["defn"]["layout"]["id"], t["id"], "{t}");
    let inner = &t["defn"]["variants"][1]["fields"][1];
    assert_eq!(inner["kind"], "box", "{inner}");
    assert_eq!(inner["pointee"]["kind"], "rec_self", "{inner}");
    assert_eq!(inner["pointee"]["id"], t["id"], "{inner}");
    assert_eq!(body("wrap")["local_tys"][0]["kind"], "rec_adt");
    // A non-recursive payload enum drops its active variant, and a recursive
    // payload enum or struct runs the fuelled glue.
    for name in ["drop_res", "drop_t", "drop_tree"] {
        let b = body(name).to_string();
        assert!(b.contains("\"drop\""), "{name}: {b}");
    }
}

/// A mutable borrow of a field of a `Direct` payload enum's variant, as an
/// `if let` or a `match` on `&mut` takes, is captured: every variant's fields
/// lie outside the tag, so a store through the borrow cannot change the
/// variant (`Trusted.MirSemantics.projsDowncastMutUnsafeV2`).
#[test]
fn profile_v2_admits_mut_borrows_of_direct_enum_fields() {
    let fixture =
        Capture::new(b"pub fn bump(r: &mut Result<u32, u16>) { if let Ok(x) = r { *x = 1; } }\n");
    let out = fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let lean = fixture.lean_source();
    assert!(
        lean.contains(
            "Rvalue.ref Trusted.MirAst.Mutability.mut (Trusted.MirAst.Place.mk 1 \
             [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.downcast 0)"
        ),
        "{lean}"
    );
}

/// A mutable borrow of a field of a niche enum's untagged variant is
/// captured when no valid store through it can change the variant: a field
/// outside the tag, a `bool` holding the tag, a struct whose niche-free
/// `Option<u8>` holds it, and a struct whose `Vec`'s capacity holds it.
#[test]
fn profile_v2_captures_mut_borrows_of_niche_untagged_variants() {
    let source = b"pub struct P { pub t: Option<u8>, pub x: u8 }\n\
          pub struct W { pub v: Vec<u8> }\n\
          pub enum N { A(bool, u8), B }\n\
          pub fn off_tag(n: &mut N) { if let N::A(_, x) = n { *x = 1; } }\n\
          pub fn bool_tag(n: &mut N) { if let N::A(b, _) = n { *b = true; } }\n\
          pub fn option_tag(o: &mut Option<P>) { if let Some(p) = o { p.x = 1; } }\n\
          pub fn vec_cap(o: &mut Option<W>) -> usize {\n\
              if let Some(w) = o { w.v.len() } else { 0 }\n\
          }\n";
    for root in ["off_tag", "bool_tag", "option_tag", "vec_cap"] {
        let fixture = Capture::new(source);
        let out = fixture
            .command()
            .args([format!("--select={root}").as_str(), "--panic=abort"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{root}: {}\n{}", stdout(&out), stderr(&out));
    }
}

/// What payload-enum capture refuses: a mutable borrow through a variant
/// downcast of a niche enum whose field a valid store could move into the
/// niche (a `char`, whose valid range the model does not track; a `Direct`
/// enum's fields lie outside its tag, so `Result<u32, u16>` is borrowed
/// mutably), a write through a downcast, recursion other than through a
/// direct `Box<Self>` or `Vec<Self>` field, mutual recursion with a struct,
/// and a mutable reference in a variant.
#[test]
fn profile_v2_refuses_unmodeled_payload_enums() {
    for (name, source, needle) in [
        (
            "mut-borrow-niche",
            &b"pub enum N { A(char, u8), B }\n\
               pub fn bump(n: &mut N) { if let N::A(c, _) = n { *c = 'a'; } }\n"[..],
            "mutable borrow through a downcast",
        ),
        (
            "recursive-boxed-slice",
            &b"pub enum T { Leaf(u8), Node(Box<[T]>) }\n\
               pub fn f(t: &T) -> u8 { match t { T::Leaf(x) => *x, T::Node(_) => 0 } }\n"[..],
            "recursive payload enums are unsupported except through a direct",
        ),
        (
            "mutual",
            &b"pub enum A { X(Box<B>), N }\n\
               pub struct B { pub a: A, pub v: u8 }\n\
               pub fn f(b: &B) -> u8 { b.v }\n"[..],
            "mutually recursive struct types are unsupported",
        ),
        (
            "mut-ref-field",
            &b"pub enum R<'a> { A(&'a mut u8), B }\n\
               pub fn f(r: R<'_>) -> u8 { match r { R::A(x) => *x, R::B => 0 } }\n"[..],
            "contains a reference or raw pointer",
        ),
        (
            "multi-field-downcast-move",
            &b"pub struct NoCopy(pub u32);\n\
               pub enum Pair { P(NoCopy, u32), Empty }\n\
               pub fn f(p: Pair) -> u32 { match p { Pair::P(a, b) => a.0 + b, Pair::Empty => 0 } }\n"[..],
            "projected move operands",
        ),
    ] {
        let fixture = Capture::new(source);
        let out =
            fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// Captures standalone addressable `&Option<Box<T>>`, `&Option<Box<[T]>>`,
/// `&Option<Vec<T>>` (both non-ZST and ZST), struct fields containing them,
/// and recursive structs with `Option<Box<Self>>` / `Option<Vec<Self>>`,
/// exercising `verify_addressable_option_layout` against `rustc`'s
/// `tcx.layout_of`.
#[test]
fn captures_addressable_option_heap_handles_with_layout_verification() {
    let src = b"\
        extern crate alloc;\n\
        use alloc::boxed::Box;\n\
        use alloc::vec::Vec;\n\
        pub struct Holder {\n\
            pub b: Option<Box<u8>>,\n\
            pub bs: Option<Box<[u8]>>,\n\
            pub v: Option<Vec<u8>>,\n\
            pub vz: Option<Vec<()>>,\n\
        }\n\
        pub struct RecVec {\n\
            pub id: u64,\n\
            pub kids: Option<Vec<RecVec>>,\n\
        }\n\
        pub fn ref_opt_box_u8(x: &Option<Box<u8>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_box_zst(x: &Option<Box<()>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_box_slice(x: &Option<Box<[u8]>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_box_zst_slice(x: &Option<Box<[()]>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_vec_u8(x: &Option<Vec<u8>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_opt_vec_zst(x: &Option<Vec<()>>) -> bool { matches!(x, Some(_)) }\n\
        pub fn ref_holder(h: &Holder) -> bool { match &h.v { Some(_) => true, None => false } }\n\
        pub fn ref_rec_vec(r: &RecVec) -> bool { match &r.kids { Some(_) => true, None => false } }\n";
    let cap = Capture::new(src);
    let out = cap.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "addressable Option<Box/Vec> capture should pass rustc layout cross-check:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = cap.lean_source();
    assert!(lean.contains("MirTy.option (Trusted.MirAst.MirTy.box"), "{lean}");
    assert!(lean.contains("MirTy.option (Trusted.MirAst.MirTy.vec"), "{lean}");
    assert!(lean.contains("MirTy.recAdt"), "{lean}");
}

/// Crate-local non-generic `Drop`-free 1-aligned zero-variant enums lower to
/// `MirTy.never` (`size = 0, align = 1`, uninhabited) in both Profile v1 and
/// Profile v2, admitting derived marker trait method bodies (`Copy`, `Clone`,
/// `Eq`, `PartialEq::eq`, `Ord::cmp`, `PartialOrd::partial_cmp`),
/// `Option<Empty>`, `Result<T, Empty>`, `Result<Empty, E>`,
/// `Result<&u32, Empty>`, `Result<Empty, Empty>`, local single-inhabited
/// enums, uninhabited payload enums (`AdtTagEncoding::Empty`), inhabited
/// `Direct` and `Niche` enums carrying uninhabited variants (including
/// oversized unlaid-out `FieldsShape::Union` fields), empty/non-empty
/// arrays/slices/handles, raw pointers, `size_of`, and uninitialized unused
/// locals, while failing closed on default `PartialEq::ne`,
/// `PartialOrd::{lt, le, gt, ge}`, `<&Empty as PartialEq>::{eq, ne}`,
/// `Option<Empty>::{is_some, is_none}` calls, `Drop` zero-variant enums, and
/// uninhabited structs.
#[test]
fn zero_variant_enums_capture_as_never_and_fail_closed_on_drop_and_uninhabited_aggregates() {
    let src = br#"
        extern crate alloc;
        use alloc::boxed::Box;
        use alloc::vec::Vec;

        #[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd)]
        pub enum Marker {}

        #[repr(align(16))]
        pub struct Align16Zst;

        pub enum AlignEmpty {
            A(Align16Zst, Marker),
        }

        pub enum LocalRes {
            Ok(u32),
            Err(Marker),
        }

        #[derive(Copy, Clone)]
        pub enum OnlyEmpty {
            A(Marker),
        }

        #[derive(Copy, Clone)]
        pub enum PairEmpty {
            A(u64, Marker),
        }

        #[derive(Copy, Clone)]
        pub enum Three {
            A(u8),
            B(Marker),
            C(u16),
        }

        #[derive(Copy, Clone)]
        pub enum ThreeBig {
            A(u8),
            B(u64, Marker),
            C(u16),
        }

        #[derive(Copy, Clone)]
        pub enum NicheMiddleUninhab {
            A(bool),
            B,
            Z(Marker),
            C,
        }

        pub fn take_val(x: Marker) -> u64 {
            match x {}
        }

        pub fn take_ref(x: &Marker) -> u64 {
            match *x {}
        }

        pub fn take_mut_ref(x: &mut Marker) -> u64 {
            match *x {}
        }

        pub fn ptr_ops(p: *const Marker) -> (bool, bool, usize) {
            (p.is_null(), p.is_aligned(), core::mem::size_of::<Marker>())
        }

        pub unsafe fn ptr_deref(p: *const Marker) {
            let _ = unsafe { *p };
        }

        pub fn unused_local() -> u8 {
            let _x: Marker;
            42
        }

        pub fn opt_marker(o: Option<Marker>) -> bool {
            match o {
                None => true,
                Some(m) => match m {},
            }
        }

        pub fn res_ok(r: Result<u32, Marker>) -> u32 {
            match r {
                Ok(v) => v,
                Err(m) => match m {},
            }
        }

        pub fn res_err(r: Result<Marker, u16>) -> u16 {
            match r {
                Ok(m) => match m {},
                Err(e) => e,
            }
        }

        pub fn res_ref_ok<'a>(r: Result<&'a u32, Marker>) -> u32 {
            match r {
                Ok(v) => *v,
                Err(m) => match m {},
            }
        }

        pub fn local_res_ok(r: LocalRes) -> u32 {
            match r {
                LocalRes::Ok(v) => v,
                LocalRes::Err(m) => match m {},
            }
        }

        pub fn res_empty_empty(r: Result<Marker, Marker>) -> u32 {
            match r {
                Ok(e) | Err(e) => match e {},
            }
        }

        pub fn only_empty(e: OnlyEmpty) -> u32 {
            match e {
                OnlyEmpty::A(x) => match x {},
            }
        }

        pub fn pair_empty(e: PairEmpty) -> u32 {
            match e {
                PairEmpty::A(_, x) => match x {},
            }
        }

        pub fn three_match(t: Three) -> u16 {
            match t {
                Three::A(x) => x as u16,
                Three::B(e) => match e {},
                Three::C(y) => y,
            }
        }

        pub fn three_big_match(t: ThreeBig) -> u16 {
            match t {
                ThreeBig::A(x) => x as u16,
                ThreeBig::B(_, e) => match e {},
                ThreeBig::C(y) => y,
            }
        }

        pub fn niche_middle_match(n: NicheMiddleUninhab) -> u8 {
            match n {
                NicheMiddleUninhab::A(b) => if b { 1 } else { 0 },
                NicheMiddleUninhab::B => 2,
                NicheMiddleUninhab::Z(e) => match e {},
                NicheMiddleUninhab::C => 4,
            }
        }

        pub fn opt_only_empty(o: Option<OnlyEmpty>) -> bool {
            match o {
                None => true,
                Some(OnlyEmpty::A(m)) => match m {},
            }
        }

        pub fn opt_align_empty(o: Option<AlignEmpty>) -> bool {
            match o {
                None => true,
                Some(AlignEmpty::A(_, e)) => match e {},
            }
        }

        pub fn empty_arr_and_vec(a: [Marker; 0], s: &[Marker], v: Vec<Marker>, b: Box<[Marker]>) -> usize {
            a.len() + s.len() + v.len() + b.len()
        }

        pub fn opt_ref_and_ptr(r: Option<&Marker>) -> bool {
            match r {
                None => true,
                Some(_) => false,
            }
        }

        pub fn opt_raw_ptr(p: Option<*const Marker>) -> bool {
            match p {
                None => true,
                Some(_) => false,
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let find_body = |suffix: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(suffix))
            .unwrap_or_else(|| panic!("missing body ending in {suffix}: {manifest}"))
    };

    // Derived trait impls on `Marker` (`Clone`, `PartialEq`, `Ord`,
    // `PartialOrd`) capture cleanly with `&Never` / `Never` locals.
    let clone_body = find_body("::clone");
    assert_eq!(clone_body["local_tys"][0]["kind"], "never", "{clone_body}");
    assert_eq!(clone_body["local_tys"][1]["kind"], "ref", "{clone_body}");
    assert_eq!(clone_body["local_tys"][1]["pointee"]["kind"], "never", "{clone_body}");
    let eq_body = find_body("::eq");
    assert_eq!(eq_body["local_tys"][1]["pointee"]["kind"], "never", "{eq_body}");
    let cmp_body = find_body("::cmp");
    assert_eq!(cmp_body["local_tys"][0]["kind"], "ordering", "{cmp_body}");
    let pcmp_body = find_body("::partial_cmp");
    assert_eq!(pcmp_body["local_tys"][0]["kind"], "adt_enum", "{pcmp_body}");

    // `Option<Marker>`, `Result<u32, Marker>`, `Result<Marker, u16>`,
    // `Result<&u32, Marker>`, and `LocalRes` all capture as `Variants::Single`
    // payload enums whose uninhabited variant holds `never`.
    for (name, inhabited_idx) in [
        ("opt_marker", 0usize),
        ("res_ok", 0),
        ("res_err", 1),
        ("res_ref_ok", 0),
        ("local_res_ok", 0),
    ] {
        let body = find_body(name);
        let ty = &body["local_tys"][1];
        assert_eq!(ty["kind"], "adt_enum", "{name}: {ty}");
        assert_eq!(ty["layout"]["encoding"]["kind"], "single", "{name}: {ty}");
        assert_eq!(ty["layout"]["tag_valid_start"], inhabited_idx.to_string(), "{name}: {ty}");
        let uninit_var = &ty["variants"][1 - inhabited_idx];
        assert_eq!(uninit_var["fields"][0]["kind"], "never", "{name}: {ty}");
    }

    // Completely uninhabited payload enums capture as `AdtTagEncoding::Empty`.
    for (name, variant_count) in [
        ("res_empty_empty", 2usize),
        ("only_empty", 1),
        ("pair_empty", 1),
    ] {
        let ty = &find_body(name)["local_tys"][1];
        assert_eq!(ty["kind"], "adt_enum", "{name}: {ty}");
        assert_eq!(ty["layout"]["encoding"]["kind"], "empty", "{name}: {ty}");
        assert_eq!(ty["variants"].as_array().unwrap().len(), variant_count, "{name}: {ty}");
    }

    // Multi-variant `Direct` and `Niche` enums carrying uninhabited variants
    // capture cleanly, including oversized `FieldsShape::Union` fields.
    let three_ty = &find_body("three_match")["local_tys"][1];
    assert_eq!(three_ty["kind"], "adt_enum", "{three_ty}");
    assert_eq!(three_ty["layout"]["encoding"]["kind"], "direct", "{three_ty}");
    assert_eq!(three_ty["variants"][1]["fields"][0]["kind"], "never", "{three_ty}");

    let three_big_ty = &find_body("three_big_match")["local_tys"][1];
    assert_eq!(three_big_ty["kind"], "adt_enum", "{three_big_ty}");
    assert_eq!(three_big_ty["layout"]["encoding"]["kind"], "direct", "{three_big_ty}");
    assert_eq!(three_big_ty["layout"]["size"], 16, "{three_big_ty}");
    assert_eq!(three_big_ty["variants"][1]["fields"][1]["kind"], "never", "{three_big_ty}");

    let niche_ty = &find_body("niche_middle_match")["local_tys"][1];
    assert_eq!(niche_ty["kind"], "adt_enum", "{niche_ty}");
    assert_eq!(niche_ty["layout"]["encoding"]["kind"], "niche", "{niche_ty}");
    assert_eq!(niche_ty["variants"][2]["fields"][0]["kind"], "never", "{niche_ty}");

    // `Option<OnlyEmpty>` (`Single`) and `Option<AlignEmpty>` (`Direct`,
    // align 16) both carry the nested uninhabited `adt_enum` with `empty`
    // encoding in variant 1.
    for (name, enc) in [("opt_only_empty", "single"), ("opt_align_empty", "direct")] {
        let ty = &find_body(name)["local_tys"][1];
        assert_eq!(ty["kind"], "adt_enum", "{name}: {ty}");
        assert_eq!(ty["layout"]["encoding"]["kind"], enc, "{name}: {ty}");
        assert_eq!(ty["layout"]["tag_valid_start"], "0", "{name}: {ty}");
        assert_eq!(ty["variants"][1]["fields"][0]["kind"], "adt_enum", "{name}: {ty}");
        assert_eq!(
            ty["variants"][1]["fields"][0]["layout"]["encoding"]["kind"], "empty",
            "{name}: {ty}"
        );
    }

    let mut lean = fixture.lean_source();
    if let Ok(entries) = std::fs::read_dir(fixture.output.join("Captured")) {
        for entry in entries.flatten() {
            if entry.path().extension().is_some_and(|e| e == "lean") {
                lean.push_str(&std::fs::read_to_string(entry.path()).expect("read shard lean"));
            }
        }
    }
    assert!(lean.contains("AdtTagEncoding.empty"), "{lean}");

    // Fail-closed negative cases: default PartialEq::ne, PartialOrd::<, and
    // <&Empty as PartialEq>::{eq, ne} calls on zero-variant enums, Drop
    // zero-variant enum, and uninhabited struct.
    for (name, bad_src, needle) in [
        (
            "empty-enum-default-ne",
            &b"#[derive(PartialEq)]\npub enum Empty {}\npub fn selected(a: Empty, b: Empty) -> bool { a != b }\n"[..],
            "PartialEq::ne between Empty and Empty is unsupported",
        ),
        (
            "empty-enum-ref-eq",
            &b"#[derive(PartialEq)]\npub enum Empty {}\npub fn selected(a: &Empty, b: &Empty) -> bool { a == b }\n"[..],
            "PartialEq::eq on &Empty against &Empty is unsupported",
        ),
        (
            "empty-enum-ref-ne",
            &b"#[derive(PartialEq)]\npub enum Empty {}\npub fn selected(a: &Empty, b: &Empty) -> bool { a != b }\n"[..],
            "PartialEq::ne on &Empty against &Empty is unsupported",
        ),
        (
            "empty-enum-default-partial-ord-lt",
            &b"#[derive(PartialEq, PartialOrd)]\npub enum Empty {}\npub fn selected(a: Empty, b: Empty) -> bool { a < b }\n"[..],
            "PartialOrd between Empty and Empty is unsupported",
        ),
        (
            "empty-enum-option-is-some",
            &b"pub enum Empty {}\npub fn selected(o: &Option<Empty>) -> bool { o.is_some() }\n"[..],
            "invalid CoreCall OptionIsSome",
        ),
        (
            "empty-enum-option-is-none",
            &b"pub enum Empty {}\npub fn selected(o: &Option<Empty>) -> bool { o.is_none() }\n"[..],
            "invalid CoreCall OptionIsNone",
        ),
        (
            "drop-empty-enum",
            &b"pub enum DropEmpty {}\nimpl Drop for DropEmpty { fn drop(&mut self) {} }\npub fn selected(x: DropEmpty) -> u64 { match x {} }\n"[..],
            "enums with a Drop impl are unsupported",
        ),
        (
            "uninhabited-struct-with-empty",
            &b"pub enum Empty {}\npub struct Wrap(pub u32, pub Empty);\npub fn selected(w: Wrap) -> u32 { w.0 }\n"[..],
            "uninhabited structs are unsupported",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().contains(needle),
            "{name}: expected {needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_admits_lifetime_only_local_enums_and_refuses_unsupported() {
    let src = br#"
        use core::marker::PhantomData;

        pub enum Borrowed<'a> {
            Ref(&'a u8),
            Empty,
        }

        pub enum Outlives<'a, 'b: 'a> {
            A(&'a u8),
            B(&'b u16),
        }

        pub enum Tagged<'a> {
            Val(u32, PhantomData<&'a mut u8>),
            None,
        }

        pub fn make_borrowed<'a>(x: &'a u8, pick: bool) -> Borrowed<'a> {
            if pick { Borrowed::Ref(x) } else { Borrowed::Empty }
        }

        pub fn match_borrowed<'a>(b: Borrowed<'a>) -> u8 {
            match b {
                Borrowed::Ref(x) => *x,
                Borrowed::Empty => 0,
            }
        }

        pub fn match_outlives<'a>(o: Outlives<'a, 'a>) -> u16 {
            match o {
                Outlives::A(x) => *x as u16,
                Outlives::B(y) => *y,
            }
        }

        pub fn match_tagged<'a>(t: &Tagged<'a>, opt: Option<Tagged<'a>>) -> u32 {
            let a = match t {
                Tagged::Val(v, _) => *v,
                Tagged::None => 0,
            };
            let b = match opt {
                Some(Tagged::Val(v, _)) => v,
                _ => 1,
            };
            a.wrapping_add(b)
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        out.status.success(),
        "lifetime-only local enums should capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = |name: &str| {
        bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"))
    };
    let borrowed_ty = &body("match_borrowed")["local_tys"][1];
    assert_eq!(borrowed_ty["kind"], "adt_enum", "{borrowed_ty}");
    assert_eq!(borrowed_ty["variants"][0]["fields"][0]["kind"], "ref", "{borrowed_ty}");

    let tagged_ty = &body("match_tagged")["local_tys"][1]["pointee"];
    assert_eq!(tagged_ty["kind"], "adt_enum", "{tagged_ty}");
    assert_eq!(tagged_ty["variants"][0]["fields"][1]["kind"], "unit", "{tagged_ty}");

    for (name, scope, bad_src, expected) in [
        (
            "mut-ref-lifetime-enum",
            "--select=selected",
            br#"
                pub enum MutRef<'a> { A(&'a mut u8), B }
                pub fn selected(r: MutRef<'_>) -> u8 { match r { MutRef::A(x) => *x, MutRef::B => 0 } }
            "# as &[u8],
            "contains a reference or raw pointer",
        ),
        (
            "raw-ptr-lifetime-enum",
            "--select=selected",
            br#"
                use core::marker::PhantomData;
                pub enum RawPtr<'a> { A(*const u8, PhantomData<&'a ()>), B }
                pub fn selected(r: RawPtr<'_>) -> u8 { match r { RawPtr::A(_, _) => 1, RawPtr::B => 0 } }
            "# as &[u8],
            "contains a reference or raw pointer",
        ),
        (
            "pinned-lifetime-enum",
            "--select=selected",
            br#"
                use core::marker::{PhantomData, PhantomPinned};
                pub enum Pinned<'a> { A(&'a u8, PhantomData<PhantomPinned>), B }
                pub fn selected(r: Pinned<'_>) -> u8 { match r { Pinned::A(x, _) => *x, Pinned::B => 0 } }
            "# as &[u8],
            "!Unpin",
        ),
        (
            "uninstantiated-generic-enum",
            "--scope=crate",
            br#"
                pub enum Generic<'a, T> { A(&'a T), B }
                pub fn f() -> u8 { 0 }
            "# as &[u8],
            "non-concrete",
        ),
        (
            "option-of-ref-lifetime-enum",
            "--select=selected",
            br#"
                pub enum OptRef<'a> { A(&'a u8), B }
                pub fn selected(o: Option<OptRef<'_>>) -> bool { o.is_some() }
            "# as &[u8],
            "outside the Profile v2",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad.command().args([scope, "--panic=abort"]).output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().contains(expected),
            "{name}: expected {expected:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}
