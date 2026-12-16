// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Required consts, anonymous consts, struct/enum consts, and ambient-macro
//! CTFE isolation.

use crate::common::*;

#[test]
fn whole_crate_admits_pure_anon_consts_and_refuses_unsafe_or_call_anon_consts() {
    // Implicit-discriminant fieldless enums and pure literal/negated-literal
    // explicit fieldless enum discriminants capture cleanly in crate scope.
    for (name, source) in [
        (
            "implicit_enums",
            b"pub enum E { A, B }\n\
              pub enum Single { Only }\n\
              pub fn tag(x: E) -> u8 { match x { E::A => 0, E::B => 1 } }\n\
              pub fn match_single(v: Single) -> u8 { match v { Single::Only => 1 } }\n"
                .as_slice(),
        ),
        (
            "explicit_u8_literal",
            b"#[repr(u8)]\n\
              pub enum ExplicitU8 { Ten = 10, Twenty = 20 }\n\
              pub fn tag(x: ExplicitU8) -> u8 {\n\
                  match x { ExplicitU8::Ten => 10, ExplicitU8::Twenty => 20 }\n\
              }\n"
            .as_slice(),
        ),
        (
            "explicit_negative_literal",
            b"pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
              pub fn read_discr(v: NarrowSigned) -> isize {\n\
                  match v { NarrowSigned::Neg => -1, NarrowSigned::Pos => 1 }\n\
              }\n"
            .as_slice(),
        ),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert!(output.status.success(), "{name}: {output:?}");
        let manifest = fixture.manifest();
        assert_eq!(manifest["schema_version"], 5, "{name}");
    }

    // Pure arithmetic array-length `AnonConst` (`2 + 2`) is admitted: simple
    // `[0u8; 2 + 2]` `.len()` bodies capture in crate scope, while an array of
    // references (`[&u8; 2 + 2]`) still fails closed on the unsupported element
    // type rather than on `AnonConst`.
    let array_ok_fixture =
        Capture::new(b"pub fn len_only() -> usize { let a = [0u8; 2 + 2]; a.len() }\n");
    let array_ok_out = array_ok_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(array_ok_out.status.success(), "{array_ok_out:?}");

    let array_len_fixture =
        Capture::new(b"pub fn len_only<'a>(x: &'a u8) -> usize { let a = [x; 2 + 2]; a.len() }\n");
    let array_len_out = array_len_fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(array_len_out.status.code(), Some(1), "{array_len_out:?}");
    let array_len_failure = status(&array_len_out);
    assert_eq!(array_len_failure["status"], "unsupported", "{array_len_failure}");
    assert!(
        !array_len_failure.to_string().contains("AnonConst")
            && array_len_failure.to_string().contains("outside the Profile v2 type fragment"),
        "{array_len_failure}"
    );
    array_len_fixture.assert_no_capture_artifacts();

    // Whole-crate scope continues to refuse `DefKind::AnonConst` items with
    // calls, `unsafe` blocks, external constants, or nested items fail-closed.
    let refused_anon_const_cases: &[(&str, &[u8])] = &[
        (
            "nested_array_in_discr",
            b"pub enum Nested { A = [0u8; 1].len() as isize, B = 2 }\n\
              pub fn tag(x: Nested) -> isize { match x { Nested::A => 1, Nested::B => 2 } }\n",
        ),
        (
            "const_unsafe_fn_call",
            b"const unsafe fn h(x: isize) -> isize { x }\n\
              pub enum E { A = unsafe { h(3) }, B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "const_fn_call",
            b"const fn helper() -> isize { 5 }\n\
              pub enum E { A = helper(), B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "external_size_of_call",
            b"pub enum E { A = core::mem::size_of::<usize>() as isize, B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "unsafe_block_literal",
            b"pub enum E { A = unsafe { 1 }, B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "external_const_ref",
            b"pub enum E { A = isize::MAX, B = 7 }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "nested_const_unsafe_fn",
            b"pub enum E {\n\
                  A = {\n\
                      const unsafe fn h(x: isize) -> isize { x }\n\
                      unsafe { h(3) }\n\
                  },\n\
                  B = 7,\n\
              }\n",
        ),
        (
            "nested_type_alias",
            b"pub enum E {\n\
                  A = {\n\
                      type Alias = isize;\n\
                      3 as Alias\n\
                  },\n\
                  B = 7,\n\
              }\n\
              pub fn ok() -> u8 { 0 }\n",
        ),
        (
            "nested_mod_fn",
            b"pub enum E {\n\
                  A = {\n\
                      mod m { pub fn f() -> u8 { 0 } }\n\
                      3\n\
                  },\n\
                  B = 7,\n\
              }\n",
        ),
    ];
    for (name, source) in refused_anon_const_cases {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("whole-crate obligation is unsupported: AnonConst"),
            "{name}: {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // A payload enum with explicit discriminants is a payload enum whose
    // direct tag holds those discriminants.
    let payload_enum = b"\
        #[repr(u8)]\n\
        pub enum WithPayload { A = 1, B(u8) = 2 }\n\
        pub fn get(w: &WithPayload) -> u8 { match w { WithPayload::A => 0, WithPayload::B(x) => *x } }\n";
    let fixture = Capture::new(payload_enum);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("AdtTagEncoding.direct"), "{lean}");
    assert!(lean.contains("[1, 2]"), "{lean}");
}

#[test]
fn required_consts_and_unevaluated_constants_capture_and_typecheck_in_lean() {
    let source = b"#[repr(i8)]\n\
        pub enum NarrowSigned { Neg = -1, Pos = 1 }\n\
        const NEG: NarrowSigned = NarrowSigned::Neg;\n\
        const ANSWER: u64 = 19 + 23;\n\
        const UNIT: () = ();\n\
        pub fn make_neg() -> NarrowSigned { NEG }\n\
        pub fn inline_const_ok() -> u64 {\n\
            const { assert!(core::mem::size_of::<usize>() == 8); }\n\
            ANSWER\n\
        }\n\
        pub fn make_unit() -> () { UNIT }\n";
    let fixture = Capture::new(source);
    let output = fixture
        .command()
        .args(["--select=make_neg", "--select=inline_const_ok", "--select=make_unit"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "expected required_consts capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 3);
    let lean_text = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(
        lean_text.contains("ConstLit.scalar (BitVec.ofNat 128 255)"),
        "expected evaluated NarrowSigned::Neg (-1i8 = 255) in Lean:\n{lean_text}"
    );
    assert!(
        lean_text.contains("ConstLit.scalar (BitVec.ofNat 128 42)"),
        "expected evaluated ANSWER (42) in Lean:\n{lean_text}"
    );
    assert!(
        lean_text.contains("ConstLit.zeroSized"),
        "expected evaluated UNIT zeroSized constant in Lean:\n{lean_text}"
    );
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

#[test]
fn required_consts_post_monomorphization_errors_fail_closed() {
    let dead_branch_pme = b"pub fn pme<T>() -> usize {\n\
            if false {\n\
                const { assert!(core::mem::size_of::<T>() > 0); }\n\
            }\n\
            1\n\
        }\n";
    let ok_fixture = Capture::new(dead_branch_pme);
    let ok_out = ok_fixture
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"pme","args":["usize"]}"#)
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "expected non-ZST PME check to pass:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );

    let fail_fixture = Capture::new(dead_branch_pme);
    let fail_out = fail_fixture
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"pme","args":["()"]}"#)
        .output()
        .unwrap();
    assert_eq!(fail_out.status.code(), Some(1), "{fail_out:?}");
    let failure = status(&fail_out);
    assert!(
        failure["status"] == "compiler_failed" || failure["status"] == "unsupported",
        "expected fail-closed PME refusal, got {failure}"
    );
    fail_fixture.assert_no_capture_artifacts();

    let promoted_pme = b"pub fn promoted_pme<T>() -> usize {\n\
            if false {\n\
                let _ = &const { assert!(core::mem::size_of::<T>() > 0); };\n\
            }\n\
            2\n\
        }\n";
    let promo_fail = Capture::new(promoted_pme);
    let promo_out = promo_fail
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"promoted_pme","args":["()"]}"#)
        .output()
        .unwrap();
    assert_eq!(promo_out.status.code(), Some(1), "{promo_out:?}");
    let promo_failure = status(&promo_out);
    assert!(
        promo_failure["status"] == "compiler_failed" || promo_failure["status"] == "unsupported",
        "expected fail-closed promoted PME refusal, got {promo_failure}"
    );
    promo_fail.assert_no_capture_artifacts();

    let assoc_const_pme = b"pub trait Guard: Sized {\n\
            const OK: usize = {\n\
                assert!(core::mem::size_of::<Self>() > 0);\n\
                core::mem::size_of::<Self>()\n\
            };\n\
        }\n\
        impl Guard for u64 {}\n\
        impl Guard for () {}\n\
        pub fn read_guard<T: Guard>() -> usize { T::OK }\n";
    let assoc_ok = Capture::new(assoc_const_pme);
    let assoc_ok_out = assoc_ok
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"read_guard","args":["u64"]}"#)
        .output()
        .unwrap();
    assert!(
        assoc_ok_out.status.success(),
        "expected associated const Guard::<u64> to pass:\n{}\n{}",
        stdout(&assoc_ok_out),
        stderr(&assoc_ok_out)
    );
    let assoc_lean = std::fs::read_to_string(assoc_ok.output.join("Captured.lean")).unwrap();
    assert!(assoc_lean.contains("ConstLit.scalar (BitVec.ofNat 128 8)"), "{assoc_lean}");

    let assoc_fail = Capture::new(assoc_const_pme);
    let assoc_fail_out = assoc_fail
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"read_guard","args":["()"]}"#)
        .output()
        .unwrap();
    assert_eq!(assoc_fail_out.status.code(), Some(1), "{assoc_fail_out:?}");
    assoc_fail.assert_no_capture_artifacts();
}

#[test]
fn immutable_provenance_free_static_read_captures_as_rodata_ref() {
    let source = br#"static ANSWER: u32 = 42; pub fn selected() -> u32 { ANSWER }"#;
    let fixture = Capture::new(source);
    let output = fixture.command().args(["--select=selected"]).output().unwrap();
    assert!(
        output.status.success(),
        "expected an immutable static read to capture: {} {}",
        stdout(&output),
        stderr(&output)
    );
    let lean_text = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(
        lean_text.contains("ConstLit.rodataRef"),
        "expected the static read to lower to a rodataRef constant: {lean_text}"
    );
}

#[test]
fn selected_unit_exempts_unused_static_address_consts() {
    // A `const` holding a pointer into a `static` (`&CRC32_BYTE_TABLE[0]`) is
    // outside the model, but it no longer refuses selected-unit captures when
    // no body uses it. Promoted `.rodata` fragments of a `const` table
    // (`&TABLE[1]`) capture, while a used `const` or promoted fragment that
    // points at a `static`, and a direct reference to a static whose bytes
    // hold provenance, stay refused.
    let source = br#"
pub static CRC32_BYTE_TABLE: [u32; 4] = [1, 2, 3, 4];
pub const FIRST: &u32 = &CRC32_BYTE_TABLE[0];
pub static P: &u8 = &1;
pub const TABLE: [u32; 4] = [5, 6, 7, 8];
pub fn selected(x: usize) -> usize { x.wrapping_add(1) }
pub fn promoted_table() -> u32 { let t: &u32 = &TABLE[1]; *t }
pub fn reads_first() -> u32 { *FIRST }
pub fn provenance_static() -> u8 { **(&P) }
"#;
    for root in ["selected", "promoted_table"] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg(format!("--select={root}")).output().unwrap();
        assert!(output.status.success(), "{root}: {} {}", stdout(&output), stderr(&output));
        if root == "promoted_table" {
            assert!(fixture.lean_source().contains("ConstLit.rodataRef"), "{root}");
        }
    }
    // `promoted_first`'s promoted `&FIRST` is a CTFE body that uses `FIRST`.
    let promoted_source =
        [&source[..], b"pub fn promoted_first() -> u32 { let r: &&u32 = &FIRST; **r }\n"].concat();
    for (root, needle) in [
        ("reads_first", "references to static `CRC32_BYTE_TABLE`"),
        ("promoted_first", "references to static `CRC32_BYTE_TABLE`"),
        ("provenance_static", "references to static `P`"),
    ] {
        let src = if root == "promoted_first" { &promoted_source[..] } else { &source[..] };
        let fixture = Capture::new(src);
        let output = fixture.command().arg(format!("--select={root}")).output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{root}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{root}: {failure}");
        assert!(failure.to_string().contains(needle), "{root}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
    // Whole-crate scope still checks every constant.
    let fixture = Capture::new(source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(
        status(&output).to_string().contains("references to static `CRC32_BYTE_TABLE` in `FIRST`"),
        "{output:?}"
    );
    fixture.assert_no_capture_artifacts();

    // The exemption covers only a `const` that takes an address and that no
    // other CTFE body uses: an unselected `const` that reads a `static`
    // directly, or reads it through `FIRST`, still refuses the capture.
    for (label, extra) in [
        ("direct_read", "#[allow(dead_code)]\nconst K: u32 = CRC32_BYTE_TABLE[1];\n"),
        ("read_through_const", "#[allow(dead_code)]\nconst K: u32 = *FIRST;\n"),
    ] {
        let combined = format!("{}{extra}", std::str::from_utf8(source).unwrap());
        let fixture = Capture::new(combined.as_bytes());
        let output = fixture.command().arg("--select=selected").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{label}: {output:?}");
        let failure = status(&output).to_string();
        assert!(failure.contains("references to static `CRC32_BYTE_TABLE`"), "{label}: {failure}");
        fixture.assert_no_capture_artifacts();
    }

    // Only `StaticRef` is exempt: an unrelated `const`
    // that calls `Location::caller()` still refuses a selected-unit capture.
    let caller_source = br#"
pub static CRC32_BYTE_TABLE: [u32; 4] = [1, 2, 3, 4];
pub const FIRST: &u32 = &CRC32_BYTE_TABLE[0];
#[allow(dead_code)]
const LINE: u32 = core::panic::Location::caller().line();
pub fn selected(x: usize) -> usize { x.wrapping_add(1) }
"#;
    let fixture = Capture::new(caller_source);
    let output = fixture.command().arg("--select=selected").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output).to_string();
    assert!(failure.contains("core::panic::Location"), "{failure}");
    assert!(!failure.contains("CRC32_BYTE_TABLE"), "{failure}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn pure_local_track_caller_const_fn_and_promoted_consts_capture() {
    let crate_scope_source = br#"
#[track_caller]
const fn checked_scale(v: u32) -> u32 {
    assert!(v > 0);
    v * 7
}

#[track_caller]
const fn my_const_panic() -> ! {
    panic!("unreachable in CTFE")
}

const SCALED: u32 = checked_scale(3);

#[track_caller]
fn tracked_add(a: u32, b: u32) -> u32 {
    assert!(b > 0, "nonzero");
    a.wrapping_add(b)
}

#[track_caller]
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper {
        const OK: u32;
    }
    impl Helper for () {
        const OK: u32 = if true { checked_scale(2) } else { my_const_panic() };
    }
    let promoted: &'static u32 = &42;
    tracked_add(x.wrapping_add(*promoted), SCALED)
}
"#;
    for extra in
        [&["--select=selected", "--panic=abort"][..], &["--scope=crate", "--panic=abort"][..]]
    {
        let fixture = Capture::new(crate_scope_source);
        let output = fixture.command().args(extra).output().unwrap();
        assert!(
            output.status.success(),
            "expected pure local #[track_caller] const fn, promoted const, and intra-crate call to capture ({extra:?}):\n{}\n{}",
            stdout(&output),
            stderr(&output)
        );
    }

    // Under `--select=selected`, CTFE auditing also visits unmonomorphized
    // nested generic impl associated constants without hitting whole-crate
    // generic `AssocConst` obligation refusal.
    let generic_assoc_const_source = br#"
#[track_caller]
const fn checked_scale(v: u32) -> u32 {
    assert!(v > 0);
    v * 7
}

#[track_caller]
const fn my_const_panic() -> ! {
    panic!("unreachable in CTFE")
}

#[track_caller]
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper {
        const OK: u32;
    }
    impl<T> Helper for T {
        const OK: u32 = if true { checked_scale(2) } else { my_const_panic() };
    }
    x
}
"#;
    let fixture = Capture::new(generic_assoc_const_source);
    let output = fixture.command().args(["--select=selected", "--panic=abort"]).output().unwrap();
    assert!(
        output.status.success(),
        "expected nested generic impl assoc const calling pure local #[track_caller] const fn to capture:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
}

#[test]
fn ctfe_caller_location_track_caller_and_ambient_intrinsics_fail_closed_in_all_scopes() {
    // 1. Direct `Location::caller()` inside a `const` item (`--scope=crate` and
    //    `--select=selected`, including when referenced only in a `match`
    //    pattern, array length, repeat count, type alias, or enum
    //    discriminant).
    let direct_const = br#"const HAS_PATH: bool = core::panic::Location::caller().file().len() > 0;
pub fn selected(x: u64) -> u64 {
    if HAS_PATH { x.wrapping_add(1) } else { x }
}
"#;
    for extra in [&["--scope=crate"][..], &["--select=selected"][..]] {
        let fix = Capture::new(direct_const);
        let out = fix.command().args(extra).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{extra:?}: {out:?}");
        let st = status(&out);
        assert_eq!(st["status"], "unsupported", "{extra:?}: {st}");
        assert!(
            st.to_string().contains("Location") || st.to_string().contains("caller"),
            "{extra:?}: {st}"
        );
        fix.assert_no_capture_artifacts();
    }

    // 2. Indirect `#[track_caller]` `const fn` helper AND untracked `const fn`
    //    helper that internally calls `Location::caller()`, plus indirect
    //    function-pointer and non-capturing closure calls in CTFE.
    let helper_cases: &[(&str, &[u8], &str)] = &[
        (
            "tracked_const_fn_helper_location",
            b"#[track_caller]\n\
              const fn tracked_line() -> u32 { core::panic::Location::caller().line() }\n\
              const LINE_OK: bool = tracked_line() > 0;\n\
              pub fn selected(x: u64) -> u64 { if LINE_OK { x } else { 0 } }\n",
            "Location",
        ),
        (
            "untracked_const_fn_calling_location_caller",
            b"const fn untracked_file_len() -> usize {\n\
                  core::panic::Location::caller().file().len()\n\
              }\n\
              const FILE_LEN: usize = untracked_file_len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(FILE_LEN) }\n",
            "Location",
        ),
        (
            "const_reified_track_caller_fn_ptr",
            b"#[track_caller]\n\
              const fn tracked_one() -> u64 { 1 }\n\
              const HAS_TRACKED_PTR: bool = {\n\
                  let _f: fn() -> u64 = tracked_one;\n\
                  true\n\
              };\n\
              pub fn selected(x: u64) -> u64 { if HAS_TRACKED_PTR { x } else { 0 } }\n",
            "track_caller",
        ),
        (
            "const_reified_location_caller_fn_ptr",
            b"const HAS_LOC_PTR: bool = {\n\
                  let _f: fn() -> &'static core::panic::Location<'static> =\n\
                      core::panic::Location::caller;\n\
                  true\n\
              };\n\
              pub fn selected(x: usize) -> usize { if HAS_LOC_PTR { x } else { 0 } }\n",
            "Location",
        ),
    ];
    for (label, src, needle) in helper_cases {
        for extra in [&["--scope=crate"][..], &["--select=selected"][..]] {
            let fix = Capture::new(src);
            let out = fix.command().args(extra).output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{label} {extra:?}: {out:?}");
            let st = status(&out);
            assert_eq!(st["status"], "unsupported", "{label} {extra:?}: {st}");
            assert!(
                st.to_string().contains(needle),
                "{label} {extra:?}: expected {needle:?} in {st}"
            );
            fix.assert_no_capture_artifacts();
        }
    }

    // 3. Inline `const { ... }` block, promoted `&const { ... }`, generic
    //    `--instantiate` inline const, and pre-MIR-folded constants (match
    //    pattern, array length, type-alias array length, impl header, and
    //    explicit enum discriminant) in `--select` / `--instantiate` mode.
    let pre_mir_and_inline_cases: &[(&str, &[u8], &[&str], &str)] = &[
        (
            "inline_const_block_select",
            b"pub fn selected(x: u64) -> u64 {\n\
                  if const { core::panic::Location::caller().line() > 0 } {\n\
                      x.wrapping_add(1)\n\
                  } else {\n\
                      x\n\
                  }\n\
              }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "inline_const_block_instantiate",
            b"pub fn generic_fn<T>(x: u64) -> u64 {\n\
                  if const { core::mem::size_of::<T>() > 0 && core::panic::Location::caller().column() > 0 } {\n\
                      x.wrapping_add(1)\n\
                  } else {\n\
                      x\n\
                  }\n\
              }\n",
            &["--instantiate", r#"{"path":"generic_fn","args":["u32"]}"#],
            "core::panic::Location",
        ),
        (
            "promoted_const_ref_select",
            b"pub fn selected(a: u64, b: u64) -> u64 {\n\
                  let r: &'static bool = &const { core::panic::Location::caller().line() > 0 };\n\
                  if *r { a } else { b }\n\
              }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "str_const_from_location_caller_select",
            b"const MSG: &str = core::panic::Location::caller().file();\n\
              pub fn selected() {\n\
                  let _s: &str = MSG;\n\
              }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "pattern_folded_const_select",
            b"const PAT_LOC: u32 = core::panic::Location::caller().line();\n\
              pub fn selected(x: u32) -> u32 {\n\
                  match x {\n\
                      PAT_LOC => 1,\n\
                      _ => 0,\n\
                  }\n\
              }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "array_len_const_select",
            b"const LEN_LOC: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              pub fn selected() -> usize { let arr = [0u8; LEN_LOC]; arr.len() }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "type_alias_array_len_select",
            b"const LEN_LOC: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              type Buf = [u8; LEN_LOC];\n\
              pub fn selected() -> usize { let arr: Buf = [0u8; LEN_LOC]; arr.len() }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "enum_discriminant_const_select",
            b"const DISCR_LOC: isize = (core::panic::Location::caller().line() > 0) as isize;\n\
              pub enum Flag { A = DISCR_LOC, B = 2 }\n\
              pub fn selected(f: Flag) -> Flag { f }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "ctfe_type_id_of_select",
            b"const SAME_TY: bool = {\n\
                  let _ = core::any::TypeId::of::<u32>();\n\
                  true\n\
              };\n\
              pub fn selected(x: u64) -> u64 { if SAME_TY { x } else { 0 } }\n",
            &["--select=selected"],
            "type_id",
        ),
        (
            "ctfe_const_type_name_unstable",
            b"#![feature(const_type_name)]\n\
              const NAME_LEN: usize = core::any::type_name::<u32>().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(NAME_LEN) }\n",
            &["--allow-unstable-feature=const_type_name", "--select=selected"],
            "type_name",
        ),
        (
            "static_ref_location_in_const_select",
            b"static S: &str = core::panic::Location::caller().file();\n\
              const NON_EMPTY: bool = S.len() > 0;\n\
              pub fn selected(x: u64) -> u64 {\n\
                  if NON_EMPTY { x.wrapping_add(1) } else { x }\n\
              }\n",
            &["--select=selected"],
            "references to static",
        ),
        (
            "static_ref_location_in_const_instantiate",
            b"static S: &str = core::panic::Location::caller().file();\n\
              const NON_EMPTY: bool = S.len() > 0;\n\
              pub fn generic_fn<T>(x: u64) -> u64 {\n\
                  if const { core::mem::size_of::<T>() > 0 && NON_EMPTY } { x.wrapping_add(1) } else { x }\n\
              }\n",
            &["--instantiate", r#"{"path":"generic_fn","args":["u32"]}"#],
            "references to static",
        ),
        (
            "static_ref_location_in_const_fn_select",
            b"static S: &str = core::panic::Location::caller().file();\n\
              const fn path_len() -> usize { S.len() }\n\
              const N: usize = path_len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "references to static",
        ),
        (
            "static_ref_location_in_array_len_select",
            b"static S: &[u8] = core::panic::Location::caller().file().as_bytes();\n\
              pub fn selected() -> usize { let arr = [0u8; S.len()]; arr.len() }\n",
            &["--select=selected"],
            "references to static",
        ),
        // A static whose allocation holds a pointer is not provenance-free
        // `.rodata`, so a runtime read of it keeps the `StaticRef` refusal.
        (
            "static_ref_provenance_bearing_select",
            br#"static BASE: u8 = 7; static PTR: &u8 = &BASE; pub fn selected() -> u8 { *PTR }"#,
            &["--select=selected"],
            "references to static",
        ),
        (
            "struct_field_array_len_location_in_size_of_select",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Helper([u8; BAD_LEN]);\n\
              const H_SZ: usize = core::mem::size_of::<Helper>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "nested_struct_field_location_in_size_of_select",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Inner([u8; BAD_LEN]);\n\
              #[allow(dead_code)]\n\
              struct Outer(Inner);\n\
              const H_SZ: usize = core::mem::size_of::<Outer>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "nested_enum_variant_field_location_in_size_of_select",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Inner([u8; BAD_LEN]);\n\
              #[allow(dead_code)]\n\
              enum Outer { A(Inner), B }\n\
              const H_SZ: usize = core::mem::size_of::<Outer>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "nested_array_and_assoc_ty_field_location_in_size_of_select",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Inner([u8; BAD_LEN]);\n\
              trait Tr { type Assoc; }\n\
              impl Tr for () { type Assoc = [Inner; 1]; }\n\
              #[allow(dead_code)]\n\
              struct Outer(<() as Tr>::Assoc);\n\
              const H_SZ: usize = core::mem::size_of::<Outer>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_size_of_qpath_select",
            b"trait Tr { type A; }\n\
              struct S;\n\
              impl Tr for S {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const N: usize = core::mem::size_of::<<S as Tr>::A>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_size_of_qpath_instantiate",
            b"trait Tr { type A; }\n\
              struct S;\n\
              impl Tr for S {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              pub fn generic_fn<T>(x: usize) -> usize {\n\
                  if const { core::mem::size_of::<<S as Tr>::A>() > 0 && core::mem::size_of::<T>() > 0 } {\n\
                      x.wrapping_add(1)\n\
                  } else {\n\
                      x\n\
                  }\n\
              }\n",
            &["--instantiate", r#"{"path":"generic_fn","args":["u32"]}"#],
            "core::panic::Location",
        ),
        (
            "assoc_ty_self_alias_qpath_select",
            b"trait Tr {\n\
                  type A;\n\
                  const N: usize;\n\
              }\n\
              struct S;\n\
              impl Tr for S {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
                  const N: usize = core::mem::size_of::<Self::A>();\n\
              }\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(<S as Tr>::N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_nested_projection_select",
            b"trait Tr1 { type A; }\n\
              trait Tr2 { type B; }\n\
              struct S;\n\
              impl Tr1 for () { type A = S; }\n\
              impl Tr2 for S {\n\
                  type B = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const N: usize = core::mem::size_of::<<<() as Tr1>::A as Tr2>::B>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_sig_ref_select",
            b"trait Tr { type Assoc; }\n\
              impl Tr for () {\n\
                  type Assoc = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              #[allow(private_interfaces)]\n\
              pub fn selected(a: &<() as Tr>::Assoc) -> usize { a.len() }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_sig_size_of_projection_select",
            b"trait Tr { type Assoc; }\n\
              impl Tr for () {\n\
                  type Assoc = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const H_SZ: usize = core::mem::size_of::<<() as Tr>::Assoc>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_alias_blanket_impl_select",
            b"trait Tr { type A; }\n\
              impl<T: ?Sized> Tr for T {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              type X<T> = <T as Tr>::A;\n\
              const N: usize = core::mem::size_of::<X<u8>>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_dyn_trait_object_qpath_select",
            b"trait Tr { type A; }\n\
              impl<T: ?Sized> Tr for T {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const N: usize = core::mem::size_of::<<dyn Send as Tr>::A>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_box_dyn_generic_impl_select",
            b"trait Tr { type A; }\n\
              impl<T: ?Sized> Tr for Box<T> {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              const N: usize = core::mem::size_of::<<Box<dyn Send> as Tr>::A>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
        (
            "assoc_ty_supertrait_ty_param_select",
            b"trait Super { type A; }\n\
              trait Sub: Super {}\n\
              struct S;\n\
              impl Super for S {\n\
                  type A = [u8; { core::panic::Location::caller().file().len() }];\n\
              }\n\
              impl Sub for S {}\n\
              const fn size_of_assoc<T: Sub>() -> usize {\n\
                  core::mem::size_of::<T::A>()\n\
              }\n\
              const N: usize = size_of_assoc::<S>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(N) }\n",
            &["--select=selected"],
            "core::panic::Location",
        ),
    ];
    for (label, src, args, expected) in pre_mir_and_inline_cases {
        let fix = Capture::new(src);
        let out = fix.command().args(*args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let st = status(&out);
        assert_eq!(st["status"], "unsupported", "{label}: {st}");
        let msg = st.to_string();
        assert!(
            msg.contains("CTFE ") && msg.contains(expected),
            "{label}: expected CTFE refusal containing {expected:?}, got {st}"
        );
        fix.assert_no_capture_artifacts();
    }
}

#[test]
fn whole_crate_admits_struct_and_enum_consts_and_refuses_invalid_consts() {
    // Struct-typed `AssocConst` / `Const` items, shaped like ebpf_core's
    // `#[repr(transparent)] MapFlags(u32)` bitflags, a struct-of-struct
    // const, an array-of-struct const, and non-heap payload-enum consts
    // (both byte-imaged and zero-sized) are all admitted in crate scope.
    let fixture = Capture::new(
        b"#[repr(transparent)]\n\
          pub struct Flags(u32);\n\
          impl Flags {\n\
              pub const A: Self = Self(1 << 0);\n\
              pub const B: Self = Self(1 << 1);\n\
              const ALL: u32 = Self::A.0 | Self::B.0;\n\
              pub const fn all() -> Self { Self(Self::ALL) }\n\
              pub const fn bits(&self) -> u32 { self.0 }\n\
          }\n\
          pub struct Pair { pub lo: Flags, pub hi: Flags }\n\
          pub const PAIR: Pair = Pair { lo: Flags::A, hi: Flags::B };\n\
          pub const TABLE: [Flags; 2] = [Flags::A, Flags::B];\n\
          pub fn table_bits(i: usize) -> u32 { if i < 2 { TABLE[i].0 } else { 0 } }\n\
          #[repr(u8)]\n\
          pub enum Kind { Unknown = 10, Known(u32) = 20 }\n\
          pub const KIND_NONE: Kind = Kind::Unknown;\n\
          pub const KIND_FIVE: Kind = Kind::Known(5);\n\
          pub const RES_OK: Result<u32, u8> = Ok(7);\n\
          pub enum ZstPayload { Only(()) }\n\
          pub const ZST_PAYLOAD: ZstPayload = ZstPayload::Only(());\n\
          pub fn use_consts() -> u32 {\n\
              let _ = ZST_PAYLOAD;\n\
              let a = match KIND_NONE { Kind::Unknown => 1, Kind::Known(x) => x };\n\
              let b = match KIND_FIVE { Kind::Unknown => 0, Kind::Known(x) => x };\n\
              let c = match RES_OK { Ok(x) => x, Err(_) => 0 };\n\
              a + b + c\n\
          }\n",
    );
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{}\n{}", stdout(&output), stderr(&output));
    let manifest = fixture.manifest();
    let census = manifest["census"].as_array().unwrap();
    for (path, kind) in [
        ("Flags::A", "AssocConst"),
        ("Flags::B", "AssocConst"),
        ("Flags::ALL", "AssocConst"),
        ("PAIR", "Const"),
        ("TABLE", "Const"),
        ("KIND_NONE", "Const"),
        ("KIND_FIVE", "Const"),
        ("RES_OK", "Const"),
        ("ZST_PAYLOAD", "Const"),
    ] {
        let item = census
            .iter()
            .find(|item| item["path"] == path)
            .unwrap_or_else(|| panic!("{path} missing from census: {manifest}"));
        assert!(item["kind"].as_str().unwrap().starts_with(kind), "{item}");
        assert_eq!(item["required"], true, "{item}");
        assert_eq!(item["selected"], true, "{item}");
    }
    assert!(manifest["unsupported"].as_array().unwrap().is_empty(), "{manifest}");

    // Negatives stay fail-closed: an interior-mutable (`Cell`) struct const,
    // a `&'static` const whose value carries provenance, and a heap-owning
    // payload-enum const.
    for (name, source, expected) in [
        (
            "interior_mutable_const",
            b"use core::cell::Cell;\n\
              pub struct Counter { pub n: Cell<u32> }\n\
              pub const COUNTER: Counter = Counter { n: Cell::new(0) };\n"
                .as_slice(),
            "interior-mutable or unsafe-field constant type Counter is unsupported",
        ),
        (
            "static_ref_const",
            b"pub struct Wrap(pub u32);\n\
              pub const REF: &'static Wrap = &Wrap(7);\n"
                .as_slice(),
            "unsupported constant type &'{erased} Wrap",
        ),
        (
            "heap_enum_const",
            b"pub enum HeapEnum { Empty, Owned(Vec<u8>) }\n\
              pub const HEAP_ENUM: HeapEnum = HeapEnum::Owned(Vec::new());\n\
              pub fn read_heap_const() -> HeapEnum { HEAP_ENUM }\n"
                .as_slice(),
            "payload enum constant must select a heap-free owned variant",
        ),
        (
            "heap_struct_const",
            b"pub struct HeapStruct(pub Vec<u8>);\n\
              pub const HEAP_STRUCT: HeapStruct = HeapStruct(Vec::new());\n\
              pub fn read_heap_struct() -> HeapStruct { HEAP_STRUCT }\n"
                .as_slice(),
            "owning a heap buffer is unsupported",
        ),
        (
            "unused_heap_enum_const",
            b"pub enum HeapEnum { Empty, Owned(Vec<u8>) }\n\
              pub const HEAP_ENUM_UNUSED: HeapEnum = HeapEnum::Empty;\n"
                .as_slice(),
            "unsupported constant type",
        ),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        let matched = failure["unsupported"].as_array().unwrap().iter().any(|entry| {
            let path = entry["path"].as_str().unwrap_or("");
            let path_ok = match name {
                "interior_mutable_const" => path == "COUNTER",
                "static_ref_const" => path == "REF",
                "unused_heap_enum_const" => path == "HEAP_ENUM_UNUSED",
                "heap_struct_const" => path == "HEAP_STRUCT" || path == "read_heap_struct",
                _ => path == "HEAP_ENUM" || path == "read_heap_const",
            };
            path_ok && entry["reason"].as_str().unwrap_or("").contains(expected)
        });
        assert!(matched, "{name}: expected refusal containing {expected:?}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn ambient_source_location_and_module_path_builtin_macros_fail_closed_while_user_macros_pass() {
    let rejected_macro_cases: &[(&str, &[u8], &str)] = &[
        (
            "direct_file_macro",
            b"const F: usize = file!().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(F) }\n",
            "built-in `file!()` macro is unsupported",
        ),
        (
            "macro_rules_wrapped_file",
            b"macro_rules! wrapped_file { () => { file!() }; }\n\
              const F: usize = wrapped_file!().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(F) }\n",
            "built-in `file!()` macro is unsupported",
        ),
        (
            "concat_folded_file",
            b"const F: usize = concat!(\"p:\", file!()).len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(F) }\n",
            "built-in `file!()` macro is unsupported",
        ),
        (
            "use_aliased_core_file",
            b"use core::file as file_alias;\n\
              const F: usize = file_alias!().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(F) }\n",
            "built-in `file!()` macro is unsupported",
        ),
        (
            "line_macro",
            b"pub fn selected(x: u32) -> u32 { x.wrapping_add(line!()) }\n",
            "built-in `line!()` macro is unsupported",
        ),
        (
            "column_macro",
            b"pub fn selected(x: u32) -> u32 { x.wrapping_add(column!()) }\n",
            "built-in `column!()` macro is unsupported",
        ),
        (
            "module_path_macro",
            b"const M: usize = module_path!().len();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(M) }\n",
            "built-in `module_path!()` macro is unsupported",
        ),
    ];
    for (label, src, expected) in rejected_macro_cases {
        let fix = Capture::new(src);
        let out = fix.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let st = status(&out);
        assert_eq!(st["status"], "unsupported", "{label}: {st}");
        assert!(st.to_string().contains(expected), "{label}: expected {expected:?}, got {st}");
        fix.assert_no_capture_artifacts();
    }

    // Positive controls: user-defined `macro_rules! line` (shadowing the
    // prelude name without invoking `#[rustc_builtin_macro]`), pure `const fn`
    // helpers, `assert!` inside `const`, and top-level `#[track_caller]` on an
    // uncalled entry point must continue to capture cleanly (plus
    // `const { assert!(...) }` in `--select=selected` mode).
    let positive_src = br#"macro_rules! line {
    () => { 42u64 };
}
const fn pure_double(v: u64) -> u64 {
    v.wrapping_mul(2)
}
const BASE: u64 = {
    assert!(core::mem::size_of::<u64>() == 8);
    assert!(pure_double(3) == 6);
    pure_double(21)
};
#[track_caller]
pub fn selected(x: u64) -> u64 {
    x.wrapping_add(BASE).wrapping_add(line!())
}
"#;
    let pos_fix = Capture::new(positive_src);
    let pos_out = pos_fix.command().arg("--scope=crate").output().unwrap();
    assert!(
        pos_out.status.success(),
        "expected pure const fn + user macro_rules! + #[track_caller] entry to succeed:\n{}\n{}",
        stdout(&pos_out),
        stderr(&pos_out)
    );
    compile_captured_lean_if_trusted_sources_present(&pos_fix.output.join("Captured.lean"));

    let pos_inline_src = br#"#[allow(dead_code)]
struct GenericWrap<T>(T);
#[allow(dead_code)]
struct SelfRef<T>(*const SelfRef<T>, T);
trait EraseToU64 {
    type Out;
}
impl<T> EraseToU64 for T {
    type Out = u64;
}
const BASE: u64 = 42;
const WRAP_SZ: usize = {
    let _: Option<GenericWrap<u8>> = None;
    core::mem::size_of::<GenericWrap<u8>>()
};
const SELF_REF_SZ: usize = core::mem::size_of::<SelfRef<u8>>();
pub fn selected(x: u64) -> u64 {
    let v: <GenericWrap<u8> as EraseToU64>::Out = x;
    const {
        let _: Option<GenericWrap<u8>> = None;
        assert!(BASE == 42);
    };
    v.wrapping_add(BASE)
        .wrapping_add(WRAP_SZ as u64)
        .wrapping_add(SELF_REF_SZ as u64)
}
"#;
    let pos_inline_fix = Capture::new(pos_inline_src);
    let pos_inline_out = pos_inline_fix.selected_command().output().unwrap();
    assert!(
        pos_inline_out.status.success(),
        "expected generic local ADT size_of + self-referential pointer ADT + inline const assert \
         in selected mode to succeed:\n{}\n{}",
        stdout(&pos_inline_out),
        stderr(&pos_inline_out)
    );
    compile_captured_lean_if_trusted_sources_present(&pos_inline_fix.output.join("Captured.lean"));

    // Pure polymorphic pointer-recursive ADT (`size_of::<PolyRec<u8>>()`) must
    // capture cleanly without hitting any ADT expansion cycle or depth bound.
    let poly_rec_adt_src = br#"#[allow(dead_code)]
struct PolyRec<T>(*const PolyRec<(T, T)>, T);
const SZ: usize = core::mem::size_of::<PolyRec<u8>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(SZ)
}
"#;
    let poly_rec_adt_fix = Capture::new(poly_rec_adt_src);
    let poly_rec_adt_out = poly_rec_adt_fix.selected_command().output().unwrap();
    assert!(
        poly_rec_adt_out.status.success(),
        "expected pure polymorphic pointer-recursive ADT size_of to succeed:\n{}\n{}",
        stdout(&poly_rec_adt_out),
        stderr(&poly_rec_adt_out)
    );

    // Generic outer ADT wrapping an unsupported inner ADT, runtime parameter
    // types reaching a local enum with an unsupported explicit discriminant,
    // and ambient const/type defaults must all fail closed with `unsupported`.
    let extra_rejected_cases: &[(&str, &[u8], &str)] = &[
        (
            "generic_outer_adt_wrapping_rejected_inner",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct Inner([u8; BAD_LEN]);\n\
              #[allow(dead_code)]\n\
              struct GenericOuter<T>(T, Inner);\n\
              const H_SZ: usize = core::mem::size_of::<GenericOuter<u8>>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(H_SZ) }\n",
            "core::panic::Location",
        ),
        (
            "runtime_assoc_ty_local_enum_explicit_discr",
            b"const BAD_DISCR: u8 = (core::panic::Location::caller().line() > 0) as u8;\n\
              #[repr(u8)]\n\
              pub enum E { A = BAD_DISCR, B = 2 }\n\
              pub trait Tr { type Assoc; }\n\
              impl Tr for () { type Assoc = E; }\n\
              pub fn selected(x: <() as Tr>::Assoc) -> u8 { x as u8 }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_size_of",
            b"#[allow(dead_code)]\n\
              struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              const SZ: usize = core::mem::size_of::<Wrapper>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_nested_field_size_of",
            b"#[allow(dead_code)]\n\
              struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              #[allow(dead_code)]\n\
              struct Outer(Wrapper);\n\
              const SZ: usize = core::mem::size_of::<Outer>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_type_alias_size_of",
            b"#[allow(dead_code)]\n\
              struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              type WrapAlias = Wrapper;\n\
              pub fn selected(x: usize) -> usize {\n\
                  x.wrapping_add(core::mem::size_of::<WrapAlias>())\n\
              }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_assoc_ty_in_sig",
            b"#[allow(dead_code)]\n\
              pub struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              pub trait Tr { type Assoc; }\n\
              impl Tr for () { type Assoc = Wrapper; }\n\
              pub fn selected(_x: &<() as Tr>::Assoc, y: usize) -> usize { y }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_in_runtime_sig",
            b"#[allow(dead_code)]\n\
              pub struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              pub fn selected(_x: &Wrapper, y: usize) -> usize { y }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_erased_projection_in_runtime_sig",
            b"#[allow(dead_code)]\n\
              pub struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              pub trait EraseToUsize { type Out; }\n\
              impl<T> EraseToUsize for T { type Out = usize; }\n\
              pub fn selected(x: <Wrapper as EraseToUsize>::Out) -> usize { x }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_inline_const",
            b"#[allow(dead_code)]\n\
              struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);\n\
              pub fn selected(x: usize) -> usize {\n\
                  x.wrapping_add(const { core::mem::size_of::<Wrapper>() })\n\
              }\n",
            "core::panic::Location",
        ),
        (
            "omitted_type_default_size_of",
            b"const BAD_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;\n\
              #[allow(dead_code)]\n\
              struct WrapTy<T = [u8; BAD_LEN]>(T);\n\
              const SZ: usize = core::mem::size_of::<WrapTy>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }\n",
            "core::panic::Location",
        ),
        (
            "omitted_const_default_with_ty_param_size_of",
            b"#[allow(dead_code)]\n\
              struct BadDefaultWithTy<T, const N: usize = { core::panic::Location::caller().line() as usize }>(T, [u8; N]);\n\
              const SZ: usize = core::mem::size_of::<BadDefaultWithTy<u8>>();\n\
              pub fn selected(x: usize) -> usize { x.wrapping_add(SZ) }\n",
            "core::panic::Location",
        ),
    ];
    for (label, src, expected) in extra_rejected_cases {
        let fix = Capture::new(src);
        let out = fix.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let st = status(&out);
        assert_eq!(st["status"], "unsupported", "{label}: {st}");
        let msg = st.to_string();
        assert!(
            msg.contains("CTFE ") && msg.contains(expected),
            "{label}: expected CTFE refusal containing {expected:?}, got {st}"
        );
        fix.assert_no_capture_artifacts();
    }

    // Ambient CTFE in unused const-generic defaults or unselected trait impls
    // is refused crate-wide (consistent with built-in source-location macros),
    // while pure explicit overrides and omitted pure defaults capture cleanly.
    let explicit_const_default_override_src = br#"#[allow(dead_code)]
pub struct Wrapper<const N: usize = { core::panic::Location::caller().line() as usize }>([u8; N]);
const BAD_TY_LEN: usize = (core::panic::Location::caller().line() > 0) as usize + 1;
#[allow(dead_code)]
pub struct WrapTy<T = [u8; BAD_TY_LEN]>(T);
#[allow(dead_code)]
pub struct GoodDefault<T, const N: usize = { 2 + 2 }>(T, [u8; N]);
pub trait EraseToUsize {
    type Out;
}
impl<T> EraseToUsize for T {
    type Out = usize;
}
#[allow(dead_code)]
struct Outer(Wrapper<1>, WrapTy<u8>, GoodDefault<u8>);
type ExplicitAlias = Wrapper<1>;
const EXPLICIT_SZ: usize = {
    let _w: Option<Wrapper<1>> = None;
    let _a: Option<ExplicitAlias> = None;
    let _t: Option<WrapTy<u8>> = None;
    let _g: Option<GoodDefault<u8>> = None;
    core::mem::size_of::<Outer>()
};
pub fn selected(x: <Wrapper<1> as EraseToUsize>::Out) -> usize {
    let v: <ExplicitAlias as EraseToUsize>::Out = x;
    let inline_sz = const {
        let _w: Option<Wrapper<1>> = None;
        core::mem::size_of::<Wrapper<1>>()
    };
    let good_sz = const { core::mem::size_of::<GoodDefault<u8>>() };
    v.wrapping_add(EXPLICIT_SZ)
        .wrapping_add(inline_sz)
        .wrapping_add(good_sz)
}
"#;
    let explicit_fix = Capture::new(explicit_const_default_override_src);
    let explicit_out = explicit_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(
        &explicit_out,
        "crate-wide ambient const-generic default refused even when overridden",
    );
    let good_vs_bad_assoc_src = br#"trait Tr {
    type A;
}
struct Good;
impl Tr for Good {
    type A = u8;
}
struct Bad;
impl Tr for Bad {
    type A = [u8; { core::panic::Location::caller().file().len() }];
}
type X<T> = <T as Tr>::A;
const N: usize = core::mem::size_of::<<Good as Tr>::A>();
const N_ALIAS: usize = core::mem::size_of::<X<Good>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N).wrapping_add(N_ALIAS)
}
"#;
    let good_assoc_fix = Capture::new(good_vs_bad_assoc_src);
    let good_assoc_out = good_assoc_fix.selected_command().output().unwrap();
    assert_unsupported_location_audit(
        &good_assoc_out,
        "crate-wide ambient trait impl assoc type refused even when unselected",
    );

    // Pure explicit const-generic overrides and pure trait assoc projections
    // capture cleanly.
    let pure_defaults_and_assoc_src = br#"#[allow(dead_code)]
pub struct Wrapper<const N: usize = 3>([u8; N]);
#[allow(dead_code)]
pub struct GoodDefault<T, const N: usize = { 2 + 2 }>(T, [u8; N]);
pub trait Tr {
    type A;
}
pub struct Good;
impl Tr for Good {
    type A = u8;
}
type X<T> = <T as Tr>::A;
const N: usize = core::mem::size_of::<<Good as Tr>::A>()
    + core::mem::size_of::<X<Good>>()
    + core::mem::size_of::<Wrapper<1>>()
    + core::mem::size_of::<GoodDefault<u8>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(N)
}
"#;
    let pure_defaults_fix = Capture::new(pure_defaults_and_assoc_src);
    let pure_defaults_out = pure_defaults_fix.selected_command().output().unwrap();
    assert!(
        pure_defaults_out.status.success(),
        "expected pure defaults and assoc projections to succeed:\n{}\n{}",
        stdout(&pure_defaults_out),
        stderr(&pure_defaults_out)
    );

    // Benign projections referencing parent generic parameters (`Self::A` in a
    // trait default const, `<T as Tr2>::B` in a blanket impl, `T::A` and
    // `<T as Tr>::A` inside an inline const of an instantiated generic fn, and
    // parent `const N: usize` inside an impl assoc const / array length) must
    // resolve and capture cleanly.
    let parent_param_assoc_src = br#"pub trait Tr2 {
    type B;
}
pub trait Tr {
    type A;
    const N: usize = core::mem::size_of::<Self::A>();
}
pub struct S;
impl Tr2 for S {
    type B = u16;
}
impl<T: Tr2> Tr for T {
    type A = <T as Tr2>::B;
}
pub trait ConstCarrier<const N: usize> {
    type Arr;
    const LEN: usize = core::mem::size_of::<[u8; N]>();
}
impl<const N: usize> ConstCarrier<N> for () {
    type Arr = [u8; N];
}
pub fn selected(x: usize) -> usize {
    x.wrapping_add(<S as Tr>::N)
        .wrapping_add(const { core::mem::size_of::<<S as Tr>::A>() })
        .wrapping_add(<() as ConstCarrier<4>>::LEN)
        .wrapping_add(const { core::mem::size_of::<<() as ConstCarrier<4>>::Arr>() })
}
pub fn generic_fn<T: Tr>(x: usize) -> usize {
    let a = if const { core::mem::size_of::<T::A>() > 0 } { 1 } else { 0 };
    let b = if const { core::mem::size_of::<<T as Tr>::A>() > 0 } { 2 } else { 0 };
    x.wrapping_add(a).wrapping_add(b)
}
"#;
    let parent_select_fix = Capture::new(parent_param_assoc_src);
    let parent_select_out = parent_select_fix.selected_command().output().unwrap();
    assert!(
        parent_select_out.status.success(),
        "expected parent Self::A, blanket <T as Tr2>::B, and ConstParam projections to succeed:\n{}\n{}",
        stdout(&parent_select_out),
        stderr(&parent_select_out)
    );
    let parent_inst_fix = Capture::new(parent_param_assoc_src);
    let parent_inst_out = parent_inst_fix
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"generic_fn","args":["S"]}"#)
        .output()
        .unwrap();
    assert!(
        parent_inst_out.status.success(),
        "expected --instantiate generic_fn::<S> with T::A and <T as Tr>::A inline consts to succeed:\n{}\n{}",
        stdout(&parent_inst_out),
        stderr(&parent_inst_out)
    );

    compile_captured_lean_if_trusted_sources_present(
        &pure_defaults_fix.output.join("Captured.lean"),
    );
    compile_captured_lean_if_trusted_sources_present(
        &parent_select_fix.output.join("Captured.lean"),
    );
    compile_captured_lean_if_trusted_sources_present(&parent_inst_fix.output.join("Captured.lean"));
}

#[test]
fn captures_admit_sysroot_nonzero_pattern_range_sub_in_ctfe() {
    let const_src = br#"const NZ_SIZE: usize = core::mem::size_of::<core::num::NonZero<i128>>();
pub fn selected(x: usize) -> usize {
    x.wrapping_add(NZ_SIZE)
}
"#;
    let const_fix = Capture::new(const_src);
    let const_out = const_fix.selected_command().output().unwrap();
    assert!(
        const_out.status.success(),
        "expected signed NonZero<i128> size_of CTFE check to succeed:\n{}\n{}",
        stdout(&const_out),
        stderr(&const_out)
    );
    compile_captured_lean_if_trusted_sources_present(&const_fix.output.join("Captured.lean"));

    let trait_src = br#"pub trait Marker {
    fn tag()
    where
        Self: Sized;
}
impl Marker for core::num::NonZero<i128> {
    fn tag()
    where
        Self: Sized,
    {}
}
"#;
    let trait_fix = Capture::new(trait_src);
    let mut cmd = trait_fix.command();
    cmd.args([
        "--instantiate",
        r#"{"path":"<core::num::nonzero::NonZero<i128> as Marker>::tag","args":[]}"#,
    ]);
    let trait_out = cmd.output().unwrap();
    assert!(
        trait_out.status.success(),
        "expected impl Marker for NonZero<i128> with where Self: Sized to succeed:\n{}\n{}",
        stdout(&trait_out),
        stderr(&trait_out)
    );
    compile_captured_lean_if_trusted_sources_present(&trait_fix.output.join("Captured.lean"));
}

#[test]
fn captures_admit_nested_generic_impl_consts_and_local_macros_while_refusing_ambient_channels() {
    // Positive: `zerocopy`-style nested `LayoutFacts` helper with rigid trait
    // associated const, concrete field/method accesses, defaulted-param enum
    // pattern (`SizeInfo::SliceDst(TrailingSliceLayout { .. })`), local
    // declarative `macro_rules!`, and diverging `panic!("unreachable")` must
    // capture cleanly.
    let ok_src = br#"pub struct TrailingSlice<E = usize> {
    pub elem_size: E,
}
pub enum SizeKind<E = usize> {
    Sized { size: usize },
    SliceDst(TrailingSlice<E>),
}
pub struct LayoutDesc {
    pub kind: SizeKind,
}
impl LayoutDesc {
    pub const fn compute(&self) -> Result<usize, ()> {
        macro_rules! local_check {
            ($e:expr) => {
                if !$e {
                    panic!("failed");
                }
            };
        }
        match self.kind {
            SizeKind::Sized { size } => {
                local_check!(size <= usize::MAX);
                Ok(size)
            }
            SizeKind::SliceDst(TrailingSlice { elem_size }) => Ok(elem_size),
        }
    }
}
pub trait KnownMeta {
    const DESC: LayoutDesc;
}
impl KnownMeta for u32 {
    const DESC: LayoutDesc = LayoutDesc { kind: SizeKind::Sized { size: 4 } };
}
pub fn helper<T: ?Sized + KnownMeta>() -> usize {
    trait Facts {
        const VAL: usize;
    }
    impl<T: ?Sized> Facts for T
    where
        T: KnownMeta,
    {
        const VAL: usize = match T::DESC.kind {
            SizeKind::SliceDst(TrailingSlice { elem_size: 0 }) => usize::MAX,
            _ => match T::DESC.compute() {
                Ok(v) => v,
                Err(_) => panic!("unreachable"),
            },
        };
    }
    T::VAL
}
"#;
    let ok_fix = Capture::new(ok_src);
    let ok_out = ok_fix
        .command()
        .args(["--instantiate", r#"{"path":"helper","args":["u32"]}"#])
        .output()
        .unwrap();
    assert!(
        ok_out.status.success(),
        "expected pure nested generic impl const + local macro_rules! to capture cleanly:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    compile_captured_lean_if_trusted_sources_present(&ok_fix.output.join("Captured.lean"));

    // Negatives: uninstantiated nested generic impl assoc consts, mismatched
    // rigid assoc const args, defaulted trait assoc consts, ambient assoc const
    // types, concrete method calls with ambient bodies/required_consts, and
    // ambient built-in macros expanded by local `macro_rules!` must all fail
    // closed.
    let bad_cases: &[(&str, &[u8], &[&str])] = &[
        (
            "nested generic impl assoc const calling Location::caller()",
            br#"pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Tr { const BAD: usize; }
    impl<T> Tr for T {
        const BAD: usize = core::panic::Location::caller().file().len();
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const calling local #[track_caller] const fn with Location",
            br#"#[track_caller]
const fn tracked() -> usize { core::panic::Location::caller().line() as usize }
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Tr { const BAD: usize; }
    impl<T> Tr for T {
        const BAD: usize = tracked();
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const referencing mismatched blanket <T as Tr<u16>>::EVIL",
            br#"pub trait Tr<U> { const EVIL: usize; }
impl<T> Tr<u16> for T {
    const EVIL: usize = core::panic::Location::caller().file().len();
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T: Tr<u8>> Helper for T {
        const VAL: usize = <T as Tr<u16>>::EVIL;
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const referencing defaulted trait assoc const",
            br#"pub trait DefTr {
    const EVIL: usize = core::panic::Location::caller().file().len();
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T: DefTr> Helper for T {
        const VAL: usize = T::EVIL;
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const referencing rigid assoc const with ambient type",
            br#"pub trait BadTyTr {
    const X: [u8; core::panic::Location::caller().file().len()];
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T: BadTyTr> Helper for T {
        const VAL: usize = { let _ = T::X; 0 };
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const calling concrete const method with Location::caller()",
            br#"pub struct Concrete;
impl Concrete {
    pub const fn bad(&self) -> usize {
        core::panic::Location::caller().file().len()
    }
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T> Helper for T {
        const VAL: usize = Concrete.bad();
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "nested generic fn calling concrete method with inline const Location::caller()",
            br#"pub struct Concrete;
impl Concrete {
    pub fn bad(&self) -> usize {
        const { core::panic::Location::caller().file().len() }
    }
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    fn g<T>() {
        let _ = Concrete.bad();
    }
    x
}
"#,
            &["caller locations depend on build paths"],
        ),
        (
            "local macro_rules! expanding file!() inside selected body",
            br#"pub fn selected(x: usize) -> usize {
    macro_rules! bad_file {
        () => { file!().len() };
    }
    x.wrapping_add(bad_file!())
}
"#,
            &["built-in `file!()` macro is unsupported"],
        ),
        (
            "nested generic impl assoc const calling polymorphic wrapper -> tracked Location",
            br#"#[track_caller]
const fn tracked() -> usize { core::panic::Location::caller().line() as usize }
const fn wrapper<U>() -> usize { tracked() }
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T> Helper for T {
        const VAL: usize = wrapper::<T>();
    }
    x
}
"#,
            &["Location", "caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const calling 0-param const fn wrapper -> tracked Location",
            br#"#[track_caller]
const fn tracked() -> usize { core::panic::Location::caller().line() as usize }
const fn wrapper() -> usize { tracked() }
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T> Helper for T {
        const VAL: usize = wrapper();
    }
    x
}
"#,
            &["Location", "caller locations depend on build paths"],
        ),
        (
            "nested generic impl assoc const calling user #[track_caller] diverging const fn with Location",
            br#"#[track_caller]
const fn my_panic() -> ! {
    let _ = core::panic::Location::caller();
    panic!("boom")
}
pub fn selected(x: u32) -> u32 {
    #[allow(dead_code)]
    trait Helper { const VAL: usize; }
    impl<T> Helper for T {
        const VAL: usize = if true { 0 } else { my_panic() };
    }
    x
}
"#,
            &["Location", "caller locations depend on build paths"],
        ),
    ];
    for &(label, src, needles) in bad_cases {
        let fix = Capture::new(src);
        let out = fix.selected_command().output().unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected {label} to fail closed:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
        let body = status(&out);
        assert_eq!(body["status"], "unsupported", "{label}: {body}");
        let body_str = body.to_string();
        assert!(
            needles.iter().any(|n| body_str.contains(n)),
            "{label}: expected one of {needles:?} in {body}"
        );
        fix.assert_no_capture_artifacts();
    }
}
