// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Raw pointers, pointer casts, NonNull, retags, place mentions, and
//! reference/wide-pointer locals.

use crate::common::*;

#[test]
fn retag_flags_are_recorded_on_scalar_use_and_reference_assignments_are_refused() {
    let scalar_fixture = Capture::new(b"pub fn selected(x: u64) -> u64 { x }\n");
    let output = scalar_fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = scalar_fixture.manifest();
    let stmt = &manifest["program"]["bodies"][0]["blocks"][0]["statements"][0];
    assert_eq!(stmt["value"]["kind"], "use", "{stmt}");
    assert_eq!(stmt["value"]["with_retag"], true, "{stmt}");
    let lean = std::fs::read_to_string(scalar_fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.Rvalue.use"), "{lean}");
    assert!(!lean.contains("Rvalue.unsupported"), "{lean}");

    let ref_fixture = Capture::new(b"pub fn selected(x: &u64) -> &u64 { x }\n");
    let output = ref_fixture.selected_command().output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(ref_fixture.manifest()["program"]["mir_profile_version"], 2);
    let ref_lean = std::fs::read_to_string(ref_fixture.output.join("Captured.lean")).unwrap();
    assert!(ref_lean.contains("Trusted.MirAst.Rvalue.useRetag"), "{ref_lean}");

    let unsupported_ref = Capture::new(b"pub fn selected<'a>(x: &'a mut &'a str) -> &'a mut &'a str { x }\n");
    let output = unsupported_ref.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(status(&output)["status"], "unsupported", "{output:?}");
    unsupported_ref.assert_no_capture_artifacts();
}

#[test]
fn raw_str_pointer_casts_capture() {
    // Raw `*const str` / `*mut str` are wide `(ptr, byte_len)` pointers with
    // no validity invariant on their target, so Profile v2 admits them as
    // locals and admits `PtrToPtr` casts between them, raw slice pointers,
    // and thin raw pointers. `str_ptr_to_bytes` and `bytes_to_str_ptr` are
    // the casts `zerocopy`'s `KnownLayout for str` performs in
    // `pointer_to_metadata` and `raw_from_ptr_len`.
    let str_casts_ok = b"pub fn str_ptr_to_bytes(p: *mut str) -> *mut [u8] {\n\
            p as *mut [u8]\n\
        }\n\
        pub fn bytes_to_str_ptr(p: *mut [u8]) -> *mut str {\n\
            p as *mut str\n\
        }\n\
        pub fn const_bytes_to_str_ptr(p: *const [u8]) -> *const str {\n\
            p as *const str\n\
        }\n\
        pub fn str_ptr_mut_to_const(p: *mut str) -> *const str {\n\
            p as *const str\n\
        }\n\
        pub fn str_ptr_to_thin(p: *const str) -> *const u8 {\n\
            p as *const u8\n\
        }\n\
        pub fn const_str_ptr_id(p: *const str) -> *const str {\n\
            p\n\
        }\n\
        pub fn mut_str_ptr_id(p: *mut str) -> *mut str {\n\
            p\n\
        }\n\
        pub fn non_utf8_raw_str_roundtrip_byte(b0: u8, b1: u8, b2: u8, b3: u8, idx: usize) -> u8 {\n\
            let mut buf: [u8; 4] = [b0, b1, b2, b3];\n\
            let slice_ptr: *mut [u8] = &raw mut buf;\n\
            let str_mut: *mut str = slice_ptr as *mut str;\n\
            let str_const: *const str = str_mut as *const str;\n\
            let back_slice: *const [u8] = str_const as *const [u8];\n\
            unsafe { (*back_slice)[idx] }\n\
        }\n\
        pub fn raw_str_zeroed_is_null() -> u8 {\n\
            let p: *mut str = unsafe { core::mem::zeroed() };\n\
            let thin: *mut u8 = p as *mut u8;\n\
            if thin.is_null() { 1 } else { 0 }\n\
        }\n\
        pub fn raw_str_to_thin_read(b0: u8, b1: u8) -> u8 {\n\
            let mut buf: [u8; 2] = [b0, b1];\n\
            let slice_ptr: *mut [u8] = &raw mut buf;\n\
            let str_ptr: *const str = (slice_ptr as *mut str) as *const str;\n\
            let thin: *const u8 = str_ptr as *const u8;\n\
            unsafe { *thin }\n\
        }\n\
        pub struct RawStrHolder { pub p: *const str }\n\
        pub fn raw_str_struct_field(s: RawStrHolder) -> usize {\n\
            let _ = s;\n\
            0\n\
        }\n\
        pub struct RawStrWrap { pub p: *const str, pub q: *mut str }\n\
        pub fn raw_str_struct_id(w: RawStrWrap) -> *const str { w.p }\n\
        pub struct MutStrWrap<'a> { pub s: &'a mut str }\n\
        pub fn mut_str_id(s: &mut str) -> &mut str { s }\n\
        pub fn mut_str_len(s: &mut str) -> usize { s.as_bytes().len() }\n\
        pub fn mut_str_reborrow_bytes(s: &mut str) -> usize { s.as_bytes().len() }\n\
        pub fn mut_str_nested_local(s: &mut str) -> usize {\n\
            let r: &&mut str = &s;\n\
            (*r).as_bytes().len()\n\
        }\n\
        pub fn mut_str_struct_len(w: MutStrWrap<'_>) -> usize { w.s.as_bytes().len() }\n";
    let ok_fixture = Capture::new(str_casts_ok);
    let ok_out = ok_fixture
        .command()
        .args([
            "--select=str_ptr_to_bytes",
            "--select=bytes_to_str_ptr",
            "--select=const_bytes_to_str_ptr",
            "--select=str_ptr_mut_to_const",
            "--select=str_ptr_to_thin",
            "--select=const_str_ptr_id",
            "--select=mut_str_ptr_id",
            "--select=non_utf8_raw_str_roundtrip_byte",
            "--select=raw_str_zeroed_is_null",
            "--select=raw_str_to_thin_read",
            "--select=raw_str_struct_field",
            "--select=raw_str_struct_id",
            "--select=mut_str_id",
            "--select=mut_str_len",
            "--select=mut_str_reborrow_bytes",
            "--select=mut_str_nested_local",
            "--select=mut_str_struct_len",
        ])
        .output()
        .unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");
    let ok_manifest = ok_fixture.manifest();
    assert_eq!(ok_manifest["program"]["mir_profile_version"], 2);
    let ok_lean = ok_fixture.lean_source();
    assert!(ok_lean.contains("CastKind.ptrToPtr"), "{ok_lean}");
    assert!(ok_lean.contains("CoreCallOp.memZeroed"), "{ok_lean}");
    compile_captured_lean_if_trusted_sources_present(&ok_fixture.output.join("Captured.lean"));

    // `*const str as *mut str`, static raw `str` pointer constants, and
    // `Box<str>` stay refused fail-closed.
    for (label, bad_src, needle) in [
        (
            "const_to_mut",
            &b"pub fn selected(p: *const str) -> *mut str { p as *mut str }\n"[..],
            "`*const T` to `*mut T`",
        ),
        (
            "box_str",
            &b"pub fn selected(s: Box<str>) -> Box<str> { s }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "static_const",
            &b"const P: *const str = \"ok\" as *const str;\npub fn selected() -> *const str { P }\n"[..],
            "unsupported",
        ),
    ] {
        let bad_fixture = Capture::new(bad_src);
        let bad_out = bad_fixture.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{label}: {bad_out:?}");
        let bad_status = status(&bad_out);
        assert_eq!(bad_status["status"], "unsupported", "{label}: {bad_status}");
        assert!(
            bad_status.to_string().contains(needle),
            "{label}: expected `{needle}` refusal, got {bad_status}"
        );
        bad_fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn ptr_to_ptr_distinct_slice_elements_and_usize_offset_capture() {
    // Distinct admitted slice element `PtrToPtr` casts capture cleanly in
    // Profile v2, while `*const [T] as *mut [U]` remains refused fail-closed.
    let slice_casts_ok = b"pub fn slice_const_cast(p: *const [u8]) -> *const [u16] {\n\
            p as *const [u16]\n\
        }\n\
        pub fn slice_mut_cast(p: *mut [u8]) -> *mut [u32] {\n\
            p as *mut [u32]\n\
        }\n\
        pub fn slice_mut_to_const_cast(p: *mut [u32]) -> *const [u8] {\n\
            p as *const [u8]\n\
        }\n";
    let ok_fixture = Capture::new(slice_casts_ok);
    let ok_out = ok_fixture
        .command()
        .args([
            "--select=slice_const_cast",
            "--select=slice_mut_cast",
            "--select=slice_mut_to_const_cast",
        ])
        .output()
        .unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");
    let ok_manifest = ok_fixture.manifest();
    assert_eq!(ok_manifest["program"]["mir_profile_version"], 2);
    let ok_lean = ok_fixture.lean_source();
    assert!(ok_lean.contains("CastKind.ptrToPtr"), "{ok_lean}");

    let slice_const_to_mut = b"pub fn selected(p: *const [u8]) -> *mut [u16] {\n\
            p as *mut [u16]\n\
        }\n";
    let bad_fixture = Capture::new(slice_const_to_mut);
    let bad_out = bad_fixture.selected_command().output().unwrap();
    assert_eq!(bad_out.status.code(), Some(1), "{bad_out:?}");
    let bad_status = status(&bad_out);
    assert_eq!(bad_status["status"], "unsupported", "{bad_status}");
    assert!(
        bad_status.to_string().contains("`*const T` to `*mut T`"),
        "expected const-to-mut refusal, got {bad_status}"
    );
    bad_fixture.assert_no_capture_artifacts();

    // End-to-end `rustc` MIR extraction and `ir::Program::try_new` admission
    // of `BinOp::Offset` with `usize` RHS under `--stdlib-crate=core`:
    // `core::intrinsics::offset(p, n: usize)` clears `extract` and
    // `check_binary_types` (`unsupported: []`) and stops solely at
    // `--stdlib-crate`'s Profile-v1-only policy gate, whereas a non-pointer-
    // width `u32` RHS is rejected per-body inside `check_binary_types`.
    let offset_usize_core = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u16 {}\n\
        impl Copy for usize {}\n\
        impl Copy for *const u16 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn offset<Ptr: Copy, Delta: Copy>(dst: Ptr, offset: Delta) -> Ptr;\n\
        pub unsafe fn selected(p: *const u16, n: usize) -> *const u16 {\n\
            unsafe { offset(p, n) }\n\
        }\n";
    let off_ok_fix = Capture::new(offset_usize_core);
    let off_ok_out = off_ok_fix
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(off_ok_out.status.code(), Some(1), "{off_ok_out:?}");
    let off_ok_status = status(&off_ok_out);
    assert_eq!(off_ok_status["status"], "unsupported", "{off_ok_status}");
    assert_eq!(
        off_ok_status["unsupported"],
        serde_json::json!([]),
        "usize BinOp::Offset must clear body extraction & IR checks: {off_ok_status}"
    );
    assert!(
        off_ok_status.to_string().contains("--stdlib-crate admits only Profile v1 bodies"),
        "expected Profile-v1-only stdlib gate after IR admission, got {off_ok_status}"
    );
    off_ok_fix.assert_no_capture_artifacts();

    let offset_u32_core = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u16 {}\n\
        impl Copy for u32 {}\n\
        impl Copy for *const u16 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn offset<Ptr: Copy, Delta: Copy>(dst: Ptr, offset: Delta) -> Ptr;\n\
        pub unsafe fn selected(p: *const u16, n: u32) -> *const u16 {\n\
            unsafe { offset(p, n) }\n\
        }\n";
    let off_bad_fix = Capture::new(offset_u32_core);
    let off_bad_out = off_bad_fix
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(off_bad_out.status.code(), Some(1), "{off_bad_out:?}");
    let off_bad_status = status(&off_bad_out);
    assert_eq!(off_bad_status["status"], "unsupported", "{off_bad_status}");
    assert!(
        off_bad_status.to_string().contains("invalid pointer offset types"),
        "expected check_binary_types refusal on u32 RHS, got {off_bad_status}"
    );
    off_bad_fix.assert_no_capture_artifacts();
}

#[test]
fn mir_preserve_ub_retains_bare_and_projected_place_mentions() {
    // `-Zmir-preserve-ub` disables `RemovePlaceMention` before
    // `Runtime(PostCleanup)`. A bare unprojected `Sized` local mention survives
    // into `capture.json` as `place_mention` and renders cleanly to Lean.
    let bare = Capture::new(
        b"pub fn selected(x: u64) -> u64 {\n\
              let _ = x;\n\
              x\n\
          }\n",
    );
    let output = bare.selected_command().output().unwrap();
    assert!(
        output.status.success(),
        "bare PlaceMention capture failed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = bare.manifest();
    assert_eq!(manifest["configuration"]["mir_preserve_ub"], true);
    let has_place_mention = manifest["program"]["bodies"][0]["blocks"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|bb| bb["statements"].as_array().unwrap())
        .any(|stmt| stmt["kind"] == "place_mention");
    assert!(
        has_place_mention,
        "expected -Zmir-preserve-ub to preserve PlaceMention in Runtime(PostCleanup) MIR: {manifest}"
    );
    let captured_lean = bare.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(
        lean_text.contains("Trusted.MirAst.StatementKind.nop"),
        "expected bare PlaceMention to render as StatementKind.nop in Captured.lean:\n{lean_text}"
    );
    compile_captured_lean_if_trusted_sources_present(&captured_lean);

    // `let _ = p.0;` emits a projected `PlaceMention((_1.0: u64))`. Without
    // `-Zmir-preserve-ub`, `RemovePlaceMention` would erase it; with it,
    // capture records it as `place_mention_place`, which renders as
    // `StatementKind.placeMention` (a non-moving read in Profile v2).
    let projected = Capture::new(
        b"pub fn selected(p: (u64, bool)) -> u64 {\n\
              let _ = p.0;\n\
              p.0\n\
          }\n",
    );
    assert_projected_place_mention_captured(&projected);

    // `match (*p).f { .. }` mentions the scrutinee through the reference
    // (`PlaceMention((*_1).1)`) before reading its discriminant.
    let deref = Capture::new(
        b"pub struct S {\n\
              pub a: u32,\n\
              pub f: Option<u64>,\n\
          }\n\
          pub fn selected(p: &S) -> u64 {\n\
              match p.f {\n\
                  Some(x) => x,\n\
                  None => 0,\n\
              }\n\
          }\n",
    );
    assert_projected_place_mention_captured(&deref);

    // A mention is checked as a read of its place: `let _ = *s;` with an
    // unsized pointee is refused as any unsized deref read is.
    let unsized_deref = Capture::new(
        b"pub fn selected(s: &[u8]) -> usize {\n\
              let _ = *s;\n\
              0\n\
          }\n",
    );
    let output = unsized_deref.selected_command().output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("unsized deref of"),
        "expected the mentioned place to be checked as a read, got {failure}"
    );
    unsized_deref.assert_no_capture_artifacts();
}

/// Assert that `capture` succeeds, records a `place_mention_place`
/// statement, and renders it as `StatementKind.placeMention`.
fn assert_projected_place_mention_captured(capture: &Capture) {
    let output = capture.selected_command().output().unwrap();
    assert!(
        output.status.success(),
        "projected PlaceMention capture failed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = capture.manifest();
    let has_projected = manifest["program"]["bodies"][0]["blocks"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|bb| bb["statements"].as_array().unwrap())
        .any(|stmt| stmt["kind"] == "place_mention_place");
    assert!(has_projected, "expected a place_mention_place statement: {manifest}");
    let captured_lean = capture.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(
        lean_text.contains("Trusted.MirAst.StatementKind.placeMention"),
        "expected StatementKind.placeMention in Captured.lean:\n{lean_text}"
    );
    compile_captured_lean_if_trusted_sources_present(&captured_lean);
}

#[test]
fn captures_profile_v2_slice_and_raw_pointer_bodies_while_keeping_v1_scalar_unchanged() {
    let v2_src = b"\
        pub unsafe fn split_slice<'a>(s: &'a [u8], mid: usize) -> (&'a [u8], &'a [u8]) {\n\
            unsafe { (s.get_unchecked(..mid), s.get_unchecked(mid..)) }\n\
        }\n\
        pub unsafe fn load_u32(p: *const u32) -> u32 {\n\
            unsafe { *p }\n\
        }\n\
        pub unsafe fn store_u8(p: *mut u8, v: u8) {\n\
            unsafe { *p = v; }\n\
        }\n";
    let v2 = Capture::new(v2_src);
    let out = v2.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "Profile v2 capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = v2.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(v2.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("mirProfileVersion := 2"), "{lean}");
    assert!(lean.contains("MirTy.slice"), "{lean}");
    assert!(lean.contains("MirTy.rawPtr"), "{lean}");
    assert!(lean.contains("CoreCallOp."), "{lean}");

    // Pure scalar Profile v1 crates must remain at mir_profile_version == 1.
    let v1 = Capture::new(b"pub fn xor(a: u64, b: u64) -> u64 { a ^ b }\n");
    let v1_out = v1.command().arg("--scope=crate").output().unwrap();
    assert!(v1_out.status.success(), "{v1_out:?}");
    assert_eq!(v1.manifest()["program"]["mir_profile_version"], 1);
}

#[test]
fn profile_v2_refuses_unsupported_pointer_casts_and_unsized_types() {
    for (name, source) in [
        (
            "ptr-transmute",
            "pub unsafe fn selected(p: *const u8) -> usize {\n\
                 unsafe { core::mem::transmute::<*const u8, usize>(p) }\n\
             }\n",
        ),
        ("str-slice", "pub fn selected(s: &str) -> usize { s.len() }\n"),
        (
            "ptr-offset-from",
            "pub unsafe fn selected(p: *const u8, q: *const u8) -> isize {\n\
                 unsafe { p.offset_from(q) }\n\
             }\n",
        ),
        ("nested-ref", "pub fn selected<'a>(r: &'a &'a u8) -> u8 { **r }\n"),
        (
            "ptr-to-ref",
            "pub unsafe fn selected<'a>(p: *mut &'a u8, x: &'a u8) {\n\
                 unsafe { *p = x; }\n\
             }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_refuses_const_to_mut_pointer_casts() {
    // Profile v2 models no aliasing rules, so a `*const T` to `*mut T` cast
    // would let a body write to an immutable binding (undefined behavior that
    // v2 would otherwise execute without a fault).
    for (name, source) in [
        (
            "immutable-local",
            "pub fn selected() -> u32 {\n\
                 let x: u32 = 1;\n\
                 let p = &raw const x as *mut u32;\n\
                 unsafe { *p = 2 };\n\
                 x\n\
             }\n",
        ),
        (
            "const-param",
            "pub unsafe fn selected(p: *const u32) {\n\
                 unsafe { *(p as *mut u32) = 2 }\n\
             }\n",
        ),
        (
            "const-slice-param",
            "pub unsafe fn selected(p: *const [u8]) -> *mut [u8] { p as *mut [u8] }\n",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_refused(name, &fixture, &output, "`*const T` to `*mut T`");
    }
}

#[test]
fn fake_for_ptr_metadata_admits_safe_mut_slice_patterns_and_refuses_real_raw_ptr_mixing() {
    let safe_mut_slice_source = br#"#![no_std]
#![forbid(unsafe_code)]

pub fn is_empty_mut_slice(s: &mut [u8]) -> bool {
    matches!(s, [])
}

pub fn classify_mut_slice(s: &mut [u16], out: &mut u8) -> usize {
    match s {
        [] => {
            *out = 0;
            0
        }
        [_] => {
            *out = 1;
            1
        }
        [_, _, ..] => {
            *out = 2;
            s.len()
        }
    }
}

pub fn two_mut_slice_pats(a: &mut [u8], b: &mut [u32], v: u32) -> u32 {
    if matches!(a, []) && matches!(b, [_]) { v } else { 0 }
}
"#;
    let ok_fix = Capture::new(safe_mut_slice_source);
    let ok_out = ok_fix.command().arg("--scope=crate").output().unwrap();
    assert!(
        ok_out.status.success(),
        "expected safe &mut [T] slice pattern functions to capture cleanly:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let manifest = ok_fix.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 3);
    let manifest_str = manifest.to_string();
    assert!(
        manifest_str.contains("\"fake_address_of\""),
        "expected FakeAddressOf in capture.json, got {manifest_str}"
    );
    let lean_path = ok_fix.output.join("Captured.lean");
    let lean_src = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean_src.contains("Trusted.MirAst.Rvalue.fakeAddressOf"), "{lean_src}");
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Real raw-pointer locals mixed with `&mut [u8]` (even alongside a valid
    // `FakeForPtrMetadata` slice pattern) must still fail closed with the
    // mixed-locals refusal.
    for (name, bad_src) in [
        (
            "mut_slice_to_raw_cast",
            &b"#![no_std]\npub fn f(s: &mut [u8]) -> *const [u8] { s as *const [u8] }\n"[..],
        ),
        (
            "mut_slice_pat_plus_raw_borrow",
            &b"#![no_std]\npub fn f(s: &mut [u8], x: u8) -> bool {\n    let p = &raw const x;\n    let _ = p;\n    matches!(s, [])\n}\n"[..],
        ),
        (
            "mut_slice_pat_plus_raw_param",
            &b"#![no_std]\npub unsafe fn f(s: &mut [u8], p: *const u8) -> u8 {\n    if matches!(s, []) { 0 } else { unsafe { *p } }\n}\n"[..],
        ),
    ] {
        let bad_fix = Capture::new(bad_src);
        let bad_out = bad_fix.command().arg("--scope=crate").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let failure = status(&bad_out);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure
                .to_string()
                .contains("body mixes reference and raw-pointer locals"),
            "{name}: expected mixed-locals refusal, got {failure}"
        );
        bad_fix.assert_no_capture_artifacts();
    }

    // Safe `&mut [u8]` indexing (`buf[0] = v`, issue #4426) synthesizes a
    // `FakeForPtrMetadata` temporary for its bounds check. It must not fail
    // with the misleading mixed-locals error, and now that Profile v2
    // supports `Index` projections, it captures and typechecks.
    let idx_fix = Capture::new(
        b"#![no_std]\n#![forbid(unsafe_code)]\npub fn set_first(buf: &mut [u8], v: u8) {\n    buf[0] = v;\n}\n",
    );
    let idx_out = idx_fix.command().arg("--scope=crate").output().unwrap();
    assert!(
        idx_out.status.success(),
        "set_first: expected capture to succeed:\n{}\n{}",
        stdout(&idx_out),
        stderr(&idx_out)
    );
    let idx_manifest = idx_fix.manifest();
    assert_eq!(idx_manifest["program"]["mir_profile_version"], 2);
    let idx_manifest_str = idx_manifest.to_string();
    assert!(
        idx_manifest_str.contains("\"fake_address_of\"")
            && idx_manifest_str.contains("\"kind\":\"index\""),
        "set_first: expected FakeAddressOf and Index in capture.json, got {idx_manifest_str}"
    );
    compile_captured_lean_if_trusted_sources_present(&idx_fix.output.join("Captured.lean"));
}

#[test]
fn rejects_non_zst_integer_pointer_constant_in_profile_v2() {
    let src = b"\
        const BAD_PTR: *const u64 = 2 as *const u64;\n\
        pub fn read_bad_const_ptr() -> *const u64 {\n\
            BAD_PTR\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        !out.status.success(),
        "expected non-ZST integer pointer constant to fail closed:\nstdout={}\nstderr={}",
        stdout(&out),
        stderr(&out)
    );
}

/// A match guard binds by reference, so a binding of a field reached through
/// `&self` is a two-level `&&T` local, as in Starnix eBPF's
/// `Type::written_scalar` (`&&ScalarValueData`) and `Type::constraint`
/// (`&&Box<Type>`). Such a local is admitted when the outer reference is
/// shared and the inner one is an admitted local, shared or mutable: a guard
/// on a `&mut self` match sees its bindings as `& &mut T`. A `&mut &T` and a
/// `&&T` or `& &mut T` signature stay refused, and so does any use of a
/// `&mut T` copied out of a `& &mut T` other than a shared reborrow or a read
/// of a field or of a primitive.
#[test]
fn profile_v2_admits_shared_two_level_reference_locals() {
    let src = br#"
        pub struct S { pub x: u64 }

        pub enum T { A(S), B(Box<u8>), C }

        impl T {
            pub fn a_x(&self) -> u64 {
                match self {
                    T::A(s) if s.x > 3 => s.x,
                    _ => 0,
                }
            }

            pub fn b_big(&self) -> bool {
                match self {
                    T::B(b) if **b > 3 => true,
                    _ => false,
                }
            }
        }

        pub struct P { pub x: S, pub y: u64 }

        impl P {
            pub fn reset_x(&mut self, n: u64) -> u64 {
                match self {
                    P { x, .. } if x.x > n => {
                        x.x = 0;
                        1
                    }
                    _ => 0,
                }
            }

            pub fn y_big(&mut self, n: u64) -> bool {
                match self {
                    P { y, .. } if *y > n => true,
                    _ => false,
                }
            }
        }

        impl T {
            pub fn reset_a(&mut self) -> u64 {
                match self {
                    T::A(s) if s.x > 3 => {
                        s.x = 0;
                        1
                    }
                    _ => 0,
                }
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for (name, inner_mut, inner) in [
        ("a_x", "shared", "struct"),
        ("b_big", "shared", "box"),
        ("reset_x", "mut", "struct"),
        ("y_big", "mut", "int"),
        ("reset_a", "mut", "struct"),
    ] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        let tys = body["local_tys"].as_array().unwrap();
        assert!(
            tys.iter().any(|t| t["kind"] == "ref"
                && t["mutability"] == "shared"
                && t["pointee"]["kind"] == "ref"
                && t["pointee"]["mutability"] == inner_mut
                && t["pointee"]["pointee"]["kind"] == inner),
            "{name}: {tys:?}"
        );
    }

    for (name, source, needle) in [
        (
            "mut-outer",
            &b"pub fn f(a: &u8) -> u8 { let mut r: &u8 = a; let m: &mut &u8 = &mut r; **m }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "signature",
            &b"pub struct S { pub x: u64 }\n\
               pub fn f(a: &&S) -> u64 { a.x }\n"[..],
            "nested `&&T` reference",
        ),
        (
            "mut-inner-signature",
            &b"pub struct S { pub x: u64 }\n\
               pub fn f(a: &&mut S) -> u64 { a.x }\n"[..],
            "nested `&&T` reference",
        ),
        (
            "copied-mut-ref-place-mention",
            &b"pub fn f(m: &mut u8) -> u8 { let x = &m; let _ = **x; 0 }\n"[..],
            "copied out of a `& &mut T` may only be reborrowed",
        ),
        (
            "copied-mut-ref-whole-struct-read",
            &b"#[derive(Clone, Copy)]\n\
               pub struct S { pub a: u64, pub b: u64 }\n\
               pub fn f(m: &mut S) -> u64 { let x = &m; let v: S = **x; v.a }\n"[..],
            "copied out of a `& &mut T` may only be reborrowed",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

#[test]
fn profile_v2_captures_raw_ptr_and_slice_ptr_core_calls() {
    let raw_ptr_src = br#"#![no_std]
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub tag: u8,
    pub val: u32,
}

pub unsafe fn ptr_guards_and_unaligned(
    p: *const Pair,
    out: *mut Pair,
    raw_u8: *const u8,
    dst_u8: *mut u8,
    count: usize,
) -> bool {
    if p.is_null() || out.is_null() || !p.is_aligned() {
        return false;
    }
    let loaded = unsafe { core::ptr::read_unaligned(p) };
    unsafe { core::ptr::write_unaligned(out, loaded) };
    unsafe { core::ptr::copy_nonoverlapping(raw_u8, dst_u8, count) };
    true
}

pub unsafe fn copy_to_from_variants(src: *mut u32, dst: *mut u32, ro: *const u32, n: usize) {
    unsafe { src.copy_to_nonoverlapping(dst, n) };
    unsafe { dst.copy_from_nonoverlapping(ro, n) };
}
"#;
    let fixture = Capture::new(raw_ptr_src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let json = fixture.manifest();
    let body_ops: Vec<String> = json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|b| b["blocks"].as_array().unwrap().iter())
        .filter_map(|bb| bb["terminator"]["op"]["kind"].as_str().map(str::to_owned))
        .collect();
    for expected in [
        "ptr_is_null",
        "ptr_is_aligned",
        "ptr_read_unaligned",
        "ptr_write_unaligned",
        "ptr_copy_nonoverlapping",
        "ptr_copy_from_nonoverlapping",
    ] {
        assert!(body_ops.iter().any(|k| k == expected), "missing {expected} in {body_ops:?}");
    }

    // Check Lean emission for the pure raw-pointer core calls (combining ref
    // and raw-pointer locals in one body remains refused in Profile v2; Profile
    // v3 `--experimental-tree-borrows` slice raw-parts capture is tested in
    // `slices_and_arrays`).
    let lean_src = fixture.lean_source();
    for needle in [
        "CoreCallOp.ptrIsNull",
        "CoreCallOp.ptrIsAligned",
        "CoreCallOp.ptrReadUnaligned",
        "CoreCallOp.ptrWriteUnaligned",
        "CoreCallOp.ptrCopyNonoverlapping",
        "CoreCallOp.ptrCopyFromNonoverlapping",
    ] {
        assert!(lean_src.contains(needle), "missing {needle} in Captured.lean");
    }

    // Under default Profile v2 (`NoAliasingV2`), `<[T]>::{as_ptr, as_mut_ptr}`
    // and `core::slice::{from_raw_parts, from_raw_parts_mut}` remain refused
    // fail-closed whenever the body mixes reference and raw-pointer locals
    // (including `S.as_ptr()`, which materializes a `&[u8]` receiver local).
    for (name, src, scope_arg, expected_needles) in [
        (
            "slice-as-ptr",
            &b"#![no_std]\npub fn f(s: &[u8]) -> *const u8 { s.as_ptr() }\n"[..],
            "--scope=crate",
            &["body mixes reference and raw-pointer locals"][..],
        ),
        (
            "slice-as-mut-ptr",
            &b"#![no_std]\npub fn f(s: &mut [u8]) -> *mut u8 { s.as_mut_ptr() }\n"[..],
            "--scope=crate",
            &["body mixes reference and raw-pointer locals"][..],
        ),
        (
            "slice-from-raw-parts",
            &b"#![no_std]\npub unsafe fn f<'a>(p: *const u8, n: usize) -> &'a [u8] { unsafe { core::slice::from_raw_parts(p, n) } }\n"[..],
            "--scope=crate",
            &["body mixes reference and raw-pointer locals"][..],
        ),
        (
            "slice-from-raw-parts-mut",
            &b"#![no_std]\npub unsafe fn f<'a>(p: *mut u8, n: usize) -> &'a mut [u8] { unsafe { core::slice::from_raw_parts_mut(p, n) } }\n"[..],
            "--scope=crate",
            &["body mixes reference and raw-pointer locals"][..],
        ),
        (
            "const-slice-as-ptr",
            &b"#![no_std]\nconst S: &[u8] = &[1, 2];\npub fn f() -> *const u8 { S.as_ptr() }\n"[..],
            "--select=f",
            &["body mixes reference and raw-pointer locals"][..],
        ),
    ] {
        let bad = Capture::new(src);
        let out = bad.command().arg(scope_arg).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        let reason = fail["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            expected_needles.iter().any(|needle| reason.contains(needle)),
            "{name}: expected refusal reason containing one of {expected_needles:?}, got {fail}"
        );
    }

    // Passing a constant `*const u8` operand to `core::slice::from_raw_parts`
    // avoids introducing any raw-pointer local, so Profile v2 captures it
    // cleanly as `CoreCallOp.sliceFromRawParts`.
    let const_ptr_from_raw_parts = Capture::new(
        b"#![no_std]\nconst P: *const u8 = &1u8 as *const u8;\npub unsafe fn f<'a>() -> &'a [u8] { unsafe { core::slice::from_raw_parts(P, 1) } }\n",
    );
    let out = const_ptr_from_raw_parts.command().arg("--select=f").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "const-ptr-from-raw-parts: {out:?}");
    let const_json = const_ptr_from_raw_parts.manifest();
    assert_eq!(const_json["program"]["mir_profile_version"], 2, "{const_json}");
    assert!(
        const_ptr_from_raw_parts.lean_source().contains("CoreCallOp.sliceFromRawParts"),
        "missing CoreCallOp.sliceFromRawParts in Captured.lean"
    );
}

#[test]
fn profile_v2_admits_non_recursive_freeze_structs_with_ref_and_raw_ptr_fields() {
    let ok_src = br#"#![no_std]
#[repr(C)]
pub struct FieldWrapper<'a> {
    pub slice: &'a [i64],
    pub label: &'a str,
    pub flags: u32,
}

pub struct OuterWrapper<'a> {
    pub inner: FieldWrapper<'a>,
    pub tag: &'a u8,
}

pub fn sum_wrapper<'a>(w: FieldWrapper<'a>) -> i64 {
    if w.slice.is_empty() { w.flags as i64 } else { w.slice[0] }
}

pub fn pack_two<'a>(a: FieldWrapper<'a>, b: FieldWrapper<'a>) -> [FieldWrapper<'a>; 2] {
    [a, b]
}

pub fn pair_wrapper<'a>(w: FieldWrapper<'a>, tag: u8) -> (FieldWrapper<'a>, u8) {
    (w, tag)
}

pub fn read_outer<'a>(o: OuterWrapper<'a>) -> u8 {
    *o.tag
}

pub struct MutWrapper<'a> {
    pub val: &'a mut u8,
    pub slice: &'a mut [u16],
}

pub fn write_mut_wrapper<'a>(w: MutWrapper<'a>, x: u8) -> u8 {
    *w.val = x;
    if !w.slice.is_empty() {
        w.slice[0] = x as u16;
    }
    *w.val
}

pub struct RawPtrView {
    pub ro: *const u8,
    pub rw: *mut u16,
    pub raw_str: *const str,
    pub raw_mut_str: *mut str,
    pub len: usize,
}

pub fn raw_view_non_null(v: RawPtrView) -> bool {
    let thin: *const u8 = v.raw_str as *const u8;
    let _ = v.raw_mut_str as *mut u8;
    !v.ro.is_null() && v.rw.is_aligned() && !thin.is_null()
}
"#;
    let fixture = Capture::new(ok_src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let json = fixture.manifest();
    let bodies = json["program"]["bodies"].as_array().unwrap();
    assert!(bodies.iter().any(|b| b["identity"].as_str().unwrap().contains("sum_wrapper")));
    assert!(bodies.iter().any(|b| b["identity"].as_str().unwrap().contains("write_mut_wrapper")));
    assert!(bodies.iter().any(|b| b["identity"].as_str().unwrap().contains("raw_view_non_null")));

    // Negative cases that MUST remain refused fail-closed with specific
    // refusal diagnostics pinning the intended predicate:
    for (name, src, expected_reason) in [
        (
            "ref-to-ref-struct",
            &b"#![no_std]\npub struct W<'a>(pub &'a u8);\npub fn f<'a>(r: &'a W<'a>) -> u8 { *r.0 }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "ref-field-mixed-with-vec",
            &b"extern crate alloc;\nuse alloc::vec::Vec;\npub struct Bad<'a> { pub r: &'a u8, pub v: Vec<u8> }\npub fn f<'a>(b: Bad<'a>) -> u8 { *b.r }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "slice-of-ref-struct",
            &b"#![no_std]\npub struct W<'a>(pub &'a u8);\npub fn f<'a>(s: &'a [W<'a>]) -> usize { s.len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "mixed-ref-and-raw-ptr-struct",
            &b"#![no_std]\npub struct Mixed<'a> { pub r: &'a u8, pub p: *const u8 }\npub fn f<'a>(m: Mixed<'a>) -> bool { m.p.is_null() }\n"[..],
            "body mixes reference and raw-pointer locals",
        ),
        (
            "nested-raw-ptr-struct",
            &b"#![no_std]\npub struct P(pub *const *const u8);\npub fn f(p: P) -> bool { p.0.is_null() }\n"[..],
            "struct field 0",
        ),
        (
            "ref-struct-and-raw-ptr-struct-mixed-body",
            &b"#![no_std]\npub struct R<'a>(pub &'a u8);\npub struct P(pub *const u8);\npub fn f<'a>(r: R<'a>, p: P) -> bool { *r.0 == 0 && p.0.is_null() }\n"[..],
            "body mixes reference and raw-pointer locals",
        ),
        (
            "recursive-raw-ptr-struct",
            &b"extern crate alloc;\nuse alloc::boxed::Box;\npub struct RecPtr { pub p: *const u8, pub next: Option<Box<RecPtr>> }\npub fn f(n: RecPtr) -> bool { n.p.is_null() }\n"[..],
            "recursive struct types cannot carry borrowed references or raw pointers",
        ),
        (
            "address-of-ptr-struct-field-read-unaligned-leak",
            &b"#![no_std]\n#[repr(C)]\npub struct View { pub head: usize, pub p: *const u8 }\npub fn leak_ptr_as_zero() -> usize {\n    let target: u8 = 42;\n    let v = View { head: 7, p: &raw const target };\n    let head_ptr: *const usize = &raw const v.head;\n    unsafe { core::ptr::read_unaligned(head_ptr.add(1)) }\n}\n"[..],
            "Rvalue::AddressOf on a local containing pointers, references, or heap handles is unsupported",
        ),
        (
            "address-of-ptr-struct-field-deref-leak",
            &b"#![no_std]\n#[repr(C)]\npub struct View { pub head: usize, pub p: *const u8 }\npub fn leak_ptr_via_deref() -> usize {\n    let target: u8 = 42;\n    let v = View { head: 7, p: &raw const target };\n    let head_ptr: *const usize = &raw const v.head;\n    unsafe { *head_ptr.add(1) }\n}\n"[..],
            "Rvalue::AddressOf on a local containing pointers, references, or heap handles is unsupported",
        ),
        (
            "address-of-ptr-struct-field-byte-by-byte-leak",
            &b"#![no_std]\n#[repr(C)]\npub struct View { pub head: usize, pub p: *const u8 }\npub fn leak_ptr_byte_by_byte() -> u8 {\n    let target: u8 = 42;\n    let v = View { head: 7, p: &raw const target };\n    let byte_ptr: *const u8 = (&raw const v.head) as *const u8;\n    unsafe { *byte_ptr.add(8) }\n}\n"[..],
            "Rvalue::AddressOf on a local containing pointers, references, or heap handles is unsupported",
        ),
    ] {
        let bad = Capture::new(src);
        let out = bad.command().arg("--scope=crate").arg("--panic=abort").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        let reason = fail["unsupported"]
            .as_array()
            .and_then(|arr| arr.first())
            .and_then(|entry| entry["reason"].as_str())
            .unwrap_or("");
        assert!(
            reason.contains(expected_reason),
            "{name}: expected unsupported[0].reason containing {expected_reason:?}, got {fail}"
        );
    }
}

/// Intra-body two-level shared references to slice/`str` references (`&&[T]`,
/// `&&str`, `& &mut [T]`) and owned-data primitive tuples lowered to
/// layout-verified synthetic structs capture cleanly and fail closed on
/// disallowed shapes.
#[test]
fn profile_v2_admits_nested_wide_refs_and_owned_primitive_tuples_and_fails_closed() {
    let ok_src = br#"
        extern crate alloc;
        use alloc::boxed::Box;
        use alloc::vec::Vec;
        use core::mem;

        #[derive(Clone, Copy)]
        pub enum MetaErr { Size, Align }

        pub struct PairWrap {
            pub coords: (u32, u8),
            pub opt_pair: Option<(usize, usize)>,
        }

        pub fn nested_slice_local(s: &[u8]) -> usize {
            let r: &&[u8] = &s;
            let copied: &[u8] = *r;
            if copied.is_empty() { 0 } else { copied[0] as usize + copied.len() }
        }

        pub fn nested_str_local(s: &str) -> usize {
            let r: &&str = &s;
            let copied: &str = *r;
            copied.as_bytes().len()
        }

        pub fn nested_mut_slice_match_guard(s: &mut [u8]) -> u8 {
            match s {
                b if !b.is_empty() && b[0] > 10 => {
                    b[0] = b[0] - 1;
                    b[0]
                }
                _ => 0,
            }
        }

        pub fn prim_tuple_ref_and_mut(p: &mut (usize, usize), other: &(u32, u8)) -> usize {
            p.0 = p.1 + other.0 as usize + other.1 as usize;
            p.0
        }

        pub fn prim_tuple_result(a: usize, b: usize, ok: bool) -> Result<(usize, usize), MetaErr> {
            if ok { Ok((a, b)) } else { Err(MetaErr::Size) }
        }

        pub fn prim_tuple_array_slice_heap(
            a: [(u8, u16); 2],
            s: &[(u32, u8)],
            w: &PairWrap,
        ) -> usize {
            let v: Vec<(usize, usize)> = Vec::new();
            let b: Box<(u32, u8)> = Box::new(w.coords);
            let boxed_pair = *b;
            let sz = mem::size_of::<(u32, u8)>();
            let z: (u16, u8) = unsafe { mem::zeroed() };
            let mut cur = (a[0].0 as usize, a[1].1 as usize);
            let prev = mem::replace(&mut cur, (1, 2));
            let opt_sum = match w.opt_pair {
                Some((x, y)) => x + y,
                None => 0,
            };
            prev.0 + prev.1 + s.len() + v.len() + boxed_pair.0 as usize + sz + z.0 as usize + opt_sum
        }

        pub fn prim_tuple_raw_ptr(p: *const (u32, u8)) -> u32 {
            unsafe { (*p).0 }
        }
    "#;
    let ok_cap = Capture::new(ok_src);
    let ok_out = ok_cap.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        ok_out.status.success(),
        "expected capture success:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let manifest = ok_cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = ok_cap.lean_source();
    assert!(lean.contains("MirTy.struct_"), "{lean}");

    // Fail-closed negative cases:
    for (name, bad_src, needle) in [
        (
            "sig-nested-slice-param",
            &b"pub fn selected<'a>(s: &'a &'a [u8]) -> usize { s.len() }\n"[..],
            "contains a nested `&&T` reference",
        ),
        (
            "sig-nested-str-param",
            &b"pub fn selected<'a>(s: &'a &'a str) -> usize { (*s).as_bytes().len() }\n"[..],
            "contains a nested `&&T` reference",
        ),
        (
            "ret-nested-slice",
            &b"pub fn selected<'a>(s: &'a [u8]) -> &'a &'a [u8] { let _ = s; loop {} }\n"[..],
            "contains a nested `&&T` reference",
        ),
        (
            "local-mut-outer-nested-slice",
            &b"pub fn selected(mut s: &[u8]) -> usize { let r: &mut &[u8] = &mut s; (*r).len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "local-mut-outer-nested-str",
            &b"pub fn selected(mut s: &str) -> usize { let r: &mut &str = &mut s; (*r).as_bytes().len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "local-mut-outer-nested-mut-str",
            &b"pub fn selected(mut s: &mut str) -> usize { let r: &mut &mut str = &mut s; let _ = r; 0 }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "local-nested-slice-of-refs",
            &b"pub fn selected<'a>(s: &[&'a u8]) -> usize { let r = &s; (*r).len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "local-triple-nested-slice",
            &b"pub fn selected(s: &[u8]) -> usize { let r1 = &s; let r2 = &r1; (**r2).len() }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "uninhabited-prim-tuple",
            &b"pub enum Empty {}\npub fn selected(x: (u8, Empty)) -> u8 { x.0 }\n"[..],
            "uninhabited tuples are unsupported",
        ),
        (
            "overflow-pair-behind-ref",
            &b"pub fn selected(p: &(u32, bool)) -> u32 { p.0 }\n"[..],
            "outside the Profile v2 type fragment",
        ),
        (
            "ref-tuple-behind-ref",
            &b"pub fn selected<'a>(p: &(&'a u8, u8)) -> u8 { *p.0 }\n"[..],
            "outside the Profile v2 type fragment",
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

/// Profile v2 captures `core::ptr::NonNull<T>` as the first-class
/// `MirTy.nonNull` type, with `NonNull::cast` and `NonNull::as_ptr` lowered to
/// `CoreCallOp.ptrCast .mut`, `NonNull::add` to `CoreCallOp.ptrAdd .mut`, and
/// `NonNull::new_unchecked` to `CoreCallOp.nonNullNewUnchecked`. The trait
/// method mirrors zerocopy's `KnownLayout::raw_from_ptr_len` for sized types.
#[test]
fn profile_v2_captures_non_null_cast_as_ptr_and_new_unchecked() {
    let src = br#"
use core::ptr::NonNull;

pub trait Known {
    fn raw_from_ptr_len(bytes: NonNull<u8>, meta: ()) -> NonNull<Self>;
}

impl Known for u32 {
    fn raw_from_ptr_len(bytes: NonNull<u8>, _meta: ()) -> NonNull<Self> {
        bytes.cast::<Self>()
    }
}

pub fn cast_known(bytes: NonNull<u8>) -> NonNull<u32> {
    <u32 as Known>::raw_from_ptr_len(bytes, ())
}

pub fn as_ptr_of(p: NonNull<[u16; 2]>) -> *mut [u16; 2] {
    p.as_ptr()
}

pub fn as_ptr_slice(p: NonNull<[u8]>) -> *mut [u8] {
    p.as_ptr()
}

pub fn as_ptr_str(p: NonNull<str>) -> *mut str {
    p.as_ptr()
}

pub unsafe fn from_raw(p: *mut u64) -> NonNull<u64> {
    unsafe { NonNull::new_unchecked(p) }
}

pub unsafe fn from_raw_slice(p: *mut [u8]) -> NonNull<[u8]> {
    unsafe { NonNull::new_unchecked(p) }
}

pub unsafe fn from_raw_str(p: *mut str) -> NonNull<str> {
    unsafe { NonNull::new_unchecked(p) }
}

pub fn slice_from_raw_parts_nn(p: NonNull<u8>, len: usize) -> NonNull<[u8]> {
    NonNull::slice_from_raw_parts(p, len)
}

pub unsafe fn add_nn(p: NonNull<u32>, count: usize) -> NonNull<u32> {
    unsafe { p.add(count) }
}

pub fn size_of_non_null() -> usize {
    core::mem::size_of::<NonNull<u8>>()
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--panic=abort",
            "--select=cast_known",
            "--select=as_ptr_of",
            "--select=as_ptr_slice",
            "--select=as_ptr_str",
            "--select=from_raw",
            "--select=from_raw_slice",
            "--select=from_raw_str",
            "--select=slice_from_raw_parts_nn",
            "--select=add_nn",
            "--select=size_of_non_null",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "(Trusted.MirAst.CoreCallOp.ptrCast Trusted.MirAst.Mutability.mut)",
        "(Trusted.MirAst.CoreCallOp.ptrAdd Trusted.MirAst.Mutability.mut ",
        "(Trusted.MirAst.CoreCallOp.ptrSliceFromRawParts Trusted.MirAst.Mutability.mut ",
        "Trusted.MirAst.CoreCallOp.nonNullNewUnchecked ",
        "Trusted.MirAst.CoreCallOp.memSizeOf ",
        "(Trusted.MirAst.MirTy.nonNull (Trusted.MirAst.MirTy.slice ",
        "(Trusted.MirAst.MirTy.nonNull Trusted.MirAst.MirTy.str)",
        "Trusted.MirAst.MirTy.rawPtr Trusted.MirAst.Mutability.mut",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

/// Profile v2 captures `NonNull<T>` as a struct field and as the payload of
/// `Option<NonNull<T>>`, whose null-pointer niche `rustc`'s layout must match
/// (`extract::types::verify_addressable_option_layout`). `NonNull::new`
/// lowers to `CoreCallOp.nonNullNew`. `zc_new_box_ptr` is the `NonNull::new`
/// match of zerocopy's `util::new_box` (`zerocopy/src/util/mod.rs`), with its
/// `return Err(AllocError)` arm replaced by `None`.
#[test]
fn profile_v2_captures_non_null_field_option_niche_and_new() {
    let src = br#"
use core::ptr::NonNull;

pub struct Holder {
    pub p: NonNull<u32>,
    pub n: usize,
}

pub fn holder_field(h: Holder) -> NonNull<u32> {
    h.p
}

pub fn make_holder(p: NonNull<u32>, n: usize) -> Holder {
    Holder { p, n }
}

pub fn new_opt(p: *mut u8) -> Option<NonNull<u8>> {
    NonNull::new(p)
}

pub fn new_opt_slice(p: *mut [u16]) -> Option<NonNull<[u16]>> {
    NonNull::new(p)
}

pub fn zc_new_box_ptr(ptr: *mut u8) -> Option<NonNull<u8>> {
    let ptr = match NonNull::new(ptr) {
        Some(ptr) => ptr,
        None => return None,
    };
    Some(ptr)
}

pub fn size_of_opt_non_null() -> usize {
    core::mem::size_of::<Option<NonNull<u8>>>()
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--panic=abort",
            "--select=holder_field",
            "--select=make_holder",
            "--select=new_opt",
            "--select=new_opt_slice",
            "--select=zc_new_box_ptr",
            "--select=size_of_opt_non_null",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.nonNullNew ",
        "(Trusted.MirAst.MirTy.option (Trusted.MirAst.MirTy.nonNull ",
        "(Trusted.MirAst.MirTy.nonNull (Trusted.MirAst.MirTy.int ",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);
    assert!(
        structs.iter().any(|s| s["fields"]
            .as_array()
            .is_some_and(|fs| fs.iter().any(|f| f["kind"] == "non_null"))),
        "missing a struct with a non_null field in {manifest}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

/// Profile v3 Tree Borrows (`--experimental-tree-borrows`) captures
/// `NonNull::{as_ref, as_mut}` as `CoreCallOp.nonNullAsRef`,
/// `<NonNull<T> as PartialEq>::eq` as `CoreCallOp.nonNullEq`, and
/// `<*const T>::as_ref` / `<*mut T>::{as_ref, as_mut}` as
/// `CoreCallOp.ptrAsRef`. Each body holds both a reference and a raw pointer
/// or `NonNull`, so default Profile v2 refuses them.
#[test]
fn tree_borrows_captures_non_null_as_ref_eq_and_ptr_as_ref() {
    let src = br#"
use core::ptr::NonNull;

pub unsafe fn nn_as_ref<'a>(p: NonNull<u32>) -> &'a u32 {
    unsafe { p.as_ref() }
}

pub unsafe fn nn_as_mut<'a>(mut p: NonNull<u32>) -> &'a mut u32 {
    unsafe { p.as_mut() }
}

pub fn nn_eq(a: NonNull<u8>, b: NonNull<u8>) -> bool {
    a == b
}

pub unsafe fn const_ptr_as_ref<'a>(p: *const u32) -> Option<&'a u32> {
    unsafe { p.as_ref() }
}

pub unsafe fn mut_ptr_as_ref<'a>(p: *mut u32) -> Option<&'a u32> {
    unsafe { p.as_ref() }
}

pub unsafe fn mut_ptr_as_mut<'a>(p: *mut u32) -> Option<&'a mut u32> {
    unsafe { p.as_mut() }
}
"#;
    let selects = [
        "--select=nn_as_ref",
        "--select=nn_as_mut",
        "--select=nn_eq",
        "--select=const_ptr_as_ref",
        "--select=mut_ptr_as_ref",
        "--select=mut_ptr_as_mut",
    ];
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args(["--panic=abort", "--experimental-tree-borrows"])
        .args(selects)
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 3, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "(Trusted.MirAst.CoreCallOp.nonNullAsRef Trusted.MirAst.Mutability.shared ",
        "(Trusted.MirAst.CoreCallOp.nonNullAsRef Trusted.MirAst.Mutability.mut ",
        "Trusted.MirAst.CoreCallOp.nonNullEq ",
        "(Trusted.MirAst.CoreCallOp.ptrAsRef Trusted.MirAst.Mutability.shared \
         Trusted.MirAst.Mutability.shared ",
        "(Trusted.MirAst.CoreCallOp.ptrAsRef Trusted.MirAst.Mutability.mut \
         Trusted.MirAst.Mutability.shared ",
        "(Trusted.MirAst.CoreCallOp.ptrAsRef Trusted.MirAst.Mutability.mut \
         Trusted.MirAst.Mutability.mut ",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    for select in selects {
        let v2 = Capture::new(src);
        let v2_out = v2.command().args(["--panic=abort", select]).output().unwrap();
        assert_eq!(v2_out.status.code(), Some(1), "{select}: {v2_out:?}");
        let failure = status(&v2_out);
        assert_eq!(failure["status"], "unsupported", "{select}: {failure}");
        // A by-value `NonNull`/raw pointer next to a reference is refused as
        // a mixed body; a `&NonNull<T>` receiver is not a Profile v2 local.
        let reason = failure.to_string();
        assert!(
            reason.contains("mixes reference and raw-pointer locals")
                || reason.contains("outside the Profile v2 type fragment"),
            "{select}: {failure}"
        );
        v2.assert_no_capture_artifacts();
    }
}

/// `NonNull` stays refused as the pointee of a reference or raw pointer, as
/// an array element, and as its own pointee, and every producer other than
/// the classified `NonNull` calls is refused, so no null `NonNull` can reach
/// a captured body.
#[test]
fn refuses_nested_and_unmodeled_non_null() {
    for (name, src, needle) in [
        (
            "raw-pointer-pointee",
            "pub unsafe fn selected(p: *const core::ptr::NonNull<u8>) -> *mut u8 {\n\
                 unsafe { (*p).as_ptr() }\n\
             }\n",
            "NonNull",
        ),
        (
            "array-element",
            "pub fn selected(p: [core::ptr::NonNull<u8>; 1]) -> *mut u8 { p[0].as_ptr() }\n",
            "NonNull",
        ),
        (
            "non-null-pointee",
            "pub fn selected(\n\
                 p: core::ptr::NonNull<core::ptr::NonNull<u8>>,\n\
             ) -> *mut core::ptr::NonNull<u8> {\n\
                 p.as_ptr()\n\
             }\n",
            "NonNull",
        ),
        (
            "mem-zeroed",
            "pub unsafe fn selected() -> core::ptr::NonNull<u8> {\n\
                 unsafe { core::mem::zeroed::<core::ptr::NonNull<u8>>() }\n\
             }\n",
            "null NonNull",
        ),
        (
            "unsize-coercion",
            "pub fn selected(p: core::ptr::NonNull<[u8; 2]>) -> core::ptr::NonNull<[u8]> { p }\n",
            "NonNull",
        ),
        // A `*mut u8` to `NonNull<u8>` transmute is admitted (the result is
        // decoded at `MirTy.nonNull`, which faults on null), but Profile v2
        // refuses one from `*const u8`, which could write to an immutable
        // binding.
        (
            "transmute-from-const",
            "pub unsafe fn selected(p: *const u8) -> core::ptr::NonNull<u8> {\n\
                 unsafe { core::mem::transmute::<*const u8, core::ptr::NonNull<u8>>(p) }\n\
             }\n",
            "`NonNull<T>` transmutes",
        ),
        (
            "dangling",
            "pub fn selected() -> core::ptr::NonNull<u8> { core::ptr::NonNull::dangling() }\n",
            "dangling",
        ),
        (
            "dst-as-ptr",
            "pub struct Dst { pub head: u8, pub tail: [u8] }\n\
             pub fn selected(p: core::ptr::NonNull<Dst>) -> *mut Dst { p.as_ptr() }\n",
            "unsupported",
        ),
        (
            "from-ref",
            "pub fn selected(r: &u8) -> core::ptr::NonNull<u8> { core::ptr::NonNull::from(r) }\n",
            "unsupported",
        ),
        (
            "ref-and-non-null-outside-tree-borrows",
            "pub fn selected(p: core::ptr::NonNull<u8>, r: &u8) -> u8 {\n\
                 let _ = p;\n\
                 *r\n\
             }\n",
            "mixes reference and raw-pointer locals",
        ),
    ] {
        let bad = Capture::new(src.as_bytes());
        let bad_out = bad.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }
}

/// Profile v2 captures `core::ptr::{null, null_mut}` as `CoreCallOp.ptrNull`
/// and `core::ptr::{slice_from_raw_parts, slice_from_raw_parts_mut}` as
/// `CoreCallOp.ptrSliceFromRawParts`.
#[test]
fn profile_v2_captures_ptr_null_and_slice_from_raw_parts() {
    let src = br#"
#[repr(C)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub fn make_null_const() -> *const u32 {
    core::ptr::null()
}

pub fn make_null_mut() -> *mut u8 {
    core::ptr::null_mut()
}

pub fn make_null_zst() -> *const () {
    core::ptr::null()
}

pub fn make_null_struct() -> *mut Pair {
    core::ptr::null_mut()
}

pub fn make_slice_const(data: *const u32, len: usize) -> *const [u32] {
    core::ptr::slice_from_raw_parts(data, len)
}

pub fn make_slice_mut(data: *mut u8, len: usize) -> *mut [u8] {
    core::ptr::slice_from_raw_parts_mut(data, len)
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--panic=abort",
            "--select=make_null_const",
            "--select=make_null_mut",
            "--select=make_null_zst",
            "--select=make_null_struct",
            "--select=make_slice_const",
            "--select=make_slice_mut",
        ])
        .output()
        .unwrap();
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
    for expected in ["ptr_null", "ptr_slice_from_raw_parts"] {
        assert!(body_ops.iter().any(|k| k == expected), "missing {expected} in {body_ops:?}");
    }
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "(Trusted.MirAst.CoreCallOp.ptrNull Trusted.MirAst.Mutability.shared ",
        "(Trusted.MirAst.CoreCallOp.ptrNull Trusted.MirAst.Mutability.mut ",
        "(Trusted.MirAst.CoreCallOp.ptrSliceFromRawParts Trusted.MirAst.Mutability.shared ",
        "(Trusted.MirAst.CoreCallOp.ptrSliceFromRawParts Trusted.MirAst.Mutability.mut ",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

/// `core::ptr::{null, null_mut, slice_from_raw_parts, slice_from_raw_parts_mut}`
/// fail closed on unsupported pointee/element types (nested `NonNull`,
/// references, atomics, and non-`is_sized_no_ref` slice elements).
#[test]
fn refuses_unsupported_ptr_null_and_slice_from_raw_parts() {
    for (name, src, needle) in [
        (
            "null-non-null",
            "pub fn selected() -> *const core::ptr::NonNull<u8> { core::ptr::null() }\n",
            "NonNull",
        ),
        (
            "null-ref-pointee",
            "pub fn selected() -> *const &'static u8 { core::ptr::null() }\n",
            "unsupported",
        ),
        (
            "null-atomic-pointee",
            "pub fn selected() -> *mut core::sync::atomic::AtomicUsize { core::ptr::null_mut() }\n",
            "atomic",
        ),
        (
            "slice-from-raw-parts-struct-elem",
            "#[repr(C)] pub struct Pair { pub a: u8, pub b: u8 }\n\
             pub fn selected(p: *const Pair, n: usize) -> *const [Pair] {\n\
                 core::ptr::slice_from_raw_parts(p, n)\n\
             }\n",
            "unsupported",
        ),
        (
            "slice-from-raw-parts-array-elem",
            "pub fn selected(p: *mut [u8; 2], n: usize) -> *mut [[u8; 2]] {\n\
                 core::ptr::slice_from_raw_parts_mut(p, n)\n\
             }\n",
            "unsupported",
        ),
    ] {
        let bad = Capture::new(src.as_bytes());
        let bad_out = bad.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn profile_v2_captures_ptr_read_write_copy_swap_and_refuses_unsupported_pointees() {
    let ok_src = br#"#![no_std]
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub unsafe fn ptr_read_write_free(src: *const Pair, dst: *mut Pair) -> Pair {
    let v = unsafe { core::ptr::read(src) };
    unsafe { core::ptr::write(dst, v) };
    v
}

pub unsafe fn ptr_read_write_methods(src: *const u32, msrc: *mut u32, dst: *mut u32) -> u32 {
    let a = unsafe { src.read() };
    let b = unsafe { msrc.read() };
    unsafe { dst.write(a.wrapping_add(b)) };
    a
}

pub unsafe fn ptr_copy_and_swap_all(
    src_ro: *const u32,
    src_rw: *mut u32,
    dst: *mut u32,
    count: usize,
) {
    unsafe { core::ptr::copy(src_ro, dst, count) };
    unsafe { src_ro.copy_to(dst, count) };
    unsafe { src_rw.copy_to(dst, count) };
    unsafe { dst.copy_from(src_ro, count) };
    unsafe { core::ptr::swap(src_rw, dst) };
    unsafe { src_rw.swap(dst) };
}
"#;
    let fixture = Capture::new(ok_src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let json = fixture.manifest();
    assert_eq!(json["program"]["mir_profile_version"], 2);
    let body_ops: Vec<String> = json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .flat_map(|b| b["blocks"].as_array().unwrap().iter())
        .filter_map(|bb| bb["terminator"]["op"]["kind"].as_str().map(str::to_owned))
        .collect();
    for expected in ["ptr_read", "ptr_write", "ptr_copy", "ptr_copy_from", "ptr_swap"] {
        assert!(body_ops.iter().any(|k| k == expected), "missing {expected} in {body_ops:?}");
    }
    let lean_src = fixture.lean_source();
    for needle in [
        "CoreCallOp.ptrRead",
        "CoreCallOp.ptrWrite",
        "CoreCallOp.ptrCopy",
        "CoreCallOp.ptrCopyFrom",
        "CoreCallOp.ptrSwap",
    ] {
        assert!(lean_src.contains(needle), "missing {needle} in Captured.lean");
    }
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));

    // Unsupported pointees (e.g., references and `Box`) fail closed cleanly.
    for (name, bad_src) in [
        (
            "read-ref-pointee",
            "pub unsafe fn selected<'a>(p: *const &'a u8) -> &'a u8 { unsafe { core::ptr::read(p) } }\n",
        ),
        (
            "write-ref-pointee",
            "pub unsafe fn selected<'a>(p: *mut &'a u8, v: &'a u8) { unsafe { core::ptr::write(p, v) } }\n",
        ),
        (
            "copy-ref-pointee",
            "pub unsafe fn selected<'a>(s: *const &'a u8, d: *mut &'a u8, n: usize) { unsafe { core::ptr::copy(s, d, n) } }\n",
        ),
        (
            "swap-ref-pointee",
            "pub unsafe fn selected<'a>(x: *mut &'a u8, y: *mut &'a u8) { unsafe { core::ptr::swap(x, y) } }\n",
        ),
    ] {
        let bad = Capture::new(bad_src.as_bytes());
        let bad_out = bad.selected_command().output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        bad.assert_no_capture_artifacts();
    }
}
#[test]
fn pointer_expose_and_with_exposed_provenance_casts_capture() {
    // Thin raw pointers cast to integer types (`PointerExposeProvenance` ->
    // `CastKind::PtrToInt`) and integer types cast to thin raw pointers
    // (`PointerWithExposedProvenance` -> `CastKind::IntToPtr`) capture cleanly
    // in Profile v2, including zerocopy's `AsAddress::addr`-style `p as usize`.
    let ok_src = b"pub fn as_addr_const(p: *const u8) -> usize { p as usize }\n\
        pub fn as_addr_mut(p: *mut u32) -> usize { p as usize }\n\
        pub fn as_addr_i64(p: *const u32) -> i64 { p as i64 }\n\
        pub fn as_addr_u8(p: *const u8) -> u8 { p as u8 }\n\
        pub fn from_usize_const(a: usize) -> *const u8 { a as *const u8 }\n\
        pub fn from_i64_mut(a: i64) -> *mut u32 { a as *mut u32 }\n\
        pub fn roundtrip_read(x: u32) -> u32 {\n\
            let p: *const u32 = &raw const x;\n\
            let a: usize = p as usize;\n\
            let q: *const u32 = a as *const u32;\n\
            unsafe { *q }\n\
        }\n";
    let ok_fixture = Capture::new(ok_src);
    let ok_out = ok_fixture
        .command()
        .args([
            "--select=as_addr_const",
            "--select=as_addr_mut",
            "--select=as_addr_i64",
            "--select=as_addr_u8",
            "--select=from_usize_const",
            "--select=from_i64_mut",
            "--select=roundtrip_read",
        ])
        .output()
        .unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");
    assert_eq!(ok_fixture.manifest()["program"]["mir_profile_version"], 2);
    let ok_lean = ok_fixture.lean_source();
    assert!(ok_lean.contains("CastKind.ptrToInt"), "{ok_lean}");
    assert!(ok_lean.contains("CastKind.intToPtr"), "{ok_lean}");
    compile_captured_lean_if_trusted_sources_present(&ok_fixture.output.join("Captured.lean"));
}

#[test]
fn captures_statement_intrinsic_assume_and_copy_nonoverlapping_under_stdlib_core() {
    // End-to-end `rustc` MIR extraction and `ir::Body::try_new` admission of
    // `StatementKind::Intrinsic(NonDivergingIntrinsic::{Assume, CopyNonOverlapping})`
    // under `--stdlib-crate=core`: both clear extraction and IR validation
    // (`unsupported: []`) and stop solely at `--stdlib-crate`'s Profile-v1-only
    // policy gate.
    let assume_core = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for bool {}\n\
        impl Copy for u8 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn assume(b: bool);\n\
        pub unsafe fn selected(b: bool) -> u8 {\n\
            unsafe { assume(b) };\n\
            1\n\
        }\n";
    let assume_fix = Capture::new(assume_core);
    let assume_out = assume_fix
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(assume_out.status.code(), Some(1), "{assume_out:?}");
    let assume_status = status(&assume_out);
    assert_eq!(assume_status["status"], "unsupported", "{assume_status}");
    assert_eq!(
        assume_status["unsupported"],
        serde_json::json!([]),
        "StatementKind::Intrinsic(Assume) must clear body extraction & IR checks: {assume_status}"
    );
    assert!(
        assume_status.to_string().contains("--stdlib-crate admits only Profile v1 bodies"),
        "expected Profile-v1-only stdlib gate after IR admission, got {assume_status}"
    );
    assume_fix.assert_no_capture_artifacts();

    let cno_core = b"#![feature(no_core, lang_items, intrinsics)]\n\
        #![allow(internal_features)]\n\
        #![no_core]\n\
        #[lang = \"pointee_sized\"] pub trait PointeeSized {}\n\
        #[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n\
        #[lang = \"sized\"] pub trait Sized: MetaSized {}\n\
        #[lang = \"copy\"] pub trait Copy {}\n\
        impl Copy for u32 {}\n\
        impl Copy for usize {}\n\
        impl Copy for *const u32 {}\n\
        impl Copy for *mut u32 {}\n\
        #[rustc_intrinsic]\n\
        pub unsafe fn copy_nonoverlapping<T>(src: *const T, dst: *mut T, count: usize);\n\
        pub unsafe fn selected(src: *const u32, dst: *mut u32, count: usize) {\n\
            unsafe { copy_nonoverlapping(src, dst, count) };\n\
        }\n";
    let cno_fix = Capture::new(cno_core);
    let cno_out = cno_fix
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(cno_out.status.code(), Some(1), "{cno_out:?}");
    let cno_status = status(&cno_out);
    assert_eq!(cno_status["status"], "unsupported", "{cno_status}");
    assert_eq!(
        cno_status["unsupported"],
        serde_json::json!([]),
        "StatementKind::Intrinsic(CopyNonOverlapping) must clear body extraction & IR checks: {cno_status}"
    );
    assert!(
        cno_status.to_string().contains("--stdlib-crate admits only Profile v1 bodies"),
        "expected Profile-v1-only stdlib gate after IR admission, got {cno_status}"
    );
    cno_fix.assert_no_capture_artifacts();
}

#[test]
fn profile_v2_captures_reborrow_and_coerce_shared() {
    let src = br#"
#![feature(reborrow)]
use core::marker::{CoerceShared, Reborrow};

pub struct MutWrap<'a>(pub &'a mut u32);
#[derive(Copy, Clone)]
pub struct ShrWrap<'a>(pub &'a u32);

impl Reborrow for MutWrap<'_> {}
impl<'a> CoerceShared<ShrWrap<'a>> for MutWrap<'a> {}

pub struct MutSlice<'a>(pub &'a mut [u8]);
#[derive(Copy, Clone)]
pub struct ShrSlice<'a>(pub &'a [u8]);

impl Reborrow for MutSlice<'_> {}
impl<'a> CoerceShared<ShrSlice<'a>> for MutSlice<'a> {}

pub fn direct_reborrow(mut x: u32) -> u32 {
    let m = MutWrap(&mut x);
    let m2: MutWrap<'_> = m;
    *m2.0 = 7;
    let s: ShrWrap<'_> = m;
    *s.0
}

pub fn reborrow_slice(s: &mut [u8]) -> usize {
    let m = MutSlice(s);
    let a: ShrSlice<'_> = m;
    let b: ShrSlice<'_> = m;
    a.0.len() + b.0.len()
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--panic=abort",
            "--allow-unstable-feature=reborrow",
            "--select=direct_reborrow",
            "--select=reborrow_slice",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in ["Trusted.MirAst.Rvalue.useRetag", "Trusted.MirAst.CastKind.transmute"] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn profile_v2_refuses_unsafe_binders_wrap_and_unwrap() {
    let src = br#"
#![feature(unsafe_binders)]
use core::unsafe_binder::{unwrap_binder, wrap_binder};

pub fn selected(x: u32) -> u32 {
    let b: unsafe<'a> u32 = unsafe { wrap_binder!(x) };
    unsafe { unwrap_binder!(b) }
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .selected_command()
        .args(["--panic=abort", "--allow-unstable-feature=unsafe_binders"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let fail = status(&out);
    assert_eq!(fail["status"], "unsupported", "{fail}");
    cap.assert_no_capture_artifacts();
}
