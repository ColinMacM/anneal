// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pointer-bearing unions (`MaybeUninit<T>` of raw-pointer-bearing `T` and
//! crate-local unions with raw-pointer fields), `copy_nonoverlapping` of
//! raw-pointer-bearing elements, and pointer-bearing transmutes under Profile
//! v3 Tree Borrows (`--experimental-tree-borrows`), and their refusal in
//! Profile v2.

use crate::common::*;

const PTR_UNION_PRELUDE: &str = "use core::mem::MaybeUninit;\n\
    #[repr(C)]\n\
    #[derive(Clone, Copy)]\n\
    pub struct S { pub p: *mut u8, pub n: usize }\n\
    #[repr(C)]\n\
    #[derive(Clone, Copy)]\n\
    pub struct T { pub q: *mut u8, pub m: usize }\n\
    pub union U { pub p: *mut u8, pub n: usize }\n";

const PTR_UNION_BODIES: &str = "pub fn mu_ptr_ops(p: *mut u8) -> u8 {\n\
        let u = MaybeUninit::<*mut u8>::uninit();\n\
        let _ = u;\n\
        let z = MaybeUninit::<*mut u8>::zeroed();\n\
        let _ = z;\n\
        let m = MaybeUninit::new(p);\n\
        let r = unsafe { m.assume_init() };\n\
        unsafe { *r }\n\
    }\n\
    pub fn mu_struct_ops(p: *mut u8, n: usize) -> u8 {\n\
        let mut m = MaybeUninit::<S>::uninit();\n\
        let s: &mut S = m.write(S { p, n });\n\
        s.n = n.wrapping_add(1);\n\
        let q: *mut S = m.as_mut_ptr();\n\
        unsafe { (*q).n = 0 };\n\
        let v = unsafe { m.assume_init() };\n\
        unsafe { *v.p }\n\
    }\n\
    pub fn union_field_read(p: *mut u8) -> u8 {\n\
        let u = U { p };\n\
        let q = unsafe { u.p };\n\
        unsafe { *q }\n\
    }\n\
    pub fn copy_struct(src: *const S, dst: *mut S) -> u8 {\n\
        unsafe {\n\
            core::ptr::copy_nonoverlapping(src, dst, 1);\n\
            *(*dst).p\n\
        }\n\
    }\n\
    pub fn transmute_repr_c(p: *mut u8) -> u8 {\n\
        let a = S { p, n: 3 };\n\
        let b: T = unsafe { core::mem::transmute(a) };\n\
        unsafe { *b.q }\n\
    }\n\
    pub fn transmute_mu_to_struct(p: *mut u8) -> u8 {\n\
        let m = MaybeUninit::new(S { p, n: 2 });\n\
        let s: S = unsafe { core::mem::transmute(m) };\n\
        unsafe { *s.p }\n\
    }\n";

/// Under Tree Borrows, `MaybeUninit<*mut u8>` and `MaybeUninit<S>` for a
/// `#[repr(C)]` struct `S` of a raw pointer and data capture with their
/// `uninit`/`zeroed`/`new`/`write`/`as_mut_ptr`/`assume_init` calls, a
/// crate-local union with a raw-pointer field captures its aggregate and
/// field read, `copy_nonoverlapping::<S>` captures, and `#[repr(C)]`
/// struct-to-struct and `MaybeUninit<S>`-to-`S` transmutes capture as
/// `CastKind.transmute`; the rendered Lean compiles against the trusted
/// semantics.
#[test]
fn tree_borrows_captures_pointer_bearing_unions_copies_and_transmutes() {
    let fixture = Capture::new(format!("{PTR_UNION_PRELUDE}{PTR_UNION_BODIES}").as_bytes());
    let out = fixture
        .command()
        .args(["--scope=crate", "--panic=abort", "--experimental-tree-borrows"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "pointer-bearing unions should capture under Tree Borrows:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean_path = fixture.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.maybeUninitUninit",
        "Trusted.MirAst.CoreCallOp.maybeUninitZeroed",
        "Trusted.MirAst.CoreCallOp.maybeUninitNew",
        "Trusted.MirAst.CoreCallOp.maybeUninitWrite",
        "Trusted.MirAst.CoreCallOp.maybeUninitAsMutPtr",
        "Trusted.MirAst.CoreCallOp.maybeUninitAssumeInit ",
        "Trusted.MirAst.CoreCallOp.ptrCopyNonoverlapping",
        "Trusted.MirAst.CastKind.transmute",
        "Trusted.MirAst.Rvalue.aggregateUnion",
        "Trusted.MirAst.MirTy.union_",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in:\n{lean}");
    }
    let manifest = fixture.manifest();
    for name in [
        "mu_ptr_ops",
        "mu_struct_ops",
        "union_field_read",
        "copy_struct",
        "transmute_repr_c",
        "transmute_mu_to_struct",
    ] {
        assert!(
            manifest["program"]["bodies"]
                .as_array()
                .unwrap()
                .iter()
                .any(|b| b["identity"].as_str().unwrap_or("").ends_with(name)),
            "missing captured body {name}"
        );
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

/// Under Tree Borrows, pointer-bearing payloads and transmutes outside the
/// admitted fragment still fail closed with specific errors: references and
/// function pointers in `MaybeUninit<T>`, references in a union, a
/// `#[repr(Rust)]` pointer-bearing transmute, and a transmute that moves a
/// raw pointer to a different offset or into an integer.
#[test]
fn tree_borrows_refuses_unadmitted_pointer_bearing_unions_and_transmutes() {
    let refused_cases: &[(&str, &str, &str)] = &[
        (
            "maybe_uninit_mut_ref",
            "use core::mem::MaybeUninit;\n\
             pub fn selected(r: &mut u8) -> MaybeUninit<&mut u8> {\n\
                 MaybeUninit::new(r)\n\
             }\n",
            "MaybeUninit of a type holding a reference or raw pointer",
        ),
        (
            "maybe_uninit_fn_ptr",
            "use core::mem::MaybeUninit;\n\
             pub fn selected(f: fn()) -> MaybeUninit<fn()> {\n\
                 MaybeUninit::new(f)\n\
             }\n",
            "outside the pointer-free Profile v2 data fragment and is not a Tree Borrows payload",
        ),
        (
            "maybe_uninit_ptr_and_fn_ptr",
            "use core::mem::MaybeUninit;\n\
             #[repr(C)]\n\
             #[derive(Clone, Copy)]\n\
             pub struct F { pub p: *mut u8, pub f: fn() }\n\
             pub fn selected(x: F) -> MaybeUninit<F> {\n\
                 MaybeUninit::new(x)\n\
             }\n",
            "is not a Tree Borrows payload",
        ),
        (
            "union_ref_field",
            "pub union R<'a> { pub r: &'a u8, pub n: usize }\n\
             pub fn selected(x: &u8) -> usize {\n\
                 let u = R { r: x };\n\
                 unsafe { u.n }\n\
             }\n",
            "contains a reference, which Profile v3 Tree Borrows does not admit in a union",
        ),
        (
            "transmute_repr_rust",
            "#[derive(Clone, Copy)]\n\
             pub struct A { pub p: *mut u8, pub n: usize }\n\
             #[derive(Clone, Copy)]\n\
             pub struct B { pub q: *mut u8, pub m: usize }\n\
             pub fn selected(p: *mut u8) -> u8 {\n\
                 let a = A { p, n: 3 };\n\
                 let b: B = unsafe { core::mem::transmute(a) };\n\
                 unsafe { *b.q }\n\
             }\n",
            "is `#[repr(Rust)]`, whose layout is unspecified",
        ),
        (
            "transmute_moves_pointer",
            "#[repr(C)]\n\
             #[derive(Clone, Copy)]\n\
             pub struct A { pub p: *mut u8, pub n: usize }\n\
             #[repr(C)]\n\
             #[derive(Clone, Copy)]\n\
             pub struct B { pub m: usize, pub q: *mut u8 }\n\
             pub fn selected(p: *mut u8) -> u8 {\n\
                 let a = A { p, n: 3 };\n\
                 let b: B = unsafe { core::mem::transmute(a) };\n\
                 unsafe { *b.q }\n\
             }\n",
            "moves raw pointers",
        ),
        (
            "transmute_int_to_ptr",
            "pub fn selected(x: usize) -> *mut u8 {\n\
                 unsafe { core::mem::transmute::<usize, *mut u8>(x) }\n\
             }\n",
            "moves raw pointers",
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture
            .selected_command()
            .args(["--panic=abort", "--experimental-tree-borrows"])
            .output()
            .unwrap();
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

/// Profile v2 refuses every pointer-bearing union, `copy_nonoverlapping` of a
/// raw-pointer-bearing element, and pointer-bearing transmute that Tree
/// Borrows admits.
#[test]
fn profile_v2_refuses_pointer_bearing_unions_copies_and_transmutes() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "mu_ptr_ops",
            "pub fn selected(p: *mut u8) -> u8 { mu_ptr_ops(p) }\n",
            "MaybeUninit of a type holding a reference or raw pointer",
        ),
        (
            "mu_struct_ops",
            "pub fn selected(p: *mut u8) -> u8 { mu_struct_ops(p, 1) }\n",
            "is outside the pointer-free Profile v2 data fragment: std::mem::MaybeUninit<S>",
        ),
        (
            "union_field_read",
            "pub fn selected(p: *mut u8) -> u8 { union_field_read(p) }\n",
            "contains a reference or raw pointer",
        ),
        (
            "copy_struct",
            "pub fn selected(a: *const S, b: *mut S) -> u8 { copy_struct(a, b) }\n",
            "is outside the Profile v2 type fragment",
        ),
        (
            "transmute_repr_c",
            "pub fn selected(p: *mut u8) -> u8 { transmute_repr_c(p) }\n",
            "unsupported cast Transmute",
        ),
    ];
    for (name, selected, expected) in cases {
        let fixture =
            Capture::new(format!("{PTR_UNION_PRELUDE}{PTR_UNION_BODIES}{selected}").as_bytes());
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
