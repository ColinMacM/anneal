// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture tests for Profile v2 pointer-free crate-local unions
//! (`MirTy.union_`, `Rvalue.aggregateUnion`) and raw-pointer aggregates
//! (`Rvalue.aggregateRawPtr`).

// The typed capture profile requires the x86-64 Linux standard library.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    path::PathBuf,
    process::{Command, Output},
};

use serde_json::Value;

struct Capture {
    directory: tempfile::TempDir,
    source: PathBuf,
    output: PathBuf,
}

impl Capture {
    fn new(source: &str) -> Self {
        let directory = tempfile::tempdir().expect("create capture fixture");
        let source_path = directory.path().join("input.rs");
        std::fs::write(&source_path, source).expect("write capture fixture");
        let output = directory.path().join("output");
        Self { directory, source: source_path, output }
    }

    fn run(&self, scopes: &[&str]) -> Output {
        let sysroot =
            anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot");
        Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(self.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg("--crate-name=session")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--panic=abort")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot)
            .arg("--source-file")
            .arg(&self.source)
            .args(scopes)
            .output()
            .expect("run anneal-rustc-capture")
    }

    fn manifest(&self) -> Value {
        serde_json::from_slice(
            &std::fs::read(self.output.join("capture.json")).expect("read capture manifest"),
        )
        .expect("parse capture manifest")
    }
}

fn elaborate_captured_lean(captured_lean: &std::path::Path) {
    let lean_src_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../trusted/lean");
    if !lean_src_root.join("Trusted/MirAst.lean").is_file() {
        return;
    }
    let lean_bin = anneal_testkit::default_lean_path().expect("resolve pinned Lean executable");
    let stage = tempfile::tempdir().expect("create temporary Lean build directory");
    let lean_lib = stage.path().join("lib");
    std::fs::create_dir_all(lean_lib.join("Trusted/MirAst")).unwrap();
    let modules = [
        "Trusted/MirAst/Types",
        "Trusted/MirAst/Places",
        "Trusted/MirAst/Rvalues",
        "Trusted/MirAst/Statements",
        "Trusted/MirAst/Terminators",
        "Trusted/MirAst/Body",
        "Trusted/MirAst",
    ];
    let captured_dir = captured_lean.parent().unwrap().to_path_buf();
    let sources = modules
        .iter()
        .map(|rel| {
            let src = lean_src_root.join(format!("{rel}.lean"));
            (lean_src_root.clone(), src, format!("{rel}.olean"))
        })
        .chain([(captured_dir, captured_lean.to_path_buf(), "Captured.olean".to_owned())]);
    for (dir, src, olean) in sources {
        let out = Command::new(&lean_bin)
            .current_dir(dir)
            .env("LEAN_PATH", &lean_lib)
            .arg("-DwarningAsError=true")
            .arg("-o")
            .arg(lean_lib.join(olean))
            .arg(&src)
            .output()
            .expect("invoke pinned lean");
        assert!(
            out.status.success(),
            "failed compiling {}: {}\n{}",
            src.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn captures_local_unions_and_elaborates_lean() {
    let src = r#"
#[repr(C)]
#[derive(Clone, Copy)]
pub union WordOrBytes {
    pub word: u32,
    pub bytes: [u8; 4],
    pub wide: u64,
}

#[repr(align(16))]
#[derive(Clone, Copy)]
pub union AlignedUnion {
    pub a: u16,
    pub b: u32,
}

#[derive(Clone, Copy)]
pub union ZstUnion {
    pub u: (),
    pub arr: [u8; 0],
}

#[derive(Clone, Copy)]
pub struct Holder {
    pub u: WordOrBytes,
    pub tag: u8,
}

pub const CONST_UNION: WordOrBytes = WordOrBytes { word: 0x0403_0201 };
pub const CONST_ZST: ZstUnion = ZstUnion { u: () };

pub fn build_and_read_bytes(x: u32) -> u8 {
    let u = WordOrBytes { word: x };
    unsafe { u.bytes[0] }
}

pub fn overwrite_field(x: u32, b: u8) -> u32 {
    let mut u = WordOrBytes { word: x };
    u.bytes = [b, 0, 0, 0];
    unsafe { u.word }
}

pub fn overwrite_whole_then_field(x: u32, y: u32) -> u32 {
    let mut u = WordOrBytes { word: x };
    u.word = y;
    unsafe { u.word }
}

pub fn read_const_union() -> u8 {
    let u = CONST_UNION;
    let _z = CONST_ZST;
    unsafe { u.bytes[1] }
}

pub fn holder_union_field(x: u32) -> u32 {
    let h = Holder { u: WordOrBytes { word: x }, tag: 1 };
    unsafe { h.u.word }
}

pub fn aligned_union_roundtrip(x: u32) -> u32 {
    let u = AlignedUnion { b: x };
    unsafe { u.b }
}

pub fn ref_union_read(u: &WordOrBytes) -> u32 {
    unsafe { u.word }
}
"#;
    let cap = Capture::new(src);
    let out = cap.run(&["--scope", "crate"]);
    assert!(
        out.status.success(),
        "whole-crate union capture failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert!(bodies.len() >= 7, "expected >= 7 captured bodies, got {}", bodies.len());
    let serialized = serde_json::to_string(&manifest).unwrap();
    assert!(serialized.contains("\"kind\":\"union\""), "expected union type in manifest");
    assert!(
        serialized.contains("\"kind\":\"aggregate_union\""),
        "expected aggregate_union in manifest"
    );
    elaborate_captured_lean(&cap.output.join("Captured.lean"));
}

#[test]
fn admits_bounded_generic_union_with_verified_trait_bounds() {
    let src = r#"
#[derive(Clone, Copy)]
pub union GenU<T: Copy> {
    pub val: T,
    pub raw: [u8; 4],
}

pub fn instantiate_gen_union(x: u32) -> u8 {
    let u: GenU<u32> = GenU { val: x };
    unsafe { u.raw[0] }
}
"#;
    let cap = Capture::new(src);
    let out = cap.run(&["--select", "instantiate_gen_union"]);
    assert!(
        out.status.success(),
        "bounded generic union with satisfied Copy bound should succeed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let manifest = cap.manifest();
    let serialized = serde_json::to_string(&manifest).unwrap();
    assert!(serialized.contains("\"kind\":\"union\""), "expected union type in manifest");
    elaborate_captured_lean(&cap.output.join("Captured.lean"));
}

#[test]
fn refuses_disallowed_unions() {
    let cases = [
        (
            "packed union",
            "#[repr(packed)] pub union P { pub a: u8, pub b: u32 }\npub fn f(p: P) -> u8 { unsafe { p.a } }\n",
            "packed",
        ),
        (
            "Drop union",
            "pub union D { pub a: u8 }\nimpl Drop for D { fn drop(&mut self) {} }\npub fn f(d: D) -> u8 { unsafe { d.a } }\n",
            "Drop",
        ),
        (
            "pointer-bearing union",
            "pub union PtrU { pub p: *const u8, pub n: usize }\npub fn f(u: PtrU) -> usize { unsafe { u.n } }\n",
            "reference or raw pointer",
        ),
        (
            "reference-bearing union",
            "pub union RefU<'a> { pub r: &'a u8, pub n: usize }\npub fn f<'a>(u: RefU<'a>) -> usize { unsafe { u.n } }\n",
            "reference or raw pointer",
        ),
        (
            "UnsafeCell union",
            "use core::cell::UnsafeCell;\npub union CellU { pub c: core::mem::ManuallyDrop<UnsafeCell<u8>>, pub n: u8 }\npub fn f(u: CellU) -> u8 { unsafe { u.n } }\n",
            "interior-mutable",
        ),
        (
            // Capture admits only pointer-free `MaybeUninit<T>`.
            "external pointer-bearing MaybeUninit union",
            "pub fn f(x: core::mem::MaybeUninit<*const u8>) -> core::mem::MaybeUninit<*const u8> { x }\n",
            "reference or raw pointer",
        ),
    ];
    for (label, src, expected) in cases {
        let cap = Capture::new(src);
        let out = cap.run(&["--select", "f"]);
        assert!(!out.status.success(), "{label} should have been refused, but succeeded");
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            combined.contains(expected),
            "{label}: expected error containing `{expected}`, got:\n{combined}"
        );
    }
}
