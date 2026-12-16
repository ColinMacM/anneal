// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture of `core::sync::atomic::Atomic<T>` as the pointee of a raw pointer
//! or `NonNull`, modeled as an opaque `[u8; N]` struct with `rustc`'s layout,
//! and the refusal of every other use of an atomic.

// The typed capture profile requires the x86-64 Linux standard library.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::path::PathBuf;
use std::process::{Command, Output};

use serde_json::Value;
use sha2::{Digest, Sha256};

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

/// The `u32` key that capture derives from a pre-hash identity string.
fn key_id(key: &str) -> u64 {
    let digest = Sha256::digest(key.as_bytes());
    u64::from(u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]))
}

/// Elaborate `Captured.lean` against `Trusted.MirAst` with the pinned Lean,
/// when the trusted Lean sources are present.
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

fn local_tys(manifest: &Value, name: &str) -> Vec<Value> {
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = bodies
        .iter()
        .find(|b| b["identity"].as_str().unwrap().ends_with(name))
        .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
    body["local_tys"].as_array().unwrap().clone()
}

/// zerocopy's `KnownLayout` impls for atomics cast a `NonNull<u8>` to
/// `NonNull<Self>` and take `*mut Self`; both capture, with the atomic
/// pointee modeled as an opaque struct holding `[u8; N]` at offset 0 with
/// `rustc`'s size and alignment.
#[test]
fn captures_atomic_raw_pointer_and_non_null_pointees() {
    let fixture = Capture::new(
        "use core::ptr::NonNull;\n\
         use core::sync::atomic::{AtomicBool, AtomicI16, AtomicU64, AtomicUsize};\n\
         pub trait Known {\n\
             fn raw_from_ptr_len(bytes: NonNull<u8>, meta: ()) -> NonNull<Self>;\n\
             fn pointer_to_metadata(ptr: *mut Self) -> ();\n\
         }\n\
         macro_rules! known { ($($t:ty),*) => { $(\n\
             impl Known for $t {\n\
                 fn raw_from_ptr_len(bytes: NonNull<u8>, _meta: ()) -> NonNull<Self> {\n\
                     bytes.cast::<Self>()\n\
                 }\n\
                 #[allow(clippy::unused_unit)]\n\
                 fn pointer_to_metadata(_ptr: *mut Self) -> () {}\n\
             }\n\
         )* } }\n\
         known!(AtomicBool, AtomicI16, AtomicU64, AtomicUsize);\n\
         pub fn bool_ptr(bytes: NonNull<u8>) -> NonNull<AtomicBool> {\n\
             <AtomicBool as Known>::raw_from_ptr_len(bytes, ())\n\
         }\n\
         pub fn u64_meta(p: *mut AtomicU64) {\n\
             <AtomicU64 as Known>::pointer_to_metadata(p)\n\
         }\n\
         pub fn i16_ptr(bytes: NonNull<u8>) -> NonNull<AtomicI16> {\n\
             <AtomicI16 as Known>::raw_from_ptr_len(bytes, ())\n\
         }\n\
         pub fn usize_to_raw(p: *const AtomicUsize) -> *const usize {\n\
             p.cast::<usize>()\n\
         }\n\
         pub fn u64_as(p: *mut AtomicU64) -> *mut u64 {\n\
             p as *mut u64\n\
         }\n\
         pub fn bool_as_ptr(p: NonNull<AtomicBool>) -> *mut AtomicBool {\n\
             p.as_ptr()\n\
         }\n",
    );
    let out = fixture.run(&[
        "--select=bool_ptr",
        "--select=u64_meta",
        "--select=i16_ptr",
        "--select=usize_to_raw",
        "--select=u64_as",
        "--select=bool_as_ptr",
    ]);
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let manifest = fixture.manifest();
    for (body, local, operand, size, ptr_kind) in [
        ("::bool_ptr", 0, "bool", 1u32, "non_null"),
        ("::u64_meta", 1, "u64", 8, "raw_ptr"),
        ("::i16_ptr", 0, "i16", 2, "non_null"),
        ("::usize_to_raw", 1, "usize", 8, "raw_ptr"),
        ("::u64_as", 1, "u64", 8, "raw_ptr"),
        ("::bool_as_ptr", 0, "bool", 1, "raw_ptr"),
    ] {
        let ptr = &local_tys(&manifest, body)[local];
        assert_eq!(ptr["kind"], ptr_kind, "{body}: {ptr}");
        let pointee = &ptr["pointee"];
        assert_eq!(pointee["kind"], "struct", "{body}: {pointee}");
        let key = format!("anneal:atomic-pointee:v1:core::sync::atomic::Atomic<{operand}>");
        assert_eq!(pointee["layout"]["id"], key_id(&key), "{key}: {pointee}");
        assert_eq!(pointee["layout"]["size"], size, "{body}: {pointee}");
        assert_eq!(pointee["layout"]["align_log2"], size.trailing_zeros(), "{body}: {pointee}");
        assert_eq!(pointee["layout"]["field_offsets"], serde_json::json!([0]), "{pointee}");
        let field = &pointee["fields"][0];
        assert_eq!(field["kind"], "array", "{body}: {field}");
        assert_eq!(field["len"], size, "{body}: {field}");
    }
    let lean_path = fixture.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.ptrCast"), "{lean}");
    elaborate_captured_lean(&lean_path);
}

/// An atomic is admitted only as the direct pointee of a raw pointer or
/// `NonNull`, a pointer to an atomic is never dereferenced, and no `core`
/// call other than a pointer cast may mention an atomic, so a captured body
/// never accesses an atomic.
#[test]
fn refuses_every_other_use_of_an_atomic() {
    let mut failures = Vec::new();
    for (name, src, needle) in [
        (
            "by-value-argument",
            "use core::sync::atomic::AtomicU8;\n\
             pub fn selected(a: AtomicU8) -> AtomicU8 { a }\n",
            "unsupported type: std::sync::atomic::Atomic<u8>",
        ),
        (
            "constant",
            "use core::sync::atomic::AtomicU8;\n\
             pub fn selected() -> u8 { AtomicU8::new(3).into_inner() }\n",
            "Atomic<u8>",
        ),
        (
            "shared-reference",
            "use core::sync::atomic::{AtomicBool, Ordering};\n\
             pub fn selected(a: &AtomicBool) -> bool { a.load(Ordering::Relaxed) }\n",
            "sync::atomic::Atomic<bool>",
        ),
        (
            "struct-field",
            "pub struct S { pub a: core::sync::atomic::AtomicU16 }\n\
             pub fn selected(s: *mut S) -> *mut S { s }\n",
            "interior-mutable or unsafe-field structs are unsupported",
        ),
        (
            "array-pointee",
            "pub fn selected(\n\
                 p: *mut [core::sync::atomic::AtomicU8; 2],\n\
             ) -> *mut [core::sync::atomic::AtomicU8; 2] { p }\n",
            "unsupported type: std::sync::atomic::Atomic<u8>",
        ),
        (
            "slice-pointee",
            "pub fn selected(\n\
                 p: *mut [core::sync::atomic::AtomicU8],\n\
             ) -> *mut [core::sync::atomic::AtomicU8] { p }\n",
            "unsupported type: std::sync::atomic::Atomic<u8>",
        ),
        (
            "atomic-ptr",
            "pub fn selected(\n\
                 p: *mut core::sync::atomic::AtomicPtr<u8>,\n\
             ) -> *mut core::sync::atomic::AtomicPtr<u8> { p }\n",
            "only atomics of `bool` and primitive integers are admitted",
        ),
        (
            "raw-borrow-of-deref",
            "use core::sync::atomic::AtomicU8;\n\
             pub unsafe fn selected(p: *mut AtomicU8) -> *mut AtomicU8 { unsafe { &raw mut *p } }\n",
            "dereferencing a pointer to",
        ),
        (
            "load-through-deref",
            "use core::sync::atomic::{AtomicU32, Ordering};\n\
             pub unsafe fn selected(p: *const AtomicU32) -> u32 {\n\
                 unsafe { (*p).load(Ordering::SeqCst) }\n\
             }\n",
            "dereferencing a pointer to",
        ),
        (
            "ptr-read",
            "use core::sync::atomic::AtomicU8;\n\
             pub unsafe fn selected(p: *const AtomicU8) -> u8 {\n\
                 unsafe { core::ptr::read(p).into_inner() }\n\
             }\n",
            "Atomic<u8>",
        ),
        (
            "ptr-write",
            "use core::sync::atomic::AtomicU8;\n\
             pub unsafe fn selected(p: *mut AtomicU8) {\n\
                 unsafe { core::ptr::write(p, AtomicU8::new(0)) }\n\
             }\n",
            "Atomic<u8>",
        ),
        (
            "copy-nonoverlapping",
            "use core::sync::atomic::AtomicU8;\n\
             pub unsafe fn selected(src: *const AtomicU8, dst: *mut AtomicU8) {\n\
                 unsafe { core::ptr::copy_nonoverlapping(src, dst, 1) }\n\
             }\n",
            "Atomic<u8>",
        ),
        (
            "pointer-arithmetic-call",
            "use core::sync::atomic::AtomicI64;\n\
             pub unsafe fn selected(p: *mut AtomicI64) -> *mut AtomicI64 { unsafe { p.add(1) } }\n",
            "Atomic<i64>",
        ),
        (
            "size-of-pointer",
            "pub fn selected() -> usize {\n\
                 core::mem::size_of::<*mut core::sync::atomic::AtomicU32>()\n\
             }\n",
            "only pointer casts may mention an atomic type",
        ),
        (
            "size-of-struct-holding-pointer",
            "pub struct Holder { pub p: *mut core::sync::atomic::AtomicU32 }\n\
             pub fn selected() -> usize { core::mem::size_of::<Holder>() }\n",
            "only pointer casts may mention an atomic type",
        ),
        (
            "non-null-new-unchecked",
            "use core::{ptr::NonNull, sync::atomic::AtomicU8};\n\
             pub unsafe fn selected(p: *mut AtomicU8) -> NonNull<AtomicU8> {\n\
                 unsafe { NonNull::new_unchecked(p) }\n\
             }\n",
            "Atomic<u8>",
        ),
    ] {
        let fixture = Capture::new(src);
        let out = fixture.run(&["--select=selected"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let status: Value = serde_json::from_str(stdout.trim()).unwrap_or(Value::Null);
        if out.status.code() != Some(1)
            || status["status"] != "unsupported"
            || !status.to_string().contains(needle)
        {
            failures.push(format!("{name}: expected {needle:?} in {out:?}"));
            continue;
        }
        for artifact in ["capture.json", "Captured.lean"] {
            assert!(
                std::fs::symlink_metadata(fixture.output.join(artifact)).is_err(),
                "{name}: {artifact} exists after a refused capture"
            );
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
