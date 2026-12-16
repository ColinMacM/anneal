// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Raw-pointer pointees beyond plain data: the opaque one-byte
//! `core::ffi::c_void` and `[MaybeUninit<u8>; N]` byte chunks.

use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::common::*;

/// The `u32` key that capture derives from a pre-hash identity string.
fn key_id(key: &str) -> u64 {
    let digest = Sha256::digest(key.as_bytes());
    u64::from(u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]))
}

fn local_tys(manifest: &Value, name: &str) -> Vec<Value> {
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    let body = bodies
        .iter()
        .find(|b| b["identity"].as_str().unwrap().ends_with(name))
        .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
    body["local_tys"].as_array().unwrap().clone()
}

/// The address-only and untyped-copy raw-pointer operations on `*mut c_void`
/// and `NonNull<c_void>` that allocator and FFI code such as zlib-rs's
/// `allocate.rs` uses capture, with `c_void` lowered to a sysroot fieldless
/// enum with a `u8` tag and discriminants `[0, 1]` (one byte, so `add` has
/// stride 1 and `copy` copies `count` bytes), including as the pointee of a
/// struct field.
#[test]
fn profile_v2_captures_opaque_c_void_raw_pointer_pointees() {
    let fixture = Capture::new(
        b"use core::ffi::c_void;\n\
          use core::ptr::NonNull;\n\
          pub struct Stream { pub opaque: *mut c_void, pub len: usize }\n\
          pub unsafe fn add_cast(p: *mut c_void, n: usize) -> *mut u8 {\n\
              unsafe { p.add(n).cast::<u8>() }\n\
          }\n\
          pub unsafe fn sub_offset(p: *const c_void, n: usize, k: isize) -> *const c_void {\n\
              unsafe { p.sub(n).offset(k).wrapping_add(1).wrapping_sub(1) }\n\
          }\n\
          pub unsafe fn byte_ops(p: *mut c_void) -> *mut c_void {\n\
              unsafe { p.byte_add(2).byte_sub(1) }\n\
          }\n\
          pub fn null_checks(p: *mut c_void) -> bool { p.is_null() && p.is_aligned() }\n\
          pub fn nulls() -> (*mut c_void, *const c_void) {\n\
              (core::ptr::null_mut(), core::ptr::null())\n\
          }\n\
          pub unsafe fn copies(src: *const c_void, dst: *mut c_void, n: usize) {\n\
              unsafe {\n\
                  core::ptr::copy_nonoverlapping(src, dst, n);\n\
                  core::ptr::copy(src, dst, n);\n\
              }\n\
          }\n\
          pub fn non_null(p: NonNull<c_void>) -> *mut c_void { p.as_ptr() }\n\
          pub fn non_null_cast(p: NonNull<c_void>) -> NonNull<u8> { p.cast() }\n\
          pub unsafe fn non_null_new(p: *mut c_void) -> NonNull<c_void> {\n\
              unsafe { NonNull::new_unchecked(p) }\n\
          }\n\
          pub fn from_u8(p: *mut u8) -> *mut c_void { p as *mut c_void }\n\
          pub fn field(s: Stream) -> *mut c_void { s.opaque }\n\
          pub unsafe fn zero(p: *mut c_void, n: usize) {\n\
              unsafe { core::ptr::write_bytes(p, 0u8, n) }\n\
          }\n\
          pub fn addr_ops(p: *const c_void, q: *mut c_void) -> bool {\n\
              core::ptr::eq(p, q.cast_const()) && !p.cast_mut().is_null()\n\
          }\n\
          pub fn dangling() -> NonNull<c_void> { NonNull::dangling() }\n",
    );
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        out.status.success(),
        "c_void raw-pointer ops should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = fixture.lean_source();
    for needle in [
        "Trusted.MirAst.CoreCallOp.ptrAdd",
        "Trusted.MirAst.CoreCallOp.ptrSub",
        "Trusted.MirAst.CoreCallOp.ptrOffset",
        "Trusted.MirAst.CoreCallOp.ptrWrappingAdd",
        "Trusted.MirAst.CoreCallOp.ptrWrappingSub",
        "Trusted.MirAst.CoreCallOp.ptrByteAdd",
        "Trusted.MirAst.CoreCallOp.ptrByteSub",
        "Trusted.MirAst.CoreCallOp.ptrIsNull",
        "Trusted.MirAst.CoreCallOp.ptrIsAligned",
        "Trusted.MirAst.CoreCallOp.ptrNull",
        "Trusted.MirAst.CoreCallOp.ptrCopyNonoverlapping",
        "Trusted.MirAst.CoreCallOp.ptrCopy ",
        "Trusted.MirAst.CoreCallOp.ptrCast",
        "Trusted.MirAst.CoreCallOp.nonNullNewUnchecked",
        "Trusted.MirAst.CoreCallOp.ptrWriteBytes",
        "Trusted.MirAst.CoreCallOp.rawPtrEq",
        "Trusted.MirAst.CoreCallOp.ptrCastConst",
        "Trusted.MirAst.CoreCallOp.ptrCastMut",
        "Trusted.MirAst.CoreCallOp.nonNullDangling",
    ] {
        assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    }
    let manifest = fixture.manifest();
    let c_void_id = key_id("anneal:adt:v1:core::ffi::c_void");
    for (body, local) in [("::add_cast", 1), ("::non_null", 1), ("::non_null_new", 0)] {
        let ptr = &local_tys(&manifest, body)[local];
        assert_eq!(ptr["kind"], "raw_ptr", "{body}: {ptr}");
        let pointee = &ptr["pointee"];
        assert_eq!(pointee["kind"], "enum", "{body}: {pointee}");
        assert_eq!(pointee["id"], c_void_id, "{body}: {pointee}");
        assert_eq!(pointee["discr_width"], "i8", "{body}: {pointee}");
        assert_eq!(pointee["discr_signed"], false, "{body}: {pointee}");
        assert_eq!(pointee["discriminants"], serde_json::json!(["0", "1"]), "{body}: {pointee}");
        assert_eq!(pointee["tag_repr"]["width"], "i8", "{body}: {pointee}");
    }
    let stream = &local_tys(&manifest, "::field")[1];
    assert_eq!(stream["kind"], "struct", "{stream}");
    assert_eq!(stream["fields"][0]["pointee"]["id"], c_void_id, "{stream}");
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// zlib-rs's `allocate.rs` `zalloc_fail`/`zfree_fail` bodies (verbatim from
/// zlib-rs 0.6.8, exported here instead of `#[cfg(test)]`) capture as
/// `extern "C"` definitions under `--allow-foreign-exports`, which previously
/// stopped at their `*mut c_void` parameters.
#[test]
fn foreign_exports_with_c_void_parameters_capture() {
    let fixture = Capture::new(
        b"use core::ffi::{c_uint, c_void};\n\
          #[unsafe(no_mangle)]\n\
          pub unsafe extern \"C\" fn zalloc_fail(_: *mut c_void, _: c_uint, _: c_uint) -> *mut c_void {\n\
              core::ptr::null_mut()\n\
          }\n\
          #[unsafe(no_mangle)]\n\
          pub unsafe extern \"C\" fn zfree_fail(_: *mut c_void, _: *mut c_void) {\n\
              // do nothing\n\
          }\n",
    );
    let out = fixture
        .command()
        .args(["--scope=crate", "--panic=abort", "--allow-foreign-exports"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "extern \"C\" definitions over c_void should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = fixture.manifest();
    let c_void_id = key_id("anneal:adt:v1:core::ffi::c_void");
    for body in ["::zalloc_fail", "::zfree_fail"] {
        let opaque = &local_tys(&manifest, body)[1];
        assert_eq!(opaque["pointee"]["id"], c_void_id, "{body}: {opaque}");
    }
}

/// `c_void` stays opaque: values, references, dereferences, and the
/// value-reading pointer operations are refused.
#[test]
fn refuses_c_void_values_references_and_value_reading_ops() {
    const BY_VALUE: &str = "is admitted only as the pointee of a raw pointer or `NonNull`";
    const DEREF: &str = "`c_void` is admitted only as a raw-pointer pointee that is never accessed";
    let refused_cases: &[(&str, &[u8], &str)] = &[
        (
            "c_void_shared_ref",
            b"use core::ffi::c_void;\n\
              pub fn selected(p: &c_void) -> *const c_void { p as *const c_void }\n",
            DEREF,
        ),
        (
            "c_void_mut_ref",
            b"use core::ffi::c_void;\n\
              pub unsafe fn selected(p: *mut c_void) -> *mut c_void {\n\
                  let r: &mut c_void = unsafe { &mut *p };\n\
                  r as *mut c_void\n\
              }\n",
            DEREF,
        ),
        (
            "c_void_ref_return",
            b"use core::ffi::c_void;\n\
              pub fn selected(p: &'static c_void) -> &'static c_void { p }\n",
            BY_VALUE,
        ),
        (
            "c_void_raw_deref",
            b"use core::ffi::c_void;\n\
              pub unsafe fn selected(p: *mut c_void) -> *mut c_void { unsafe { &raw mut *p } }\n",
            DEREF,
        ),
        (
            "c_void_ptr_read",
            b"use core::ffi::c_void;\n\
              pub unsafe fn selected(p: *const c_void) { let _v = unsafe { core::ptr::read(p) }; }\n",
            BY_VALUE,
        ),
        (
            "c_void_ptr_write",
            b"use core::ffi::c_void;\n\
              pub unsafe fn selected(p: *mut c_void, q: *const c_void) {\n\
                  unsafe { core::ptr::write(p, core::ptr::read(q)) }\n\
              }\n",
            BY_VALUE,
        ),
        (
            "c_void_read_unaligned",
            b"use core::ffi::c_void;\n\
              pub unsafe fn selected(p: *const c_void) { let _v = unsafe { p.read_unaligned() }; }\n",
            BY_VALUE,
        ),
        (
            "c_void_swap",
            b"use core::ffi::c_void;\n\
              pub unsafe fn selected(p: *mut c_void, q: *mut c_void) {\n\
                  unsafe { core::ptr::swap(p, q) }\n\
              }\n",
            BY_VALUE,
        ),
        (
            "c_void_size_of",
            b"use core::ffi::c_void;\n\
              pub fn selected() -> usize { core::mem::size_of::<c_void>() }\n",
            BY_VALUE,
        ),
    ];
    for (name, source, expected) in refused_cases {
        let fixture = Capture::new(source);
        let output = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert_refused(name, &fixture, &output, expected);
    }
}

/// zlib-rs's `inflate/writer.rs` `load_chunk`/`store_chunk` read and write
/// `[MaybeUninit<u8>; N]` chunks through pointers cast from
/// `*const/*mut MaybeUninit<u8>`; the array of `MaybeUninit<u8>` unions is an
/// admitted pointee of `read_unaligned`, `write_unaligned`, `add`, and
/// `copy_nonoverlapping`.
#[test]
fn profile_v2_captures_maybe_uninit_byte_chunk_pointees() {
    let fixture = Capture::new(
        b"use core::mem::MaybeUninit;\n\
          pub unsafe fn load_chunk(from: *const MaybeUninit<u8>) -> [MaybeUninit<u8>; 16] {\n\
              unsafe { core::ptr::read_unaligned(from.cast::<[MaybeUninit<u8>; 16]>()) }\n\
          }\n\
          pub unsafe fn store_chunk(out: *mut MaybeUninit<u8>, chunk: [MaybeUninit<u8>; 16]) {\n\
              unsafe { core::ptr::write_unaligned(out.cast(), chunk) }\n\
          }\n\
          pub unsafe fn copy_chunks(\n\
              src: *const [MaybeUninit<u8>; 8],\n\
              dst: *mut [MaybeUninit<u8>; 8],\n\
              n: usize,\n\
          ) -> *mut [MaybeUninit<u8>; 8] {\n\
              unsafe {\n\
                  core::ptr::copy_nonoverlapping(src, dst, n);\n\
                  dst.add(n)\n\
              }\n\
          }\n",
    );
    let out = fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(
        out.status.success(),
        "[MaybeUninit<u8>; N] pointees should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = fixture.lean_source();
    for needle in [
        "Trusted.MirAst.CoreCallOp.ptrReadUnaligned",
        "Trusted.MirAst.CoreCallOp.ptrWriteUnaligned",
        "Trusted.MirAst.CoreCallOp.ptrCopyNonoverlapping",
        "Trusted.MirAst.CoreCallOp.ptrAdd",
    ] {
        assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    }
    let ptr = &local_tys(&fixture.manifest(), "::copy_chunks")[2];
    assert_eq!(ptr["kind"], "raw_ptr", "{ptr}");
    assert_eq!(ptr["pointee"]["kind"], "array", "{ptr}");
    assert_eq!(ptr["pointee"]["elem"]["kind"], "union", "{ptr}");
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}
