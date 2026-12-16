// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Monomorphic extraction of allowlisted sysroot `core` bodies: slice
//! iteration through `<[T]>::{iter, iter_mut}`,
//! `<&[T] as IntoIterator>::into_iter`, `core::slice::{Iter, IterMut}::new`,
//! and their `Iterator::next`, read from the distributed `Runtime(Optimized)`
//! MIR with the `IS_ZST` and `UbChecks` branches folded.

use serde_json::Value;

use crate::common::*;

/// `zlib-rs`-shaped slice loops. `length_histogram_kraft` is the length
/// histogram and Kraft over-subscription check of `zlib-rs`'s
/// `inflate::inftrees::inflate_table` (`for &len in lens` and
/// `for &sym in &count[1..]`), with `usize::from` / `u32::from` spelled as
/// `as` casts.
const SLICE_ITER_SRC: &[u8] = br#"
const MAX_BITS: usize = 15;

pub fn length_histogram_kraft(lens: &[u16]) -> u32 {
    let mut count = [0u16; MAX_BITS + 1];
    let (mut min, mut max) = (MAX_BITS, 0);
    for &len in lens {
        if len > 0 {
            count[len as usize] += 1;
            max = Ord::max(max, len as usize);
            min = Ord::min(min, len as usize);
        }
    }
    let _ = (min, max);
    let mut left = 1u32;
    for &sym in &count[1..] {
        left = match (left << 1).checked_sub(sym as u32) {
            None => return u32::MAX,
            Some(v) => v,
        };
    }
    left
}

pub fn adler_like(buf: &[u8]) -> u32 {
    let mut a = 1u32;
    let mut b = 0u32;
    for x in buf.iter() {
        a = a.wrapping_add(*x as u32);
        b = b.wrapping_add(a);
    }
    (b << 16) | a
}

pub fn bump_all(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        *b = b.wrapping_add(1);
    }
}

pub fn bump_all_into_iter(buf: &mut [u8]) {
    for b in buf {
        *b = b.wrapping_add(1);
    }
}
"#;

const SLICE_ITER_SELECTS: [&str; 4] = [
    "--select=length_histogram_kraft",
    "--select=adler_like",
    "--select=bump_all",
    "--select=bump_all_into_iter",
];

fn body<'a>(manifest: &'a Value, identity: &str) -> &'a Value {
    manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .find(|body| body["identity"] == identity)
        .unwrap_or_else(|| panic!("missing body {identity} in {manifest}"))
}

#[test]
fn tree_borrows_captures_slice_iteration_through_sysroot_core_bodies() {
    let cap = Capture::new(SLICE_ITER_SRC);
    let out = cap
        .command()
        .args(["--panic=abort", "--experimental-tree-borrows"])
        .args(SLICE_ITER_SELECTS)
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 3, "{manifest}");
    for identity in [
        "rust-path-v1::core::slice::<impl [u8]>::iter",
        "rust-path-v1::core::slice::<impl [u8]>::iter_mut",
        "rust-path-v1::core::slice::iter::<impl core::iter::traits::collect::IntoIterator for &[u16]>::into_iter",
        "rust-path-v1::core::slice::iter::<impl core::iter::traits::collect::IntoIterator for &mut [u8]>::into_iter",
        "rust-path-v1::<core::slice::iter::Iter<'_, u8> as core::iter::traits::collect::IntoIterator>::into_iter",
        "rust-path-v1::core::slice::iter::Iter::<'_, u8>::new",
        "rust-path-v1::core::slice::iter::IterMut::<'_, u8>::new",
        "rust-path-v1::<core::slice::iter::Iter<'_, u8> as core::iter::traits::iterator::Iterator>::next",
        "rust-path-v1::<core::slice::iter::Iter<'_, u16> as core::iter::traits::iterator::Iterator>::next",
        "rust-path-v1::<core::slice::iter::IterMut<'_, u8> as core::iter::traits::iterator::Iterator>::next",
    ] {
        body(&manifest, identity);
    }
    // `Iter::next` branches on `IS_ZST` and on `UbChecks`. Both switches are
    // folded: the address-reading zero-sized arm (`*const T as usize`) and
    // the `precondition_check` call become empty `Unreachable` blocks, so
    // every surviving transmute is between raw pointers and `NonNull`, and
    // no call survives.
    let next = body(
        &manifest,
        "rust-path-v1::<core::slice::iter::Iter<'_, u8> as core::iter::traits::iterator::Iterator>::next",
    );
    let blocks = next["blocks"].as_array().unwrap();
    let terminators: Vec<&str> =
        blocks.iter().map(|block| block["terminator"]["kind"].as_str().unwrap()).collect();
    assert!(terminators.contains(&"unreachable"), "pruned arm not emptied: {next}");
    assert!(!terminators.contains(&"call"), "a call survived pruning: {next}");
    let mut transmutes = 0;
    for stmt in blocks.iter().flat_map(|block| block["statements"].as_array().unwrap()) {
        let value = &stmt["value"];
        if value["kind"] == "cast" && value["cast_kind"] == "transmute" {
            transmutes += 1;
            assert!(
                matches!(value["ty"]["kind"].as_str(), Some("non_null" | "raw_ptr")),
                "non-pointer transmute survived pruning: {stmt}"
            );
        }
    }
    assert!(transmutes > 0, "{next}");
    let lean_path = cap.output.join("Captured.lean");
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn slice_iteration_through_sysroot_core_bodies_requires_tree_borrows() {
    for select in SLICE_ITER_SELECTS {
        let cap = Capture::new(SLICE_ITER_SRC);
        let out = cap.command().args(["--panic=abort", select]).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{select}: {out:?}");
        let failure = status(&out);
        assert_eq!(failure["status"], "unsupported", "{select}: {failure}");
        assert!(
            failure.to_string().contains("unsupported type: std::slice::Iter"),
            "{select}: {failure}"
        );
    }
}

#[test]
fn zero_sized_slice_iterators_are_refused() {
    let cap = Capture::new(
        br#"
pub fn count_units(xs: &[()]) -> usize {
    let mut n = 0usize;
    for _ in xs.iter() {
        n = n.wrapping_add(1);
    }
    n
}
"#,
    );
    let out = cap
        .command()
        .args(["--panic=abort", "--experimental-tree-borrows", "--select=count_units"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("zero-sized element types are unsupported"), "{failure}");
}

#[test]
fn sysroot_core_functions_outside_the_allowlist_stay_refused() {
    let cap = Capture::new(
        br#"
pub fn chunk_heads(buf: &[u8]) -> u8 {
    let mut acc = 0u8;
    for chunk in buf.chunks(2) {
        acc = acc.wrapping_add(chunk[0]);
    }
    acc
}
"#,
    );
    let out = cap
        .command()
        .args(["--panic=abort", "--experimental-tree-borrows", "--select=chunk_heads"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
}

/// The transmutes between raw pointers and `NonNull` that the sysroot slice
/// iterators perform are also admitted in local code: Profile v2 captures
/// `*mut u8` to `NonNull<u8>` and back as `CastKind::Transmute` (the result
/// is decoded at `MirTy.nonNull`, which faults on null).
#[test]
fn raw_ptr_non_null_transmutes_capture_in_profile_v2() {
    let cap = Capture::new(
        br#"
pub unsafe fn selected(p: *mut u8) -> *const u8 {
    let nn = unsafe { core::mem::transmute::<*mut u8, core::ptr::NonNull<u8>>(p) };
    unsafe { core::mem::transmute::<core::ptr::NonNull<u8>, *const u8>(nn) }
}
"#,
    );
    let out = cap.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean.contains("Trusted.MirAst.CastKind.transmute"), "{lean}");
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}
