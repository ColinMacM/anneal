// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fixed arrays, rodata, slices, byte/zeroed/str core ops, and owned range
//! layouts.

use serde_json::Value;
use sha2::{Digest, Sha256};

use crate::common::*;

#[test]
fn profile_v2_captures_fixed_arrays_rodata_unsize_projected_discriminant_and_core_calls() {
    let src = b"\
        #[repr(u8)]\n\
        pub enum Tag { Alpha = 1, Beta = 2 }\n\
        const HEADER: [u8; 4] = [0x10, 0x20, 0x30, 0x40];\n\
        pub fn pack_u64_u32(hi: u64, lo: u32) -> [u8; 12] {\n\
            let [a0, a1, a2, a3, a4, a5, a6, a7] = hi.to_le_bytes();\n\
            let [b0, b1, b2, b3] = lo.to_le_bytes();\n\
            [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3]\n\
        }\n\
        pub fn repeat_and_unsize(v: u8) -> usize {\n\
            let arr = [v; 5];\n\
            let s: &[u8] = &arr;\n\
            s.len()\n\
        }\n\
        pub unsafe fn mut_unsize(arr: &mut [u8; 3]) -> &mut [u8] {\n\
            arr\n\
        }\n\
        pub unsafe fn raw_unsize(p: *const [u8; 4]) -> *const [u8] {\n\
            p\n\
        }\n\
        pub fn rodata_slice_len() -> usize {\n\
            let s: &[u8] = &HEADER;\n\
            s.len()\n\
        }\n\
        pub fn tag_eq(a: &Tag, b: &Tag) -> bool {\n\
            match (a, b) {\n\
                (Tag::Alpha, Tag::Alpha) | (Tag::Beta, Tag::Beta) => true,\n\
                _ => false,\n\
            }\n\
        }\n\
        pub fn array_eq(a: &[u8; 4]) -> bool {\n\
            *a == HEADER\n\
        }\n\
        pub fn array_head_tail(a: [u8; 4]) -> u8 {\n\
            let [first, .., last] = a;\n\
            first + last\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--select=pack_u64_u32",
            "--select=repeat_and_unsize",
            "--select=mut_unsize",
            "--select=raw_unsize",
            "--select=rodata_slice_len",
            "--select=tag_eq",
            "--select=array_eq",
            "--select=array_head_tail",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "Profile v2 array crate capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("MirTy.array"), "{lean}");
    assert!(lean.contains("ProjectionElem.constantIndex"), "{lean}");
    assert!(lean.contains("Rvalue.aggregateArray"), "{lean}");
    assert!(lean.contains("Rvalue.repeat_"), "{lean}");
    assert!(lean.contains("CastKind.unsize"), "{lean}");
    assert!(lean.contains("CoreCallOp.intToLeBytes"), "{lean}");
    assert!(lean.contains("CoreCallOp.arrayEq"), "{lean}");
    assert!(lean.contains("ConstLit.rodataRef"), "{lean}");
}

#[test]
fn profile_v2_refuses_unsupported_array_and_rodata_shapes() {
    for (name, source, expected_reason) in [
        (
            "array-of-refs",
            "pub fn selected<'a>(a: [&'a u8; 2]) -> u8 { *a[0] }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "array-of-overflow-pair",
            "pub fn selected(a: [(u32, bool); 2]) -> u32 { a[0].0 }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "array-of-ref-tuple",
            "pub fn selected<'a>(a: [(&'a u8, u16); 2]) -> u8 { *a[0].0 }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "array-of-refs-partial-eq",
            "pub fn selected<'a>(a: &[&'a u8; 2], b: &[&'a u8; 2]) -> bool { a == b }\n",
            "outside the Profile v2 type fragment",
        ),
        (
            "enum-array-custom-partial-eq",
            "#[repr(u8)] pub enum Tag { A = 0, B = 1 }\n\
             impl PartialEq for Tag { fn eq(&self, _: &Self) -> bool { true } }\n\
             pub fn selected(a: &[Tag; 2], b: &[Tag; 2]) -> bool { *a == *b }\n",
            "unsupported PartialEq::eq types",
        ),
        (
            "wrapper-unsize",
            "pub struct Wrap<T: ?Sized>(pub T);\n\
             pub fn selected<'a>(w: &'a Wrap<[u8; 2]>) -> &'a Wrap<[u8]> { w }\n",
            "lacks layout",
        ),
        (
            "rodata-with-provenance",
            "const P: *const u8 = {\n\
                 const INNER: &u8 = &7u8;\n\
                 (&INNER as *const &u8).cast::<u8>()\n\
             };\n\
             pub fn selected() -> *const u8 { P }\n",
            "provenance-bearing global allocation constants are unsupported",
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

/// Slices of every scalar, array, and data-struct element type are admitted
/// local types, and `<[T]>::len` (which reads only the slice metadata) is
/// modeled for all of them.
#[test]
fn profile_v2_admits_scalar_slices_and_metadata_only_slice_len() {
    let admitted = Capture::new(b"pub fn selected<'a>(s: &'a [bool]) -> &'a [bool] { s }\n");
    let out = admitted.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = admitted.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean = std::fs::read_to_string(admitted.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("MirTy.slice Trusted.MirAst.MirTy.bool"), "{lean}");

    for source in [
        "pub fn selected(s: &[bool]) -> usize { s.len() }\n",
        "pub fn selected(s: &[[u8; 2]]) -> usize { s.len() }\n",
    ] {
        let fixture = Capture::new(source.as_bytes());
        let out = fixture.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{source}: {}\n{}", stdout(&out), stderr(&out));
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        assert!(lean.contains("CoreCallOp.sliceLen"), "{lean}");
    }
}

/// An array whose elements own heap buffers, such as Starnix eBPF's
/// `registers: [Type; 10]`, is owned data: it may be a struct field or a
/// local, and its elements are projected and laid out at `rustc`'s stride.
#[test]
fn profile_v2_captures_arrays_of_owned_data() {
    let src = br#"
        pub struct Node {
            pub id: u64,
            pub parent: Option<Box<Node>>,
        }

        pub struct Regs {
            pub regs: [Node; 3],
            pub bufs: [Vec<u8>; 2],
            pub pc: u32,
        }

        pub fn reg_id(r: &Regs, i: usize) -> u64 {
            r.regs[i].id
        }

        pub fn buf_len(r: &Regs) -> usize {
            r.bufs[1].len()
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);
    let regs = structs
        .iter()
        .find(|s| s["fields"].as_array().is_some_and(|f| f.len() == 3 && f[0]["kind"] == "array"))
        .unwrap_or_else(|| panic!("{manifest}"));
    assert_eq!(regs["fields"][0]["elem"]["kind"], "rec_adt", "{regs}");
    assert_eq!(regs["fields"][0]["len"], 3, "{regs}");
    assert_eq!(regs["fields"][1]["elem"]["kind"], "vec", "{regs}");
}

#[test]
fn captures_core_scalar_ops_and_slice_get_unchecked_int_slices() {
    let src = b"\
        pub fn core_scalar_and_layout(a: u64, b: i16, c: u16, d: u64, e: [u8; 2], f: [u8; 4], sh: u32) -> (u32, u32, u32, u32, u16, u64, u64, Option<u64>, Option<i16>, (u64, bool), (i64, bool), usize, usize, usize, u16, i32) {\n\
            let o1 = a.count_ones();\n\
            let o2 = b.count_ones();\n\
            let z1 = a.trailing_zeros();\n\
            let z2 = b.trailing_zeros();\n\
            let p2 = c.next_power_of_two();\n\
            let nm = d.next_multiple_of(8);\n\
            let dc = d.div_ceil(8);\n\
            let cs_u = a.checked_shl(sh);\n\
            let cs_i = b.checked_shl(sh);\n\
            let om_u = a.overflowing_mul(d);\n\
            let sa = b as i64;\n\
            let om_i = sa.overflowing_mul(3);\n\
            let sz_opt = core::mem::size_of::<Option<u64>>();\n\
            let sz_slice_ref = core::mem::size_of::<&[u16]>();\n\
            let sz_arr = core::mem::size_of::<[u8; 4]>();\n\
            let from_u = u16::from_le_bytes(e);\n\
            let from_i = i32::from_le_bytes(f);\n\
            (o1, o2, z1, z2, p2, nm, dc, cs_u, cs_i, om_u, om_i, sz_opt, sz_slice_ref, sz_arr, from_u, from_i)\n\
        }\n\
        pub unsafe fn core_slice_get_unchecked<'a>(s16: &'a [u16], s32: &'a [i32], idx: usize, start: usize, end: usize) -> (&'a [u16], &'a [u16], &'a [i32], &'a u16) {\n\
            let p1 = unsafe { s16.get_unchecked(..end) };\n\
            let p2 = unsafe { s16.get_unchecked(start..) };\n\
            let p3 = unsafe { s32.get_unchecked(start..end) };\n\
            let p4 = unsafe { s16.get_unchecked(idx) };\n\
            (p1, p2, p3, p4)\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args(["--select=core_scalar_and_layout", "--select=core_slice_get_unchecked"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "core scalar ops capture failed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.sliceGetUncheckedRangeTo",
        "CoreCallOp.sliceGetUncheckedRangeFrom",
        "CoreCallOp.sliceGetUncheckedRange",
        "CoreCallOp.sliceGetUncheckedIndex",
        "CoreCallOp.numNextMultipleOf",
        "CoreCallOp.numDivCeil",
        "CoreCallOp.numCheckedShl",
        "CoreCallOp.numCountOnes",
        "CoreCallOp.numTrailingZeros",
        "CoreCallOp.numNextPowerOfTwo",
        "CoreCallOp.numOverflowingMul",
        "CoreCallOp.memSizeOf",
        "CoreCallOp.intFromLeBytes",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn captures_array_index_range_range_from_and_range_to_in_profile_v2() {
    let source = b"\
        pub fn sub_shared<'a>(a: &'a [u8; 8], s: usize, e: usize) -> &'a [u8] {\n\
            &a[s..e]\n\
        }\n\
        pub fn sub_mut<'a>(a: &'a mut [u16; 4], s: usize, e: usize) -> &'a mut [u16] {\n\
            &mut a[s..e]\n\
        }\n\
        pub fn from_shared<'a>(a: &'a [u8; 8], s: usize) -> &'a [u8] {\n\
            &a[s..]\n\
        }\n\
        pub fn from_mut<'a>(a: &'a mut [u8; 8], s: usize) -> &'a [u8] {\n\
            &mut a[s..]\n\
        }\n\
        pub fn to_shared<'a>(a: &'a [u8; 8], e: usize) -> &'a [u8] {\n\
            &a[..e]\n\
        }\n\
        pub fn to_mut<'a>(a: &'a mut [u16; 4], e: usize) -> &'a mut [u16] {\n\
            &mut a[..e]\n\
        }\n\
        pub fn slice_to_mut<'a>(s: &'a mut [u32], e: usize) -> &'a mut [u32] {\n\
            &mut s[..e]\n\
        }\n\
        pub fn zero_prefix_len(n: usize) -> usize {\n\
            let zeros = [0u8; 8];\n\
            zeros[0..n].len()\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let json = fixture.manifest();
    assert_eq!(json["program"]["mir_profile_version"], 2, "{json}");
    let lean_path = fixture.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean.contains("CoreCallOp.sliceIndexRange Trusted.MirAst.Mutability.shared"), "{lean}");
    assert!(lean.contains("CoreCallOp.sliceIndexRange Trusted.MirAst.Mutability.mut"), "{lean}");
    assert!(
        lean.contains("CoreCallOp.sliceIndexRangeFrom Trusted.MirAst.Mutability.shared"),
        "{lean}"
    );
    assert!(
        lean.contains("CoreCallOp.sliceIndexRangeFrom Trusted.MirAst.Mutability.mut"),
        "{lean}"
    );
    assert!(
        lean.contains("CoreCallOp.sliceIndexRangeTo Trusted.MirAst.Mutability.shared"),
        "{lean}"
    );
    assert!(lean.contains("CoreCallOp.sliceIndexRangeTo Trusted.MirAst.Mutability.mut"), "{lean}");
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Negative: `RangeInclusive` indexing stays fail-closed.
    let neg_src = b"\
        pub fn selected<'a>(a: &'a [u8; 8], e: usize) -> &'a [u8] {\n\
            &a[..=e]\n\
        }\n";
    let neg_fixture = Capture::new(neg_src);
    let neg_out = neg_fixture.selected_command().output().unwrap();
    assert_eq!(neg_out.status.code(), Some(1), "{neg_out:?}");
    let failure = status(&neg_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    neg_fixture.assert_no_capture_artifacts();
}

/// Non-`usize` owned-data `core::ops::{Range, RangeTo, RangeFrom}<I>` lower to
/// `tcx.layout_of`-verified synthetic `MirTy.struct_` values (keyed by
/// canonical defining paths, so `std::ops::Range<u64>` and
/// `core::ops::Range<u64>` share one layout id and `RangeTo<u64>` vs
/// `RangeFrom<u64>` stay distinct), while `Range`/`RangeTo`/`RangeFrom<usize>`
/// stay on `MirTy.{range,rangeTo,rangeFrom}` so existing `SliceIndex`
/// contracts remain unchanged.
#[test]
fn profile_v2_lowers_non_usize_owned_ranges_to_layout_structs() {
    let src = br#"
        use core::ops::{Range, RangeFrom, RangeTo};
        pub use core::ops::Range as AliasedRange;

        #[derive(Clone, Copy)]
        pub struct LocalOffset {
            pub page: u32,
            pub byte: u16,
        }

        const CONST_RANGE_U64: Range<u64> = 1..5;
        const CONST_RANGE_TO_U64: RangeTo<u64> = ..9;
        const CONST_RANGE_UNIT: Range<()> = ()..();

        pub fn make_and_read_u64(a: u64, b: u64) -> u64 {
            let r: Range<u64> = a..b;
            r.end.wrapping_sub(r.start)
        }

        pub fn via_std_and_alias(r: std::ops::Range<u64>, s: AliasedRange<u64>) -> u64 {
            r.start.wrapping_add(s.end)
        }

        pub fn mutate_range(r: &mut Range<u64>, delta: u64) -> u64 {
            r.start = r.start.wrapping_add(delta);
            r.end.wrapping_sub(r.start)
        }

        pub fn range_to_and_from_u64(a: u64, b: u64) -> u64 {
            let rt: RangeTo<u64> = ..b;
            let rf: RangeFrom<u64> = a..;
            rt.end.wrapping_sub(rf.start)
        }

        pub fn small_and_signed_ranges(a: u32, b: u8, c: i64, d: isize) -> i64 {
            let r32: Range<u32> = 0..a;
            let r8: Range<u8> = 0..b;
            let ri64: Range<i64> = c..10;
            let risize: Range<isize> = d..10;
            ri64.start
                .wrapping_add(r32.end as i64)
                .wrapping_add(r8.end as i64)
                .wrapping_add(risize.start as i64)
        }

        pub fn zst_ranges() -> (Range<()>, RangeTo<()>, RangeFrom<()>) {
            (CONST_RANGE_UNIT, ..(), ()..)
        }

        pub fn nested_and_containers(
            opt: Option<Range<u64>>,
            res: Result<Range<u64>, u32>,
            nested: Range<Range<u64>>,
            local: Range<LocalOffset>,
            pair: (Range<u64>, u8),
        ) -> u64 {
            let from_opt = match opt {
                Some(r) => r.start,
                None => 0,
            };
            let from_res = match res {
                Ok(r) => r.end,
                Err(code) => code as u64,
            };
            let from_nested = nested.start.start.wrapping_add(nested.end.end);
            let from_local = local.end.page as u64;
            let from_pair = pair.0.start.wrapping_add(pair.1 as u64);
            let from_consts = CONST_RANGE_U64.start.wrapping_add(CONST_RANGE_TO_U64.end);
            let size_u64 = core::mem::size_of::<Range<u64>>() as u64;
            from_opt
                .wrapping_add(from_res)
                .wrapping_add(from_nested)
                .wrapping_add(from_local)
                .wrapping_add(from_pair)
                .wrapping_add(from_consts)
                .wrapping_add(size_u64)
        }

        // `usize` ranges remain on `MirTy.{range,rangeTo,rangeFrom}` so slice
        // indexing contracts stay untouched.
        pub fn usize_slice_ranges<'a>(s: &'a [u8], a: usize, b: usize) -> (&'a [u8], &'a [u8], &'a [u8]) {
            let sub = &s[a..b];
            let tail = &s[a..];
            let head = unsafe { s.get_unchecked(..b) };
            (sub, tail, head)
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));

    // Heap-owning containers (`Vec<Range<u64>>`, `Box<Range<u64>>`, and
    // `Range<Box<u64>>` with drop glue) also capture under `--panic=abort`.
    let heap_src = br#"
        use core::ops::Range;

        pub fn vec_and_box_ranges(v: Vec<Range<u64>>, b: Box<Range<u64>>) -> u64 {
            let r: &Range<u64> = &*b;
            (v.len() as u64).wrapping_add(r.end)
        }

        pub fn heap_range_drop(a: u64, b: u64) -> u64 {
            let r: Range<Box<u64>> = Box::new(a)..Box::new(b);
            (*r.start).wrapping_add(*r.end)
        }
    "#;
    let heap_fixture = Capture::new(heap_src);
    let heap_out =
        heap_fixture.command().args(["--scope=crate", "--panic=abort"]).output().unwrap();
    assert!(heap_out.status.success(), "{}\n{}", stdout(&heap_out), stderr(&heap_out));
    let heap_manifest = heap_fixture.manifest();
    let mut heap_structs = Vec::new();
    collect_structs(&heap_manifest, &mut heap_structs);
    assert!(
        heap_structs.iter().any(|s| {
            s["fields"]
                .as_array()
                .is_some_and(|f| f.len() == 2 && f[0]["kind"] == "box" && f[1]["kind"] == "box")
        }),
        "expected synthetic Range<Box<u64>> struct: {heap_manifest}"
    );

    let manifest = fixture.manifest();
    let mut structs = Vec::new();
    collect_structs(&manifest, &mut structs);

    let canonical_id = |key: &str| -> u64 {
        let digest = Sha256::digest(key.as_bytes());
        u64::from(u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]))
    };
    let expected_range_u64_id = canonical_id("anneal:adt:v1:core::ops::range::Range<u64>");
    let expected_range_to_u64_id = canonical_id("anneal:adt:v1:core::ops::range::RangeTo<u64>");
    let expected_range_from_u64_id = canonical_id("anneal:adt:v1:core::ops::range::RangeFrom<u64>");
    assert_ne!(expected_range_to_u64_id, expected_range_from_u64_id);

    // Every occurrence of `Range<u64>` (whether via `core::ops::Range`,
    // `std::ops::Range`, `AliasedRange`, `Option`, `Vec`, `Box`, or `Result`)
    // carries the canonical defining-path id and `rustc`'s 16-byte layout.
    let range_u64_structs: Vec<&Value> = structs
        .iter()
        .filter(|s| s["layout"]["id"].as_u64() == Some(expected_range_u64_id))
        .collect();
    assert!(!range_u64_structs.is_empty(), "{manifest}");
    for s in &range_u64_structs {
        assert_eq!(*s, range_u64_structs[0], "Range<u64> struct must be canonical");
        assert_eq!(s["layout"]["size"], 16, "{s}");
        assert_eq!(s["layout"]["align_log2"], 3, "{s}");
        assert_eq!(s["layout"]["field_offsets"], serde_json::json!([0, 8]), "{s}");
        assert_eq!(s["fields"].as_array().unwrap().len(), 2, "{s}");
    }

    // `RangeTo<u64>` and `RangeFrom<u64>` share an 8-byte layout but keep
    // distinct canonical ids.
    for (label, id) in
        [("RangeTo<u64>", expected_range_to_u64_id), ("RangeFrom<u64>", expected_range_from_u64_id)]
    {
        let found = structs
            .iter()
            .find(|s| s["layout"]["id"].as_u64() == Some(id))
            .unwrap_or_else(|| panic!("missing synthetic struct for {label}: {manifest}"));
        assert_eq!(found["layout"]["size"], 8, "{label}: {found}");
        assert_eq!(found["layout"]["align_log2"], 3, "{label}: {found}");
        assert_eq!(found["layout"]["field_offsets"], serde_json::json!([0]), "{label}: {found}");
    }

    // `Range<u32>` has size 8, align 4, offsets [0, 4]; `Range<()>` is ZST.
    let range_u32_id = canonical_id("anneal:adt:v1:core::ops::range::Range<u32>");
    let range_u32 = structs
        .iter()
        .find(|s| s["layout"]["id"].as_u64() == Some(range_u32_id))
        .unwrap_or_else(|| panic!("missing Range<u32>: {manifest}"));
    assert_eq!(range_u32["layout"]["size"], 8, "{range_u32}");
    assert_eq!(range_u32["layout"]["align_log2"], 2, "{range_u32}");
    assert_eq!(range_u32["layout"]["field_offsets"], serde_json::json!([0, 4]), "{range_u32}");

    let range_unit_id = canonical_id("anneal:adt:v1:core::ops::range::Range<()>");
    let range_unit = structs
        .iter()
        .find(|s| s["layout"]["id"].as_u64() == Some(range_unit_id))
        .unwrap_or_else(|| panic!("missing Range<()>: {manifest}"));
    assert_eq!(range_unit["layout"]["size"], 0, "{range_unit}");
    assert_eq!(range_unit["layout"]["align_log2"], 0, "{range_unit}");
    assert_eq!(range_unit["layout"]["field_offsets"], serde_json::json!([0, 0]), "{range_unit}");

    // `Range<usize>` / `RangeTo<usize>` / `RangeFrom<usize>` must NOT be
    // lowered to `MirTy.struct_`; they stay on
    // `MirTy.{range,rangeTo,rangeFrom}`.
    for usize_key in [
        "anneal:adt:v1:core::ops::range::Range<usize>",
        "anneal:adt:v1:core::ops::range::RangeTo<usize>",
        "anneal:adt:v1:core::ops::range::RangeFrom<usize>",
    ] {
        let forbidden_id = canonical_id(usize_key);
        assert!(
            !structs.iter().any(|s| s["layout"]["id"].as_u64() == Some(forbidden_id)),
            "usize range `{usize_key}` must stay on MirTy.range*, not MirTy.struct_"
        );
    }

    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(
        lean.contains(&format!("StructLayout.mk {expected_range_u64_id} 16 3 [0, 8]")),
        "{lean}"
    );
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateStruct"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.range "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.rangeFrom "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.MirTy.rangeTo "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateRange "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateRangeFrom "), "{lean}");
    assert!(lean.contains("Trusted.MirAst.Rvalue.aggregateRangeTo "), "{lean}");
}

/// `RangeInclusive<I>`, `RangeToInclusive<I>` (across integer widths including
/// `usize` and `isize`), and `RangeFull` lower to layout-verified synthetic
/// `MirTy.struct_` values, and `const` `RangeInclusive` / `RangeFull` items
/// capture cleanly under `--scope=crate`.
#[test]
fn profile_v2_lowers_range_inclusive_to_inclusive_and_full_to_synthetic_structs() {
    let source = br#"
use core::ops::{RangeFull, RangeInclusive, RangeToInclusive};

const CONST_INC: RangeInclusive<u32> = 1..=5;
const CONST_FULL: RangeFull = ..;

pub fn inc_u8_id(r: RangeInclusive<u8>) -> RangeInclusive<u8> { r }
pub fn inc_u16_id(r: RangeInclusive<u16>) -> RangeInclusive<u16> { r }
pub fn inc_u32_id(r: RangeInclusive<u32>) -> RangeInclusive<u32> { r }
pub fn inc_u64_id(r: RangeInclusive<u64>) -> RangeInclusive<u64> { r }
pub fn inc_u128_id(r: RangeInclusive<u128>) -> RangeInclusive<u128> { r }
pub fn inc_i8_id(r: RangeInclusive<i8>) -> RangeInclusive<i8> { r }
pub fn inc_i16_id(r: RangeInclusive<i16>) -> RangeInclusive<i16> { r }
pub fn inc_i32_id(r: RangeInclusive<i32>) -> RangeInclusive<i32> { r }
pub fn inc_i64_id(r: RangeInclusive<i64>) -> RangeInclusive<i64> { r }
pub fn inc_i128_id(r: RangeInclusive<i128>) -> RangeInclusive<i128> { r }
pub fn inc_isize_id(r: RangeInclusive<isize>) -> RangeInclusive<isize> { r }
pub fn inc_usize_id(r: RangeInclusive<usize>) -> RangeInclusive<usize> { r }
pub fn inc_const_val() -> RangeInclusive<u32> { CONST_INC }
pub fn inc_size_of() -> usize { core::mem::size_of::<RangeInclusive<u32>>() }
pub fn to_inc_u16_make(end: u16) -> RangeToInclusive<u16> { ..=end }
pub fn to_inc_usize_end(r: RangeToInclusive<usize>) -> usize { r.end }
pub fn full_make() -> RangeFull { .. }
pub fn full_const_val() -> RangeFull { CONST_FULL }
pub fn full_size_of() -> usize { core::mem::size_of::<RangeFull>() }
"#;
    let fixture = Capture::new(source);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "inclusive/full ranges should capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.MirTy.struct_"), "{lean}");
    compile_captured_lean_if_trusted_sources_present(&fixture.output.join("Captured.lean"));
}

/// Non-owned-data range index types (references, raw pointers, layout-less
/// primitive tuples, and `usize` ranges) must fail closed.
#[test]
fn profile_v2_refuses_non_owned_range_index_types() {
    for (name, source, needle) in [
        (
            "range-shared-ref",
            &b"pub fn selected<'a>(r: core::ops::Range<&'a u64>) -> u64 { *r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-to-shared-ref",
            &b"pub fn selected<'a>(r: core::ops::RangeTo<&'a u64>) -> u64 { *r.end }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-from-shared-ref",
            &b"pub fn selected<'a>(r: core::ops::RangeFrom<&'a u64>) -> u64 { *r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-mut-ref",
            &b"pub fn selected<'a>(r: core::ops::Range<&'a mut u64>) -> u64 { *r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-raw-ptr",
            &b"pub fn selected(r: core::ops::Range<*const u64>) -> *const u64 { r.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-option-ref",
            &b"pub fn selected<'a>(r: core::ops::Range<Option<&'a u64>>) -> bool { r.start.is_some() }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-overflow-pair-tuple",
            &b"pub fn selected(r: core::ops::Range<(u8, bool)>) -> u8 { r.start.0 }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-of-usize-range",
            &b"pub fn selected(r: core::ops::Range<core::ops::Range<usize>>) -> usize { r.start.start }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-of-usize-range-from",
            &b"pub fn selected(r: core::ops::Range<core::ops::RangeFrom<usize>>) -> usize { r.start.start }\n"[..],
            "unsupported range index type",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }
}

/// Interior-mutable or uninhabited range index types, open recursive back
/// edges inside synthetic range structs, `RangeInclusive`, local spoof
/// structs, and non-struct / heap-owning range `const` items must fail closed.
#[test]
fn profile_v2_refuses_uninhabited_recursive_spoofed_and_const_ranges() {
    for (name, source, needle) in [
        (
            "range-cell-not-freeze",
            &b"pub fn selected(r: core::ops::Range<core::cell::Cell<u64>>) -> u64 { r.start.get() }\n"[..],
            "unsupported type",
        ),
        (
            "range-infallible-uninhabited",
            &b"pub fn selected(r: core::ops::Range<core::convert::Infallible>) { match r.start {} }\n"[..],
            "uninhabited structs are unsupported",
        ),
        (
            "range-open-recursive-back-edge",
            &b"pub struct Node { pub next: Option<Box<Node>>, pub r: core::ops::Range<Box<Node>> }\n\
               pub fn selected(n: &Node) -> bool { n.next.is_some() }\n"[..],
            "recursive occurrence inside synthetic struct",
        ),
        (
            "range-inclusive-start-unmodeled-call",
            &b"pub fn selected(r: core::ops::RangeInclusive<u64>) -> u64 { *r.start() }\n"[..],
            "unsupported core/alloc call",
        ),
        (
            "range-inclusive-shared-ref-idx",
            &b"pub fn selected<'a>(r: core::ops::RangeInclusive<&'a u64>) -> core::ops::RangeInclusive<&'a u64> { r }\n"[..],
            "unsupported range index type",
        ),
        (
            "range-inclusive-infallible-uninhabited",
            &b"pub fn selected(r: core::ops::RangeInclusive<core::convert::Infallible>) -> core::ops::RangeInclusive<core::convert::Infallible> { r }\n"[..],
            "uninhabited structs are unsupported",
        ),
        (
            "local-spoof-range-u64",
            &b"pub mod core {\n\
                   pub mod ops {\n\
                       pub mod range {\n\
                           pub struct Range<T> { pub start: T, pub end: T }\n\
                       }\n\
                   }\n\
               }\n\
               pub fn selected(r: crate::core::ops::range::Range<u64>) -> u64 { r.start }\n"[..],
            "external crate shadowing",
        ),
    ] {
        let fixture = Capture::new(source);
        let out = fixture.selected_command().output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
    }

    // Crate-scope `const` items of `Range<usize>` (kept on `MirTy.range`) and
    // heap-owning `Range<Vec<u8>>` must remain refused.
    for (name, source, needle) in [
        (
            "const-range-usize",
            &b"const R: core::ops::Range<usize> = 0..1;\n\
               pub fn selected() -> usize { R.end }\n"[..],
            "unsupported constant type",
        ),
        (
            "const-range-vec",
            &b"const R: core::ops::Range<Vec<u8>> = Vec::new()..Vec::new();\n\
               pub fn selected() -> usize { R.start.len() }\n"[..],
            "unsupported constant type",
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
fn captures_be_ne_bytes_zeroed_size_of_val_str_as_bytes_ptr_cast_and_mut_opt_enum() {
    let src = br#"
#[derive(Clone, Copy)]
#[repr(u8)]
pub enum Order {
    Less = 0,
    Equal = 1,
    Greater = 2,
}

#[derive(Clone, Copy)]
pub struct Pair {
    pub a: u8,
    pub b: u32,
}

#[derive(Clone, Copy)]
pub struct UnitTag;

#[derive(Clone, Copy)]
pub enum ZstAdt {
    A(()),
}

pub fn int_bytes_roundtrip(x: u32, b: [u8; 4]) -> (u32, [u8; 4], [u8; 4], u32) {
    (
        u32::from_be_bytes(x.to_be_bytes()),
        x.to_be_bytes(),
        x.to_ne_bytes(),
        u32::from_ne_bytes(b),
    )
}

pub unsafe fn mem_zeroed_ops() -> (u32, Pair, *const u8) {
    unsafe {
        (
            core::mem::zeroed::<u32>(),
            core::mem::zeroed::<Pair>(),
            core::mem::zeroed::<*const u8>(),
        )
    }
}

pub fn size_of_val_and_str(s: &str, xs: &[u16], p: &Pair) -> (usize, usize, usize, usize) {
    (
        core::mem::size_of_val(s),
        core::mem::size_of_val(xs),
        core::mem::size_of_val(p),
        s.as_bytes().len(),
    )
}

pub fn ptr_cast_ops(p: *const [u16], q: *mut u32) -> (*const u8, *mut u8) {
    (p.cast::<u8>(), q.cast::<u8>())
}

pub fn mut_opt_enum_and_zst_copy(
    p: *mut Option<Order>,
    t: UnitTag,
    z: ZstAdt,
) -> (*mut Option<Order>, UnitTag, ZstAdt) {
    (p.cast::<Option<Order>>(), t, z)
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--select=int_bytes_roundtrip",
            "--select=mem_zeroed_ops",
            "--select=size_of_val_and_str",
            "--select=ptr_cast_ops",
            "--select=mut_opt_enum_and_zst_copy",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.intToBeBytes",
        "CoreCallOp.intFromBeBytes",
        "CoreCallOp.intToNeBytes",
        "CoreCallOp.intFromNeBytes",
        "CoreCallOp.memZeroed",
        "CoreCallOp.memSizeOfVal",
        "CoreCallOp.strAsBytes",
        "CoreCallOp.ptrCast",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

#[test]
fn refuses_unsupported_mem_zeroed_types() {
    for (name, source, expected_reason) in [
        (
            "zeroed-ref-tuple",
            "pub unsafe fn selected() -> (&'static u8, u16) { unsafe { core::mem::zeroed::<(&'static u8, u16)>() } }\n",
            "lacks v2 layout",
        ),
        (
            "zeroed-vec",
            "pub unsafe fn selected() -> Vec<u8> { unsafe { core::mem::zeroed::<Vec<u8>>() } }\n",
            "unsupported core::mem::zeroed type",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(expected_reason), "{name}: {failure}");
    }
}

/// Profile v3 Tree Borrows (`--experimental-tree-borrows`) captures
/// `<[T]>::{as_ptr, as_mut_ptr}`, `core::slice::from_raw_parts`, and
/// `core::slice::from_raw_parts_mut`, including verbatim `zerocopy`
/// first-customer patterns (`<&mut [u8] as SplitByteSlice>::split_at_unchecked`
/// and `util::copy_unchecked`), while default Profile v2 stays fail-closed on
/// mixed reference/raw-pointer bodies.
#[test]
fn captures_slice_as_ptr_and_from_raw_parts_under_tree_borrows_v3() {
    let src = br#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub unsafe fn zc_split_at_unchecked(s: &mut [u8], mid: usize) -> (&mut [u8], &mut [u8]) {
    let l_ptr = s.as_mut_ptr();
    let r_ptr = unsafe { l_ptr.add(mid) };
    let l_len = mid;
    let r_len = unsafe { s.len().unchecked_sub(mid) };
    unsafe {
        (
            core::slice::from_raw_parts_mut(l_ptr, l_len),
            core::slice::from_raw_parts_mut(r_ptr, r_len),
        )
    }
}

pub unsafe fn zc_copy_unchecked(src: &[u8], dst: &mut [u8]) {
    unsafe {
        core::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len());
    }
}

pub unsafe fn slice_roundtrip_pair(s: &[Pair]) -> &[Pair] {
    let p = s.as_ptr();
    unsafe { core::slice::from_raw_parts(p, s.len()) }
}

pub unsafe fn slice_roundtrip_zst(s: &[()]) -> &[()] {
    let p = s.as_ptr();
    unsafe { core::slice::from_raw_parts(p, s.len()) }
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--experimental-tree-borrows",
            "--select=zc_split_at_unchecked",
            "--select=zc_copy_unchecked",
            "--select=slice_roundtrip_pair",
            "--select=slice_roundtrip_zst",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 3, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.sliceAsPtr",
        "CoreCallOp.sliceAsMutPtr",
        "CoreCallOp.sliceFromRawParts",
        "CoreCallOp.sliceFromRawPartsMut",
        "CoreCallOp.ptrCopyNonoverlapping",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Default Profile v2 without `--experimental-tree-borrows` still refuses
    // mixed reference + raw-pointer bodies.
    let v2_cap = Capture::new(src);
    let v2_out = v2_cap.command().arg("--select=zc_split_at_unchecked").output().unwrap();
    assert_eq!(v2_out.status.code(), Some(1), "{v2_out:?}");
    let failure = status(&v2_out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("mixes reference and raw-pointer locals"), "{failure}");
}

/// Unsupported slice element types (heap handles or references) must fail
/// closed even under `--experimental-tree-borrows`.
#[test]
fn refuses_unsupported_slice_raw_parts_element_types_in_v3() {
    for (name, source) in [
        ("as-ptr-vec-elem", "pub fn selected(s: &[Vec<u8>]) -> *const Vec<u8> { s.as_ptr() }\n"),
        (
            "from-raw-parts-ref-elem",
            "pub unsafe fn selected<'a>(p: *const &'a u8, n: usize) -> &'a [&'a u8] { unsafe { core::slice::from_raw_parts(p, n) } }\n",
        ),
    ] {
        let cap = Capture::new(source.as_bytes());
        let out = cap
            .command()
            .args(["--experimental-tree-borrows", "--select=selected"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let failure = status(&out);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
    }
}

/// Verbatim `zerocopy` mixed reference + raw-pointer targets
/// (`<&mut [u8] as SplitByteSlice>::split_at_unchecked` and
/// `util::copy_unchecked` with `#[inline(always)]` + `debug_assert!`) and
/// mixed pointer-arithmetic bodies (`byte_add` / `offset`) capture cleanly
/// under `--experimental-tree-borrows --panic=abort`, while mixing `Vec`/`Box`
/// heap handles with raw pointers stays fail-closed even in Profile v3.
#[test]
fn captures_verbatim_zerocopy_mixed_ref_raw_ptr_patterns_in_v3() {
    let src = br#"
pub unsafe trait SplitByteSlice: Sized {
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self);
}

unsafe impl SplitByteSlice for &mut [u8] {
    #[inline]
    unsafe fn split_at_unchecked(self, mid: usize) -> (Self, Self) {
        use core::slice::from_raw_parts_mut;
        let l_ptr = self.as_mut_ptr();
        let r_ptr = unsafe { l_ptr.add(mid) };
        let l_len = mid;
        let r_len = unsafe { self.len().unchecked_sub(mid) };
        unsafe {
            (
                from_raw_parts_mut(l_ptr, l_len),
                from_raw_parts_mut(r_ptr, r_len),
            )
        }
    }
}

#[allow(dead_code)]
#[inline(always)]
pub(crate) unsafe fn copy_unchecked(src: &[u8], dst: &mut [u8]) {
    debug_assert!(src.len() <= dst.len());
    unsafe {
        core::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len());
    }
}

pub unsafe fn mixed_ptr_byte_add_and_offset(s: &mut [u8], mid: usize) -> &mut [u8] {
    let p = s.as_mut_ptr();
    let q = unsafe { p.byte_add(mid) };
    let r = unsafe { q.offset(0) };
    unsafe { core::slice::from_raw_parts_mut(r, s.len().unchecked_sub(mid)) }
}
"#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--experimental-tree-borrows",
            "--panic=abort",
            "--select=<&mut [u8] as SplitByteSlice>::split_at_unchecked",
            "--select=copy_unchecked",
            "--select=mixed_ptr_byte_add_and_offset",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 3, "{manifest}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    for needle in [
        "CoreCallOp.sliceAsPtr",
        "CoreCallOp.sliceAsMutPtr",
        "CoreCallOp.sliceFromRawPartsMut",
        "CoreCallOp.ptrAdd",
        "CoreCallOp.ptrByteAdd",
        "CoreCallOp.ptrOffset",
        "CoreCallOp.ptrCopyNonoverlapping",
        "CoreCallOp.panicAbort",
    ] {
        assert!(lean.contains(needle), "missing {needle} in:\n{lean}");
    }
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Profile v3 Tree Borrows must still refuse mixing `Vec`/`Box` heap
    // handles with non-fake raw-pointer locals.
    for (name, bad_src) in [
        (
            "vec-plus-raw-ptr",
            "pub fn selected(v: Vec<u8>, p: *const u8) -> (usize, *const u8) { (v.len(), p) }\n",
        ),
        (
            "box-plus-raw-ptr",
            "pub fn selected(b: Box<u8>, p: *const u8) -> (u8, *const u8) { (*b, p) }\n",
        ),
    ] {
        let bad_cap = Capture::new(bad_src.as_bytes());
        let bad_out = bad_cap
            .command()
            .args([
                "--experimental-tree-borrows",
                "--panic=abort",
                "--select=selected",
            ])
            .output()
            .unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let failure = status(&bad_out);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("mixes Vec/Box heap-handle and raw-pointer locals"),
            "{name}: {failure}"
        );
    }
}

#[test]
fn profile_v2_captures_subslice_projections() {
    let src = br#"
        pub fn slice_mid_len(s: &[u8]) -> usize {
            match s {
                [_, m @ .., _] => m.len(),
                _ => 0,
            }
        }

        pub fn slice_mut_subslice(s: &mut [u8]) -> usize {
            match s {
                [_, m @ .., _] => {
                    if !m.is_empty() {
                        m[0] = 7;
                    }
                    m.len()
                }
                _ => 0,
            }
        }

        pub fn slice_nested_subslice(s: &[u8]) -> &[u8] {
            match s {
                [_, mid @ .., _] => match mid {
                    [_, inner @ ..] => inner,
                    _ => &[],
                },
                _ => &[],
            }
        }

        pub fn array_subslice_val(a: [u8; 5]) -> [u8; 3] {
            let [_, mid @ .., _] = a;
            mid
        }

        pub fn array_subslice_ref(a: &[u8; 5]) -> &[u8; 3] {
            let [_, mid @ .., _] = a;
            mid
        }

        pub fn array_subslice_mut(a: &mut [u8; 5]) -> &mut [u8; 3] {
            let [_, mid @ .., _] = a;
            mid
        }

        pub fn array_empty_subslice(a: &[u8; 3]) -> &[u8; 0] {
            let [_, _, _, rest @ ..] = a;
            rest
        }
    "#;
    let cap = Capture::new(src);
    let out = cap
        .command()
        .args([
            "--panic=abort",
            "--select=slice_mid_len",
            "--select=slice_mut_subslice",
            "--select=slice_nested_subslice",
            "--select=array_subslice_val",
            "--select=array_subslice_ref",
            "--select=array_subslice_mut",
            "--select=array_empty_subslice",
        ])
        .output()
        .unwrap();
    assert!(out.status.success(), "capture failed:\n{}\n{}", stdout(&out), stderr(&out));
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let cap_json = std::fs::read_to_string(cap.output.join("capture.json")).unwrap();
    assert!(cap_json.contains("\"kind\": \"subslice\""), "{cap_json}");
    let lean_path = cap.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean.contains("Trusted.MirAst.ProjectionElem.subslice"), "{lean}");
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

/// Slice patterns on a slice reference (`match chunk { [a, b, c] => .. }`)
/// lower to `ConstantIndex` projections after an unsized slice `Deref`,
/// including `from_end` indices (`[first, .., last]`), in plain functions and
/// closures. (`match *chunk` additionally emits `PlaceMention(*chunk)` of the
/// unsized slice; see `captures_place_mention_of_slice_deref`.)
#[test]
fn captures_constant_index_after_slice_deref() {
    let source = b"\
        pub fn triple(chunk: &[u8]) -> (u16, u8) {\n\
            match chunk {\n\
                [dist_low, dist_high, lc] => (u16::from_le_bytes([*dist_low, *dist_high]), *lc),\n\
                _ => (0, 0),\n\
            }\n\
        }\n\
        pub fn ends(s: &[u32]) -> u32 {\n\
            match s {\n\
                [first, .., last] => *first ^ *last,\n\
                _ => 0,\n\
            }\n\
        }\n\
        pub fn via_closure(chunk: &[u8]) -> u8 {\n\
            let f = |c: &[u8]| match c {\n\
                [a, b, _] => *a ^ *b,\n\
                _ => 0,\n\
            };\n\
            f(chunk)\n\
        }\n";
    let fixture = Capture::new(source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let lean_path = fixture.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(lean.contains("ProjectionElem.constantIndex"), "{lean}");
    compile_captured_lean_if_trusted_sources_present(&lean_path);
}

/// `match *chunk { [a, b, c] => .. }` and `let _ = *s;` emit
/// `PlaceMention(*s)` of the unsized slice or `str` behind `s`. `eval_place`
/// reads only `s`, so capture admits the mention, and Lean's
/// `placeMentionCheckV2` reads only `s`, in plain functions and closures,
/// under Profile v2 and under `--experimental-tree-borrows`.
#[test]
fn captures_place_mention_of_slice_deref() {
    let source = b"\
        pub fn triple(chunk: &[u8]) -> (u16, u8) {\n\
            match *chunk {\n\
                [dist_low, dist_high, lc] => (u16::from_le_bytes([dist_low, dist_high]), lc),\n\
                _ => (0, 0),\n\
            }\n\
        }\n\
        pub fn via_closure(chunk: &[u8]) -> u8 {\n\
            let f = |c: &[u8]| match *c {\n\
                [a, b, _] => a ^ b,\n\
                _ => 0,\n\
            };\n\
            f(chunk)\n\
        }\n\
        pub fn last_or_zero(s: &[u8]) -> u8 {\n\
            match *s {\n\
                [.., last] => last,\n\
                [] => 0,\n\
            }\n\
        }\n\
        pub fn mention_mut(s: &mut [u32]) -> usize {\n\
            let _ = *s;\n\
            s.len()\n\
        }\n\
        pub fn mention_str(s: &str) -> usize {\n\
            let _ = *s;\n\
            0\n\
        }\n";
    for tree_borrows in [false, true] {
        let fixture = Capture::new(source);
        let mut cmd = fixture.command();
        cmd.arg("--scope=crate");
        if tree_borrows {
            cmd.arg("--experimental-tree-borrows");
        }
        let output = cmd.output().unwrap();
        assert_eq!(output.status.code(), Some(0), "tree_borrows={tree_borrows}: {output:?}");
        let lean_path = fixture.output.join("Captured.lean");
        let lean = std::fs::read_to_string(&lean_path).unwrap();
        assert!(lean.contains("StatementKind.placeMention"), "{lean}");
        assert!(lean.contains("ProjectionElem.constantIndex"), "{lean}");
        compile_captured_lean_if_trusted_sources_present(&lean_path);
    }
}
