// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri (`-Zmiri-tree-borrows`) + Lean `decide +kernel` Profile v3 Tree
//! Borrows differential probes for slice iteration through the sysroot `core`
//! bodies that capture extracts (`<[T]>::{iter, iter_mut}`,
//! `<&[T] as IntoIterator>::into_iter`, `core::slice::{Iter, IterMut}::new`,
//! and their `Iterator::next`), monomorphized from the distributed
//! `Runtime(Optimized)` MIR with their `IS_ZST` and `UbChecks` branches
//! folded:
//!
//! 1. The length histogram loop of `zlib-rs`'s
//!    `inflate::inftrees::inflate_table` (`for &len in lens`, with
//!    `usize::from` spelled as an `as` cast), returning the histogram.
//! 2. An Adler-style running sum over `buf.iter()`, on a non-empty slice and
//!    on an empty slice with a dangling pointer.
//! 3. `iter_mut` and `for b in &mut *buf` writes followed by reads.
//! 4. Deliberate undefined behavior reached through a captured iterator:
//!    reading uninitialized bytes, and writing through an `iter_mut` over a
//!    slice forged from a shared reference (Tree Borrows).
//!
//! Slices are kept to two elements: `decide +kernel` evaluates every step of
//! the captured loop, including the iterator bodies, in the kernel.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LegOutcome,
        ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case, observed_to_leg, ptr_arg,
    render_lean_query_literal, slice_arg, width_str,
};

/// The Tree Borrows step loop of `slice_raw_parts_tb_probes`, with enough
/// fuel for the iterator loops below.
const BATCH_TB_LEAN_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgTb :
    Nat → Program → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepTbWith p { bodyMeta := [] } 0 s with
    | .step s' => execProgTb n p s'
    | other => some other

private noncomputable def runCaseTb (p : Program) (q : Query) :
    Option (StepResult StateTb TerminalOut) :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error k => some (.fault k)
  | .ok s0 => execProgTb 768 p s0

private noncomputable def isScalarTb (w : IntWidth) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isUbTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false
";

const SLICE_ITER_TB_DEFS: &str = r#"
pub fn length_histogram(lens: &[u16]) -> u32 {
    let mut count = [0u16; 4];
    for &len in lens {
        if len > 0 {
            count[len as usize] += 1;
        }
    }
    (count[1] as u32) | ((count[2] as u32) << 8) | ((count[3] as u32) << 16)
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

pub fn bump_then_read(buf: &mut [u8]) -> u8 {
    for b in buf.iter_mut() {
        *b = b.wrapping_add(1);
    }
    buf[0].wrapping_add(buf[buf.len() - 1])
}

pub fn bump_into_iter_then_read(buf: &mut [u8]) -> u8 {
    for b in &mut *buf {
        *b = b.wrapping_add(2);
    }
    buf[0].wrapping_add(buf[buf.len() - 1])
}

pub unsafe fn iter_uninit_ub(p: *const u8) -> u32 {
    let s = unsafe { core::slice::from_raw_parts(p, 2) };
    adler_like(s)
}

pub unsafe fn iter_mut_through_shared_ub(s: &[u8]) -> u8 {
    let m = unsafe { core::slice::from_raw_parts_mut(s.as_ptr() as *mut u8, s.len()) };
    for b in m.iter_mut() {
        *b = 1;
    }
    s[0]
}
"#;

const SLICE_ITER_TB_MIRI_WRAPPERS: &str = r#"
pub fn miri_histogram() -> u32 {
    let lens = core::hint::black_box([3u16, 1]);
    length_histogram(&lens)
}

pub fn miri_adler_nonempty() -> u32 {
    let buf = core::hint::black_box([1u8, 2]);
    adler_like(&buf)
}

pub fn miri_adler_empty() -> u32 {
    let buf: [u8; 0] = [];
    adler_like(core::hint::black_box(&buf))
}

pub fn miri_bump_iter_mut() -> u8 {
    let mut buf = core::hint::black_box([10u8, 20]);
    bump_then_read(&mut buf)
}

pub fn miri_bump_into_iter() -> u8 {
    let mut buf = core::hint::black_box([10u8, 20]);
    bump_into_iter_then_read(&mut buf)
}

pub fn miri_iter_uninit_ub() -> u32 {
    let u = core::mem::MaybeUninit::<[u8; 2]>::uninit();
    unsafe { iter_uninit_ub(core::hint::black_box(u.as_ptr() as *const u8)) }
}

pub fn miri_iter_mut_through_shared_ub() -> u8 {
    let buf = core::hint::black_box([10u8, 20]);
    unsafe { iter_mut_through_shared_ub(&buf) }
}
"#;

fn alloc_bytes(
    id: u64,
    align_log2: u32,
    mutability: LeanMutability,
    data: &[u8],
) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2,
        mutability,
        bytes: le_bytes_with_prov(data, None),
        live: true,
    }
}

fn u16_alloc(id: u64, data: &[u16]) -> LeanAllocation {
    let bytes: Vec<u8> = data.iter().flat_map(|v| v.to_le_bytes()).collect();
    alloc_bytes(id, 1, LeanMutability::Shared, &bytes)
}

fn adler(buf: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for &x in buf {
        a = a.wrapping_add(u32::from(x));
        b = b.wrapping_add(a);
    }
    (b << 16) | a
}

#[test]
fn slice_iter_tb_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-slice-iter-tb-")
        .tempdir()
        .expect("create slice_iter_tb differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("slice_iter_tb_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("slice_iter_tb_v3.rs");
    fs::write(&src_path, SLICE_ITER_TB_DEFS).expect("write slice_iter_tb_v3.rs");
    let selected = [
        "length_histogram",
        "adler_like",
        "bump_then_read",
        "bump_into_iter_then_read",
        "iter_uninit_ub",
        "iter_mut_through_shared_ub",
    ];
    let compiled =
        env.capture_and_compile_v3_tb(&cap_dir, "slice_iter_tb_v3", &src_path, &selected);

    // The iterator calls are calls of captured sysroot `core` bodies, not
    // `CoreCallOp`s.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let identities: Vec<&str> = cap_doc["program"]["bodies"]
        .as_array()
        .expect("program.bodies")
        .iter()
        .filter_map(|body| body["identity"].as_str())
        .collect();
    for needle in [
        "rust-path-v1::core::slice::<impl [u8]>::iter",
        "rust-path-v1::core::slice::<impl [u8]>::iter_mut",
        "rust-path-v1::core::slice::iter::Iter::<'_, u8>::new",
        "rust-path-v1::core::slice::iter::IterMut::<'_, u8>::new",
        "rust-path-v1::<core::slice::iter::Iter<'_, u8> as core::iter::traits::iterator::Iterator>::next",
        "rust-path-v1::<core::slice::iter::Iter<'_, u16> as core::iter::traits::iterator::Iterator>::next",
        "rust-path-v1::<core::slice::iter::IterMut<'_, u8> as core::iter::traits::iterator::Iterator>::next",
    ] {
        assert!(identities.contains(&needle), "missing body {needle} in {identities:#?}");
    }

    #[derive(Clone, Copy)]
    enum ProbeKind {
        OkU8(u8),
        OkU32(u32),
        Ub,
    }

    let probes: Vec<(&str, &str, LeanQuery, ProbeKind)> = vec![
        (
            "histogram",
            "length_histogram",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 2)],
                caller_mem: vec![u16_alloc(2, &[3, 1])],
            },
            ProbeKind::OkU32(1 | (1 << 16)),
        ),
        (
            "adler_nonempty",
            "adler_like",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 2)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Shared, &[1, 2])],
            },
            ProbeKind::OkU32(adler(&[1, 2])),
        ),
        (
            "adler_empty",
            "adler_like",
            LeanQuery { args: vec![slice_arg(None, 1, 0)], caller_mem: vec![] },
            ProbeKind::OkU32(adler(&[])),
        ),
        (
            "bump_iter_mut",
            "bump_then_read",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 2)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20])],
            },
            ProbeKind::OkU8(11 + 21),
        ),
        (
            "bump_into_iter",
            "bump_into_iter_then_read",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 2)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20])],
            },
            ProbeKind::OkU8(12 + 22),
        ),
        (
            "iter_uninit_ub",
            "iter_uninit_ub",
            LeanQuery {
                args: vec![ptr_arg(Some(2), 0)],
                caller_mem: vec![LeanAllocation {
                    alloc_id: 2,
                    align_log2: 0,
                    mutability: LeanMutability::Shared,
                    bytes: vec![LeanAllocByte::Uninit; 2],
                    live: true,
                }],
            },
            ProbeKind::Ub,
        ),
        (
            "iter_mut_through_shared_ub",
            "iter_mut_through_shared_ub",
            LeanQuery {
                args: vec![slice_arg(Some(2), 0, 2)],
                caller_mem: vec![alloc_bytes(2, 0, LeanMutability::Mut, &[10, 20])],
            },
            ProbeKind::Ub,
        ),
    ];

    let mut batch_lean = format!("{BATCH_TB_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::OkU8(bits) => format!(
                "isScalarTb {} {} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I8).0,
                bits
            ),
            ProbeKind::OkU32(bits) => format!(
                "isScalarTb {} {} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0,
                bits
            ),
            ProbeKind::Ub => format!("isUbTb (runCaseTb prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "SliceIterTbMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("slice_iter_tb_miri.rs");
    fs::write(&miri_src_path, format!("{SLICE_ITER_TB_DEFS}\n{SLICE_ITER_TB_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::OkU8(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
                ),
                ProbeKind::OkU32(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for slice_iter_tb probes");

    for (id, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::OkU8(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::OkU32(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_tb_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let mirror_leg = LegOutcome::Unsupported("mir_eval_profile_v3_tb_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert_eq!(
            v.disposition,
            ThreeWayDisposition::MirrorLag,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
