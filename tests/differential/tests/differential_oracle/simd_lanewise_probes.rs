// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for the lane-wise
//! `core::intrinsics::simd` intrinsics `simd_add` through `simd_ge`
//! (`Trusted.MirSemantics.execSimdLanewiseV2`) on `Simd<u32, 4>` and
//! `Simd<i32, 4>`:
//!
//! 1. Wrapping `simd_{add, sub, mul}`, truncating signed `simd_{div, rem}`,
//!    arithmetic signed `simd_shr`, logical `simd_shl`, and bitwise
//!    `simd_{and, or, xor}` agree lane-for-lane with live Miri.
//! 2. Comparisons return `!0` / `0` mask lanes in both signed (portable SIMD
//!    `Mask`) and unsigned mask vectors, and compare signed lanes as signed
//!    and unsigned lanes as unsigned.
//! 3. A zero divisor lane, signed `i32::MIN / -1` and `i32::MIN % -1`, and a
//!    shift amount of at least 32 or below 0 in any lane are UB in both.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanScalarVal, LeanVal, LegOutcome, ThreeWayDisposition,
        classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal,
};

// `core::intrinsics::simd` requires `#![feature(core_intrinsics)]`, which
// capture refuses on normal crates, so each probe runs a hand-written
// Profile v2 body: `simd_<op>` on two vector arguments, `Simd::to_array` on
// the result, and a return of one lane.
const SIMD_LANEWISE_ENTRIES_PRELUDE: &str = r#"
import Trusted.MirAst
import Trusted.MirModel

open Trusted.MirAst

private def slTy (signed : Bool) : MirTy := .simd (.int .i32 signed) 4 4

private def slLaneBody (op : CoreCallOp) (opTy dstTy laneTy : MirTy)
    (lane : Nat) (identity : String) : Body := {
  argumentCount := 2
  locals := [laneTy, opTy, opTy, dstTy, .array laneTy 4]
  isUnsafe := true
  identity := identity
  basicBlocks := [
    { statements := []
      terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨3, []⟩
        (some 1) .unreachable
      cleanup := false },
    { statements := []
      terminator := .coreCall (.simdToArray dstTy) [.move ⟨3, []⟩] ⟨4, []⟩
        (some 2) .unreachable
      cleanup := false },
    { statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨4, [.constantIndex lane 4 false]⟩))
      ]
      terminator := .return_
      cleanup := false }
  ]
}
"#;

const SIMD_LANEWISE_MIRI_PRELUDE: &str = r#"
#![feature(core_intrinsics, portable_simd)]
#![allow(internal_features)]

use core::intrinsics::simd::*;
use core::simd::Simd;

type U32x4 = Simd<u32, 4>;
type I32x4 = Simd<i32, 4>;
"#;

/// A predicate over `runCase`'s result that matches a returned `i32`/`u32`
/// lane, unlike the preamble's unsigned-only `isScalar`.
const IS_LANE_LEAN: &str = r#"
private noncomputable def isLane (s : Bool) (bits : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv =>
      IntWidth.beq sv.width .i32 && sv.signed == s &&
        (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false
"#;

#[derive(Clone, Copy)]
enum Expect {
    /// The returned lane's 32-bit two's-complement pattern.
    Lane(u32),
    Ub,
}

#[derive(Clone, Copy)]
struct SimdProbe {
    id: &'static str,
    /// Intrinsic suffix: `core::intrinsics::simd::simd_<op>`.
    op: &'static str,
    /// Signedness of the operand lanes.
    signed: bool,
    /// Signedness of the result lanes (a comparison's mask vector).
    result_signed: bool,
    lhs: [i64; 4],
    rhs: [i64; 4],
    lane: usize,
    expect: Expect,
}

const fn arith(
    id: &'static str,
    op: &'static str,
    signed: bool,
    lhs: [i64; 4],
    rhs: [i64; 4],
    lane: usize,
    expect: Expect,
) -> SimdProbe {
    SimdProbe { id, op, signed, result_signed: signed, lhs, rhs, lane, expect }
}

const fn cmp(
    id: &'static str,
    op: &'static str,
    signed: bool,
    result_signed: bool,
    lhs: [i64; 4],
    rhs: [i64; 4],
    lane: usize,
    expect: Expect,
) -> SimdProbe {
    SimdProbe { id, op, signed, result_signed, lhs, rhs, lane, expect }
}

const U32_MAX: i64 = u32::MAX as i64;
const I32_MIN: i64 = i32::MIN as i64;
const CMP_L: [i64; 4] = [U32_MAX, 1, 2, 3];
const CMP_R: [i64; 4] = [1, 1, 3, 2];

const PROBES: [SimdProbe; 27] = [
    arith("add_wrap_u32", "add", false, [U32_MAX, 1, 2, 3], [1; 4], 0, Expect::Lane(0)),
    arith("add_u32_lane3", "add", false, [U32_MAX, 1, 2, 3], [1; 4], 3, Expect::Lane(4)),
    arith("sub_wrap_u32", "sub", false, [0, 5, 6, 7], [1; 4], 0, Expect::Lane(u32::MAX)),
    arith("mul_wrap_u32", "mul", false, [0x8000_0000, 3, 0, 1], [2, 3, 9, 1], 0, Expect::Lane(0)),
    arith(
        "div_trunc_i32",
        "div",
        true,
        [-7, 7, 9, 100],
        [2, -2, 3, 10],
        1,
        Expect::Lane(-3i32 as u32),
    ),
    arith(
        "rem_sign_i32",
        "rem",
        true,
        [-7, 7, 9, 100],
        [2, -2, 3, 7],
        0,
        Expect::Lane(-1i32 as u32),
    ),
    arith("div_zero_ub_u32", "div", false, [1, 2, 3, 4], [1, 1, 0, 1], 0, Expect::Ub),
    arith("rem_zero_ub_u32", "rem", false, [1, 2, 3, 4], [1, 0, 1, 1], 0, Expect::Ub),
    arith("div_min_neg1_ub_i32", "div", true, [0, 0, 0, I32_MIN], [1, 1, 1, -1], 0, Expect::Ub),
    arith("rem_min_neg1_ub_i32", "rem", true, [I32_MIN, 0, 0, 0], [-1, 1, 1, 1], 1, Expect::Ub),
    arith("shl_u32", "shl", false, [1, 1, 3, U32_MAX], [31, 0, 2, 4], 3, Expect::Lane(0xFFFF_FFF0)),
    arith("shl_by_32_ub_u32", "shl", false, [1; 4], [0, 1, 32, 1], 0, Expect::Ub),
    arith(
        "shr_arith_i32",
        "shr",
        true,
        [-8, 8, I32_MIN, 1],
        [1, 1, 31, 0],
        0,
        Expect::Lane(-4i32 as u32),
    ),
    arith(
        "shr_min_i32",
        "shr",
        true,
        [-8, 8, I32_MIN, 1],
        [1, 1, 31, 0],
        2,
        Expect::Lane(u32::MAX),
    ),
    arith(
        "shr_logical_u32",
        "shr",
        false,
        [0xFFFF_FFF8, 8, 0x8000_0000, 1],
        [1, 1, 31, 0],
        0,
        Expect::Lane(0x7FFF_FFFC),
    ),
    arith("shr_neg_ub_i32", "shr", true, [1; 4], [0, -1, 1, 1], 0, Expect::Ub),
    arith("and_u32", "and", false, [0xF0, 0xFF, 0, 1], [0x3C, 0x0F, 7, 1], 0, Expect::Lane(0x30)),
    arith("or_u32", "or", false, [0xF0, 0xFF, 0, 1], [0x3C, 0x0F, 7, 1], 0, Expect::Lane(0xFC)),
    arith("xor_u32", "xor", false, [0xF0, 0xFF, 0, 1], [0x3C, 0x0F, 7, 1], 0, Expect::Lane(0xCC)),
    cmp("eq_true_i32_mask", "eq", false, true, CMP_L, CMP_R, 1, Expect::Lane(u32::MAX)),
    cmp("eq_false_i32_mask", "eq", false, true, CMP_L, CMP_R, 0, Expect::Lane(0)),
    cmp("ne_i32_mask", "ne", false, true, CMP_L, CMP_R, 0, Expect::Lane(u32::MAX)),
    cmp("lt_unsigned_lanes", "lt", false, true, CMP_L, CMP_R, 0, Expect::Lane(0)),
    cmp("lt_signed_lanes", "lt", true, true, [-1, 1, 2, 3], CMP_R, 0, Expect::Lane(u32::MAX)),
    cmp("gt_u32_mask", "gt", false, false, CMP_L, CMP_R, 0, Expect::Lane(u32::MAX)),
    cmp("le_u32_mask", "le", false, false, CMP_L, CMP_R, 2, Expect::Lane(u32::MAX)),
    cmp("ge_u32_mask", "ge", false, false, CMP_L, CMP_R, 2, Expect::Lane(0)),
];

fn lean_ctor(op: &str) -> String {
    let mut chars = op.chars();
    let head = chars.next().expect("nonempty op").to_ascii_uppercase();
    format!("simd{head}{}", chars.as_str())
}

fn lane_bits(v: i64) -> u32 {
    // Truncate to the lane's 32-bit two's-complement pattern.
    v as u32
}

fn lean_vec(signed: bool, lanes: [i64; 4]) -> LeanVal {
    LeanVal::Array(
        lanes
            .iter()
            .map(|&v| {
                LeanVal::Scalar(LeanScalarVal {
                    width: LeanIntWidth::I32,
                    signed,
                    bits: u128::from(lane_bits(v)),
                })
            })
            .collect(),
    )
}

fn render_entries() -> String {
    let mut src = String::from(SIMD_LANEWISE_ENTRIES_PRELUDE);
    src.push_str(
        "\nprivate def simdLanewiseProgramBase : Program := {\n  scope := .unit\n  \
         pointerWidthBits := 64\n  mirProfileVersion := 2\n  bodies := [\n",
    );
    for (i, p) in PROBES.iter().enumerate() {
        let sep = if i + 1 == PROBES.len() { "" } else { "," };
        src.push_str(&format!(
            "    slLaneBody (.{} (slTy {})) (slTy {}) (slTy {}) (.int .i32 {}) {} \
             \"rust-path-v1::{}\"{sep}\n",
            lean_ctor(p.op),
            p.signed,
            p.signed,
            p.result_signed,
            p.result_signed,
            p.lane,
            p.id,
        ));
    }
    src.push_str("  ]\n}\n\n");
    for (i, p) in PROBES.iter().enumerate() {
        src.push_str(&format!(
            "def prog_{} : Program := {{ simdLanewiseProgramBase with entryDefId := {i} }}\n",
            p.id
        ));
    }
    src
}

fn rust_lanes(signed: bool, lanes: [i64; 4]) -> String {
    let rendered: Vec<String> = lanes
        .iter()
        .map(|&v| if signed { format!("{}", lane_bits(v) as i32) } else { format!("{v}") })
        .collect();
    rendered.join(", ")
}

fn render_miri_source() -> String {
    let mut src = String::from(SIMD_LANEWISE_MIRI_PRELUDE);
    for p in &PROBES {
        let vec_ty = if p.signed { "I32x4" } else { "U32x4" };
        let (res_ty, ret_ty) = if p.result_signed { ("I32x4", "i32") } else { ("U32x4", "u32") };
        src.push_str(&format!(
            "\npub fn miri_{id}() -> {ret_ty} {{\n    \
             let a = {vec_ty}::from_array(core::hint::black_box([{lhs}]));\n    \
             let b = {vec_ty}::from_array(core::hint::black_box([{rhs}]));\n    \
             let r: {res_ty} = unsafe {{ simd_{op}(a, b) }};\n    \
             r.to_array()[{lane}]\n}}\n",
            id = p.id,
            lhs = rust_lanes(p.signed, p.lhs),
            rhs = rust_lanes(p.signed, p.rhs),
            op = p.op,
            lane = p.lane,
        ));
    }
    src
}

fn result_value(p: &SimdProbe, bits: u32) -> MirValue {
    let int_kind = if p.result_signed { IntKind::I32 } else { IntKind::U32 };
    MirValue::Int { int_kind, bits: u128::from(bits) }
}

#[test]
fn simd_lanewise_rendered_fixtures_cover_all_sixteen_intrinsics() {
    let ops: std::collections::BTreeSet<&str> = PROBES.iter().map(|p| p.op).collect();
    let expected = [
        "add", "and", "div", "eq", "ge", "gt", "le", "lt", "mul", "ne", "or", "rem", "shl", "shr",
        "sub", "xor",
    ];
    for op in expected {
        assert!(ops.contains(op), "missing simd_{op} probe");
    }
    let ids: std::collections::BTreeSet<&str> = PROBES.iter().map(|p| p.id).collect();
    assert_eq!(ids.len(), PROBES.len(), "duplicate probe ids");
    let entries = render_entries();
    assert!(entries.contains("slLaneBody (.simdDiv (slTy true))"), "{entries}");
    let miri = render_miri_source();
    assert!(miri.contains("simd_shr(a, b)"), "{miri}");
    assert!(miri.contains("[-2147483648, 0, 0, 0]"), "{miri}");
}

#[test]
fn simd_lanewise_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-simd-lanewise-")
        .tempdir()
        .expect("create simd_lanewise differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let lean_dir = work_dir.join("simd_lanewise_lean");
    let olean_dir = lean_dir.join("olean");
    fs::create_dir_all(&olean_dir).expect("create olean dir");

    let entries_lean = lean_dir.join("Entries.lean");
    fs::write(&entries_lean, render_entries()).expect("write Entries.lean");
    let lean_path = env.lean_session.lean_path_with(Some(&olean_dir)).expect("build LEAN_PATH");
    env.compile_lean_to_olean(
        &lean_dir,
        &lean_dir,
        &lean_path,
        &entries_lean,
        &olean_dir.join("Entries.olean"),
    );

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n{IS_LANE_LEAN}\n");
    for p in &PROBES {
        let query = LeanQuery {
            args: vec![lean_vec(p.signed, p.lhs), lean_vec(p.signed, p.rhs)],
            caller_mem: vec![],
        };
        let q_lit = render_lean_query_literal(&query);
        let check = match p.expect {
            Expect::Lane(bits) => {
                format!("isLane {} {bits} (runCase prog_{} {q_lit})", p.result_signed, p.id)
            }
            Expect::Ub => format!("isUb (runCase prog_{} {q_lit})", p.id),
        };
        batch_lean
            .push_str(&format!("theorem case_{} : {check} = true := by decide +kernel\n", p.id));
    }
    env.check_lean_file(&lean_dir, &lean_path, "SimdLanewiseMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("simd_lanewise_miri.rs");
    fs::write(&miri_src_path, render_miri_source()).expect("write Miri source");
    let miri_cases: Vec<_> = PROBES
        .iter()
        .map(|p| {
            let miri_fn = format!("miri_{}", p.id);
            let (exp, ret) = match p.expect {
                Expect::Lane(bits) => (Expectation::Pass, Some(result_value(p, bits))),
                Expect::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(p.id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for simd_lanewise probes");

    for p in &PROBES {
        let lean_leg = match p.expect {
            Expect::Lane(bits) => LegOutcome::Ok(canonical_mir_value(&result_value(p, bits))),
            Expect::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[p.id]);
        // `tools/anneal-mir-eval` does not evaluate SIMD intrinsics yet, so
        // the optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_simd_lanewise_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}",
            p.id
        );
        assert_eq!(
            v.disposition,
            ThreeWayDisposition::MirrorLag,
            "{}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}",
            p.id
        );
    }
}
