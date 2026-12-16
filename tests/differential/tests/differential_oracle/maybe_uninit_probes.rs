// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for pointer-free
//! `core::mem::MaybeUninit<T>` (pointer-free `Freeze` payloads) and its ten
//! `CoreCallOp::MaybeUninit*` operations:
//!
//! 1. Positive Profile v2 probes: `new` + `assume_init`, `uninit` + `write` +
//!    `assume_init`, `zeroed::<u32>` + `assume_init`, `assume_init_ref`,
//!    `assume_init_read` + `assume_init_mut`, a `[u8; 4] <->
//!    [MaybeUninit<u8>; 4]` transmute round trip, and
//!    `size_of::<Option<MaybeUninit<NonZero<u64>>>>() == 16` (unions have no
//!    niche).
//! 2. Deliberate-UB Profile v2 probes, where both live Miri and Lean reject
//!    execution as undefined behavior (`.fault .undefined`): `assume_init` on
//!    `uninit()`, on a zeroed `NonZero<u32>`, and on a `MaybeUninit<bool>`
//!    holding the byte `2`.
//! 3. A Profile v3 Tree Borrows probe writing through `as_mut_ptr` before
//!    `assume_init` (Profile v2 refuses bodies mixing references and raw
//!    pointers).
//! 4. Direct kernel-checked `execCoreCallOp` theorems for `maybeUninitUninit`,
//!    `maybeUninitNew`, `maybeUninitZeroed`, and `maybeUninitAssumeInit`.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

/// Profile v2 definitions shared by the captured crate and the live Miri
/// crate.
const MAYBE_UNINIT_DEFS: &str = r#"
use core::mem::MaybeUninit;
use core::num::NonZero;

pub fn mu_new_assume_init(x: u8) -> u8 {
    let m = MaybeUninit::new(x);
    let v = unsafe { m.assume_init() };
    v.wrapping_add(1)
}

pub fn mu_uninit_write_assume_init(x: u8) -> u8 {
    let mut m = MaybeUninit::<u8>::uninit();
    let r: &mut u8 = m.write(x);
    *r = r.wrapping_add(2);
    unsafe { m.assume_init() }
}

pub fn mu_zeroed_u32(x: u8) -> u8 {
    let m = MaybeUninit::<u32>::zeroed();
    let v = unsafe { m.assume_init() };
    (v as u8).wrapping_add(x)
}

pub fn mu_assume_init_ref(x: u8) -> u8 {
    let m = MaybeUninit::new(x);
    let r: &u8 = unsafe { m.assume_init_ref() };
    r.wrapping_add(4)
}

pub fn mu_read_and_mut(x: u8) -> u8 {
    let mut m = MaybeUninit::new(x);
    let a = unsafe { m.assume_init_read() };
    let r: &mut u8 = unsafe { m.assume_init_mut() };
    *r = r.wrapping_add(a);
    unsafe { m.assume_init() }
}

pub fn mu_array_transmute(x: u8) -> u8 {
    let a: [MaybeUninit<u8>; 4] =
        unsafe { core::mem::transmute::<[u8; 4], [MaybeUninit<u8>; 4]>([x, 1, 2, 3]) };
    let b: [u8; 4] = unsafe { core::mem::transmute::<[MaybeUninit<u8>; 4], [u8; 4]>(a) };
    b[0].wrapping_add(b[3])
}

pub fn mu_option_nonzero_size(x: u8) -> u8 {
    (core::mem::size_of::<Option<MaybeUninit<NonZero<u64>>>>() as u8).wrapping_add(x)
}

pub fn mu_uninit_assume_init_ub(x: u8) -> u8 {
    let m = MaybeUninit::<u8>::uninit();
    let v = unsafe { m.assume_init() };
    v.wrapping_add(x)
}

pub fn mu_zeroed_nonzero_ub(x: u8) -> u8 {
    let m = MaybeUninit::<NonZero<u32>>::zeroed();
    let v = unsafe { m.assume_init() };
    (v.get() as u8).wrapping_add(x)
}

pub fn mu_bool_two_ub(x: u8) -> u8 {
    let m = unsafe { core::mem::transmute::<u8, MaybeUninit<bool>>(2) };
    let b = unsafe { m.assume_init() };
    if b { x } else { x.wrapping_add(1) }
}
"#;

const MAYBE_UNINIT_MIRI_WRAPPERS: &str = r#"
pub fn miri_mu_new_assume_init() -> u8 {
    mu_new_assume_init(core::hint::black_box(41))
}

pub fn miri_mu_uninit_write_assume_init() -> u8 {
    mu_uninit_write_assume_init(core::hint::black_box(40))
}

pub fn miri_mu_zeroed_u32() -> u8 {
    mu_zeroed_u32(core::hint::black_box(42))
}

pub fn miri_mu_assume_init_ref() -> u8 {
    mu_assume_init_ref(core::hint::black_box(38))
}

pub fn miri_mu_read_and_mut() -> u8 {
    mu_read_and_mut(core::hint::black_box(21))
}

pub fn miri_mu_array_transmute() -> u8 {
    mu_array_transmute(core::hint::black_box(39))
}

pub fn miri_mu_option_nonzero_size() -> u8 {
    mu_option_nonzero_size(core::hint::black_box(26))
}

pub fn miri_mu_uninit_assume_init_ub() -> u8 {
    mu_uninit_assume_init_ub(core::hint::black_box(1))
}

pub fn miri_mu_zeroed_nonzero_ub() -> u8 {
    mu_zeroed_nonzero_ub(core::hint::black_box(1))
}

pub fn miri_mu_bool_two_ub() -> u8 {
    mu_bool_two_ub(core::hint::black_box(1))
}
"#;

/// Profile v3 Tree Borrows definitions: `as_mut_ptr` mixes a `&mut
/// MaybeUninit<u8>` autoref with a `*mut u8` local.
const MAYBE_UNINIT_TB_DEFS: &str = r#"
use core::mem::MaybeUninit;

pub fn mu_as_mut_ptr_write(x: u8) -> u8 {
    let mut m = MaybeUninit::<u8>::uninit();
    let p: *mut u8 = m.as_mut_ptr();
    unsafe { *p = x.wrapping_add(3) };
    unsafe { m.assume_init() }
}
"#;

const MAYBE_UNINIT_TB_MIRI_WRAPPERS: &str = r#"
pub fn miri_mu_as_mut_ptr_write() -> u8 {
    mu_as_mut_ptr_write(core::hint::black_box(39))
}
"#;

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
  | .ok s0 => execProgTb 256 p s0

private noncomputable def isScalarTb (w : IntWidth) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false
";

/// Direct `execCoreCallOp` theorems over the pointer-free lowering
/// `MU(T) := .union_ ⟨id, size T, align T, [0, 0]⟩ [.unit, ManuallyDrop<T>]`.
const DIRECT_LEAN_THEOREMS: &str = r#"
private noncomputable def directMuMem : MemoryState := { nextAllocId := 1, allocations := [] }

private def directMuU32Ty : MirTy :=
  .union_ ⟨911, 4, 2, [0, 0]⟩ [.unit, .struct_ ⟨912, 4, 2, [0]⟩ [.int .i32 false]]

private def directMuNzU32Ty : MirTy :=
  .union_ ⟨913, 4, 2, [0, 0]⟩ [.unit, .struct_ ⟨914, 4, 2, [0]⟩ [.nonZero .i32 false]]

private theorem direct_maybe_uninit_uninit_assume_init_ub :
    (match execCoreCallOp directMuMem (.maybeUninitUninit (.int .i32 false)) [] directMuU32Ty with
     | .ok w =>
       match execCoreCallOp directMuMem (.maybeUninitAssumeInit (.int .i32 false))
           [(directMuU32Ty, w)] (.int .i32 false) with
       | .error .undefined => true
       | _ => false
     | _ => false) = true := by decide +kernel

private theorem direct_maybe_uninit_new_assume_init :
    let u32Ty : MirTy := .int .i32 false
    let v : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 42⟩
    (match execCoreCallOp directMuMem (.maybeUninitNew u32Ty) [(u32Ty, v)] directMuU32Ty with
     | .ok w =>
       match execCoreCallOp directMuMem (.maybeUninitAssumeInit u32Ty)
           [(directMuU32Ty, w)] u32Ty with
       | .ok (.scalar sv) => Nat.beq sv.bits.toNat 42
       | _ => false
     | _ => false) = true := by decide +kernel

private theorem direct_maybe_uninit_zeroed_u32 :
    (match execCoreCallOp directMuMem (.maybeUninitZeroed (.int .i32 false)) [] directMuU32Ty with
     | .ok w =>
       match execCoreCallOp directMuMem (.maybeUninitAssumeInit (.int .i32 false))
           [(directMuU32Ty, w)] (.int .i32 false) with
       | .ok (.scalar sv) => Nat.beq sv.bits.toNat 0
       | _ => false
     | _ => false) = true := by decide +kernel

private theorem direct_maybe_uninit_zeroed_nonzero_ub :
    (match execCoreCallOp directMuMem (.maybeUninitZeroed (.nonZero .i32 false)) []
        directMuNzU32Ty with
     | .ok w =>
       match execCoreCallOp directMuMem (.maybeUninitAssumeInit (.nonZero .i32 false))
           [(directMuNzU32Ty, w)] (.nonZero .i32 false) with
       | .error .undefined => true
       | _ => false
     | _ => false) = true := by decide +kernel
"#;

#[derive(Clone, Copy)]
enum ProbeKind {
    Ok(u8),
    Ub,
}

fn s_u8(v: u8) -> LeanVal {
    scalar_val(LeanIntWidth::I8, u128::from(v))
}

fn q_u8(a: u8) -> LeanQuery {
    LeanQuery { args: vec![s_u8(a)], caller_mem: vec![] }
}

/// Count `core_call` terminators of each `op.kind` in `capture.json` and
/// require each listed kind to appear at least once.
fn assert_core_call_kinds(capture_json: &std::path::Path, kinds: &[&str]) {
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for kind in kinds {
        let count: usize = bodies
            .iter()
            .flat_map(|b| b["blocks"].as_array().expect("blocks array"))
            .filter(|blk| {
                blk["terminator"]["kind"] == "core_call" && blk["terminator"]["op"]["kind"] == *kind
            })
            .count();
        assert!(count >= 1, "capture must emit a `{kind}` core_call");
    }
}

/// Run the live Miri leg for `probes` and require the three-way gate to
/// classify each probe as Miri/Lean agreement with mirror lag.
fn run_miri_and_classify(
    env: &LiveV2Env,
    miri_src_path: &std::path::Path,
    probes: &[(&str, &str, LeanQuery, ProbeKind)],
    lean_ub_tag: &str,
    mirror_lag_tag: &str,
) {
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for maybe_uninit probes");
    for (id, _, _, kind) in probes {
        let lean_leg = match *kind {
            ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub(lean_ub_tag.into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        // `tools/anneal-mir-eval` does not model `maybe_uninit_*`, so the
        // optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported(mirror_lag_tag.into());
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

#[test]
fn maybe_uninit_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-maybe-uninit-")
        .tempdir()
        .expect("create maybe_uninit differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("maybe_uninit_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("maybe_uninit_v2.rs");
    fs::write(&src_path, MAYBE_UNINIT_DEFS).expect("write maybe_uninit_v2.rs");
    let selected = [
        "mu_new_assume_init",
        "mu_uninit_write_assume_init",
        "mu_zeroed_u32",
        "mu_assume_init_ref",
        "mu_read_and_mut",
        "mu_array_transmute",
        "mu_option_nonzero_size",
        "mu_uninit_assume_init_ub",
        "mu_zeroed_nonzero_ub",
        "mu_bool_two_ub",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "maybe_uninit_v2", &src_path, &selected);
    assert_core_call_kinds(
        &compiled.capture_json,
        &[
            "maybe_uninit_uninit",
            "maybe_uninit_new",
            "maybe_uninit_zeroed",
            "maybe_uninit_write",
            "maybe_uninit_assume_init",
            "maybe_uninit_assume_init_read",
            "maybe_uninit_assume_init_ref",
            "maybe_uninit_assume_init_mut",
        ],
    );

    let probes: [(&str, &str, LeanQuery, ProbeKind); 10] = [
        ("mu_new_assume_init", "mu_new_assume_init", q_u8(41), ProbeKind::Ok(42)),
        ("mu_uninit_write_assume_init", "mu_uninit_write_assume_init", q_u8(40), ProbeKind::Ok(42)),
        ("mu_zeroed_u32", "mu_zeroed_u32", q_u8(42), ProbeKind::Ok(42)),
        ("mu_assume_init_ref", "mu_assume_init_ref", q_u8(38), ProbeKind::Ok(42)),
        ("mu_read_and_mut", "mu_read_and_mut", q_u8(21), ProbeKind::Ok(42)),
        ("mu_array_transmute", "mu_array_transmute", q_u8(39), ProbeKind::Ok(42)),
        ("mu_option_nonzero_size", "mu_option_nonzero_size", q_u8(26), ProbeKind::Ok(42)),
        ("mu_uninit_assume_init_ub", "mu_uninit_assume_init_ub", q_u8(1), ProbeKind::Ub),
        ("mu_zeroed_nonzero_ub", "mu_zeroed_nonzero_ub", q_u8(1), ProbeKind::Ub),
        ("mu_bool_two_ub", "mu_bool_two_ub", q_u8(1), ProbeKind::Ub),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I8).0,
                bits
            ),
            ProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    batch_lean.push_str(DIRECT_LEAN_THEOREMS);
    env.check_lean_file(&cap_dir, &compiled.lean_path, "MaybeUninitMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("maybe_uninit_miri.rs");
    fs::write(&miri_src_path, format!("{MAYBE_UNINIT_DEFS}\n{MAYBE_UNINIT_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    run_miri_and_classify(
        &env,
        &miri_src_path,
        &probes,
        "lean_kernel_ub",
        "mir_eval_maybe_uninit_op_lag",
    );
}

#[test]
fn maybe_uninit_tb_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-maybe-uninit-tb-")
        .tempdir()
        .expect("create maybe_uninit TB differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("maybe_uninit_tb_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("maybe_uninit_tb_v3.rs");
    fs::write(&src_path, MAYBE_UNINIT_TB_DEFS).expect("write maybe_uninit_tb_v3.rs");
    let selected = ["mu_as_mut_ptr_write"];
    let compiled =
        env.capture_and_compile_v3_tb(&cap_dir, "maybe_uninit_tb_v3", &src_path, &selected);
    assert_core_call_kinds(
        &compiled.capture_json,
        &["maybe_uninit_uninit", "maybe_uninit_as_mut_ptr", "maybe_uninit_assume_init"],
    );

    let probes: [(&str, &str, LeanQuery, ProbeKind); 1] =
        [("mu_as_mut_ptr_write", "mu_as_mut_ptr_write", q_u8(39), ProbeKind::Ok(42))];

    let mut batch_lean = format!("{BATCH_TB_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let ProbeKind::Ok(bits) = *kind else {
            unreachable!("TB probes are all positive");
        };
        batch_lean.push_str(&format!(
            "theorem case_{id} : isScalarTb {} {bits} (runCaseTb prog_{func} {q_lit}) = true := \
             by decide +kernel\n",
            width_str(LeanIntWidth::I8).0
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "MaybeUninitTbMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("maybe_uninit_tb_miri.rs");
    fs::write(&miri_src_path, format!("{MAYBE_UNINIT_TB_DEFS}\n{MAYBE_UNINIT_TB_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    run_miri_and_classify(
        &env,
        &miri_src_path,
        &probes,
        "lean_kernel_tb_ub",
        "mir_eval_profile_v3_tb_lag",
    );
}
