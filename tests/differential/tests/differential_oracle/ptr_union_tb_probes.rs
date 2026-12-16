// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for pointer-bearing
//! unions under Profile v3 Tree Borrows: `MaybeUninit<S>` for a `#[repr(C)]`
//! struct `S` holding a raw pointer, a crate-local `union U { p: *mut u8, n:
//! usize }`, `copy_nonoverlapping` of pointer bytes, and the `MaybeUninit<S>
//! -> S` transmute.
//!
//! 1. Byte and tag round trips: a pointer stored in a `MaybeUninit<S>` and
//!    copied with `copy_nonoverlapping::<S>`, stored in `U` and read back at
//!    its pointer field, or transmuted out of `MaybeUninit<S>`, still writes
//!    through to its target. Miri and Lean agree on the result.
//! 2. Integer pun: writing `U::p` and reading `U::n` reinterprets pointer bytes
//!    as an integer. Lean fails closed (`.fault .unsupported`); the probe
//!    records Miri's outcome as observed.
//! 3. Partial pointer copy: copying only 4 of a pointer's 8 bytes and then
//!    dereferencing the result is undefined behavior in both Miri and Lean.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg, render_lean_query_literal,
    scalar_val, width_str,
};

/// Profile v3 definitions shared by the captured crate and the live Miri
/// crate.
const PTR_UNION_TB_DEFS: &str = r#"
use core::mem::MaybeUninit;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct S {
    pub p: *mut u8,
    pub n: usize,
}

pub union U {
    pub p: *mut u8,
    pub n: usize,
}

pub fn ptr_mu_copy_roundtrip(x: u8) -> u8 {
    let mut v = x;
    let p: *mut u8 = &raw mut v;
    let src = MaybeUninit::new(S { p, n: 1 });
    let mut dst = MaybeUninit::<S>::uninit();
    unsafe { core::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), 1) };
    let s = unsafe { dst.assume_init() };
    unsafe { *s.p = (*s.p).wrapping_add(s.n as u8) };
    v
}

pub fn ptr_union_roundtrip(x: u8) -> u8 {
    let mut v = x;
    let p: *mut u8 = &raw mut v;
    let u = U { p };
    let q = unsafe { u.p };
    unsafe { *q = (*q).wrapping_add(2) };
    v
}

pub fn ptr_mu_transmute_roundtrip(x: u8) -> u8 {
    let mut v = x;
    let p: *mut u8 = &raw mut v;
    let m = MaybeUninit::new(S { p, n: 3 });
    let s: S = unsafe { core::mem::transmute::<MaybeUninit<S>, S>(m) };
    unsafe { *s.p = (*s.p).wrapping_add(s.n as u8) };
    v
}

pub fn ptr_union_int_pun(x: u8) -> u8 {
    let mut v = x;
    let p: *mut u8 = &raw mut v;
    let u = U { p };
    let n = unsafe { u.n };
    (n != 0) as u8
}

pub fn ptr_partial_copy_ub(x: u8) -> u8 {
    let mut v = x;
    let p: *mut u8 = &raw mut v;
    let src = MaybeUninit::new(S { p, n: 0 });
    let mut dst = MaybeUninit::<S>::zeroed();
    unsafe {
        core::ptr::copy_nonoverlapping(src.as_ptr() as *const u8, dst.as_mut_ptr() as *mut u8, 4)
    };
    let s = unsafe { dst.assume_init() };
    unsafe { *s.p }
}
"#;

const PTR_UNION_TB_MIRI_WRAPPERS: &str = r#"
pub fn miri_ptr_mu_copy_roundtrip() -> u8 {
    ptr_mu_copy_roundtrip(core::hint::black_box(41))
}

pub fn miri_ptr_union_roundtrip() -> u8 {
    ptr_union_roundtrip(core::hint::black_box(40))
}

pub fn miri_ptr_mu_transmute_roundtrip() -> u8 {
    ptr_mu_transmute_roundtrip(core::hint::black_box(39))
}

pub fn miri_ptr_union_int_pun() -> u8 {
    ptr_union_int_pun(core::hint::black_box(7))
}

pub fn miri_ptr_partial_copy_ub() -> u8 {
    ptr_partial_copy_ub(core::hint::black_box(7))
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
  | .ok s0 => execProgTb 512 p s0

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

private noncomputable def isUnsupportedTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

/// Expected outcome of one probe in Lean and in Miri.
#[derive(Clone, Copy)]
enum ProbeKind {
    /// Both return this `u8`.
    Ok(u8),
    /// Both report undefined behavior.
    Ub,
    /// Lean fails closed with `.fault .unsupported`; Miri returns this `u8`.
    LeanUnsupported(u8),
}

fn q_u8(a: u8) -> LeanQuery {
    LeanQuery { args: vec![scalar_val(LeanIntWidth::I8, u128::from(a))], caller_mem: vec![] }
}

#[test]
fn ptr_union_tb_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ptr-union-tb-")
        .tempdir()
        .expect("create pointer-union TB differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("ptr_union_tb_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("ptr_union_tb_v3.rs");
    fs::write(&src_path, PTR_UNION_TB_DEFS).expect("write ptr_union_tb_v3.rs");
    let probes: [(&str, LeanQuery, ProbeKind); 5] = [
        ("ptr_mu_copy_roundtrip", q_u8(41), ProbeKind::Ok(42)),
        ("ptr_union_roundtrip", q_u8(40), ProbeKind::Ok(42)),
        ("ptr_mu_transmute_roundtrip", q_u8(39), ProbeKind::Ok(42)),
        ("ptr_union_int_pun", q_u8(7), ProbeKind::LeanUnsupported(1)),
        ("ptr_partial_copy_ub", q_u8(7), ProbeKind::Ub),
    ];
    let selected: Vec<&str> = probes.iter().map(|(id, _, _)| *id).collect();
    let compiled = env.capture_and_compile_v3_tb(&cap_dir, "ptr_union_tb_v3", &src_path, &selected);

    let mut batch_lean = format!("{BATCH_TB_LEAN_PREAMBLE}\n");
    for (id, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let run = format!("(runCaseTb prog_{id} {q_lit})");
        let check = match *kind {
            ProbeKind::Ok(bits) => {
                format!("isScalarTb {} {bits} {run}", width_str(LeanIntWidth::I8).0)
            }
            ProbeKind::Ub => format!("isUbTb {run}"),
            ProbeKind::LeanUnsupported(_) => format!("isUnsupportedTb {run}"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "PtrUnionTbMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("ptr_union_tb_miri.rs");
    fs::write(&miri_src_path, format!("{PTR_UNION_TB_DEFS}\n{PTR_UNION_TB_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let u8_value = |v: u8| MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) };
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, kind)| {
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) | ProbeKind::LeanUnsupported(v) => {
                    (Expectation::Pass, Some(u8_value(v)))
                }
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &format!("miri_{id}"), exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for pointer-union TB probes");
    for (id, _, kind) in &probes {
        let (lean_leg, expected_supported, expected_disposition) = match *kind {
            ProbeKind::Ok(v) => (
                LegOutcome::Ok(canonical_mir_value(&u8_value(v))),
                true,
                ThreeWayDisposition::MirrorLag,
            ),
            ProbeKind::Ub => {
                (LegOutcome::Ub("lean_kernel_tb_ub".into()), true, ThreeWayDisposition::MirrorLag)
            }
            // The integer pun is outside the admitted fragment by design:
            // Lean refuses to reinterpret pointer bytes as an integer.
            ProbeKind::LeanUnsupported(_) => (
                LegOutcome::Unsupported("lean_tb_ptr_int_pun".into()),
                false,
                ThreeWayDisposition::UnbridgedLeanRefusal,
            ),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        // `tools/anneal-mir-eval` does not model Profile v3 Tree Borrows, so
        // the optional mirror leg is reported as lag.
        let mirror_leg = LegOutcome::Unsupported("mir_eval_profile_v3_tb_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, expected_supported, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert_eq!(
            v.disposition, expected_disposition,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
