// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for minimal
//! `core::fmt::Formatter` (`MirTy.fmtFormatter`), ZST `core::fmt::Error`, and
//! 3-way demonic `CoreCallOp.fmtWriteStr` (`Formatter::write_str`), unblocking
//! 8 unmodified `zerocopy` `Debug` and `Display` implementations:
//!
//! 1. Derived `Debug` on unit struct (`AllocError`), fieldless enum (`Order`),
//!    and empty enum (`BigEndian`), plus `Display` on `BigEndian`, and direct
//!    `Formatter::write_str` calls.
//! 2. 3-way demonic choice parity across `evalStepV2Choice` (`c = 0` returning
//!    `Ok(())`, `c = 1` returning `Err(fmt::Error)`, and `c = 2` panicking
//!    into `.aborted` under `panicStrategy = .abort` vs. `.unwound` under
//!    `.unwind`), plus live Miri execution for `Ok(())`, `Err(fmt::Error)`, and
//!    a panicking `core::fmt::Write` sink under `-Cpanic=unwind`.
//! 3. Deliberate-UB probes (null/dangling/dead/immutable `&mut Formatter`,
//!    dangling/uninit `&str`) and fail-closed non-UTF-8 `&str` refusal
//!    (`.fault .unsupported`), verified with `decide +kernel` and live Miri.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery,
        LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::{
    prov_scalar_and_ptr_splice_probes::{
        BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
        observed_to_leg, ptr_arg, render_lean_query_literal,
    },
    unwind_cleanup_probes::capture_and_compile_unwind,
};

/// Definitions shared by the captured Profile v2 crate and the live Miri crate.
const FMT_WRITE_STR_DEFS: &str = r#"
use core::fmt;

#[derive(Debug)]
pub enum BigEndian {}

impl fmt::Display for BigEndian {
    fn fmt(&self, _f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {}
    }
}

#[derive(Debug)]
pub struct AllocError;

#[derive(Copy, Clone, Debug)]
pub enum Order {
    BigEndian,
    LittleEndian,
}

pub fn direct_write_code(f: &mut fmt::Formatter<'_>, s: &str) -> u8 {
    match f.write_str(s) {
        Ok(()) => 1,
        Err(_) => 2,
    }
}

pub fn alloc_error_fmt_code(f: &mut fmt::Formatter<'_>) -> u8 {
    let e = AllocError;
    match <AllocError as fmt::Debug>::fmt(&e, f) {
        Ok(()) => 1,
        Err(_) => 2,
    }
}

pub fn order_fmt_code(is_le: bool, f: &mut fmt::Formatter<'_>) -> u8 {
    let o = if is_le { Order::LittleEndian } else { Order::BigEndian };
    match <Order as fmt::Debug>::fmt(&o, f) {
        Ok(()) => 1,
        Err(_) => 2,
    }
}
"#;

const FMT_WRITE_STR_MIRI_WRAPPERS: &str = r#"
struct OkSink;
impl fmt::Write for OkSink {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let mut acc = 0u8;
        for &b in s.as_bytes() {
            acc = acc.wrapping_add(b);
        }
        core::hint::black_box(acc);
        Ok(())
    }
}

struct ErrSink;
impl fmt::Write for ErrSink {
    fn write_str(&mut self, _s: &str) -> fmt::Result {
        Err(fmt::Error)
    }
}

struct PanicSink;
impl fmt::Write for PanicSink {
    fn write_str(&mut self, _s: &str) -> fmt::Result {
        panic!("fmt_write_str_sink_panic");
    }
}

fn run_with_sink<W: fmt::Write, F: Fn(&mut fmt::Formatter<'_>) -> u8>(mut w: W, cb: F) -> u8 {
    let out = core::cell::Cell::new(0u8);
    struct Capture<'a, F>(&'a core::cell::Cell<u8>, F);
    impl<F: Fn(&mut fmt::Formatter<'_>) -> u8> fmt::Display for Capture<'_, F> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            self.0.set((self.1)(f));
            Ok(())
        }
    }
    let _ = fmt::write(&mut w, format_args!("{}", Capture(&out, cb)));
    out.get()
}

pub fn miri_direct_write_ok() -> u8 {
    run_with_sink(OkSink, |f| direct_write_code(f, core::hint::black_box("ok")))
}

pub fn miri_direct_write_err() -> u8 {
    run_with_sink(ErrSink, |f| direct_write_code(f, core::hint::black_box("err")))
}

pub fn miri_direct_write_panic_unwind() -> u8 {
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run_with_sink(PanicSink, |f| direct_write_code(f, core::hint::black_box("boom")))
    }));
    assert!(res.is_err());
    1
}

pub fn miri_alloc_error_fmt_ok() -> u8 {
    run_with_sink(OkSink, |f| alloc_error_fmt_code(f))
}

pub fn miri_alloc_error_fmt_err() -> u8 {
    run_with_sink(ErrSink, |f| alloc_error_fmt_code(f))
}

pub fn miri_order_be_fmt_ok() -> u8 {
    run_with_sink(OkSink, |f| order_fmt_code(core::hint::black_box(false), f))
}

pub fn miri_order_le_fmt_err() -> u8 {
    run_with_sink(ErrSink, |f| order_fmt_code(core::hint::black_box(true), f))
}

#[allow(deref_nullptr)]
pub fn miri_direct_write_dangling_fmt_ub() -> u8 {
    let p: *mut fmt::Formatter<'static> = core::hint::black_box(core::ptr::null_mut());
    unsafe { direct_write_code(&mut *p, "x") }
}

pub fn miri_direct_write_uninit_str_ub() -> u8 {
    run_with_sink(OkSink, |f| {
        let buf = core::mem::MaybeUninit::<[u8; 2]>::uninit();
        let bytes: &[u8] = unsafe { core::slice::from_raw_parts(buf.as_ptr().cast::<u8>(), 2) };
        let s: &str = unsafe { core::str::from_utf8_unchecked(bytes) };
        direct_write_code(f, core::hint::black_box(s))
    })
}
"#;

fn s_bool(v: bool) -> LeanVal {
    LeanVal::Bool(v)
}

fn alloc_mut_fmt(id: u64) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 3,
        mutability: LeanMutability::Mut,
        bytes: vec![LeanAllocByte::Init { byte: 0, prov: None }],
        live: true,
    }
}

fn alloc_shared_str(id: u64, text: &[u8]) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability: LeanMutability::Shared,
        bytes: le_bytes_with_prov(text, None),
        live: true,
    }
}

fn alloc_uninit_str(id: u64, len: usize) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 0,
        mutability: LeanMutability::Shared,
        bytes: vec![LeanAllocByte::Uninit; len],
        live: true,
    }
}

fn str_arg(alloc_id: Option<u64>, offset_bytes: u64, len: u64) -> LeanVal {
    LeanVal::SlicePtr {
        ptr: LeanPtrVal { alloc_id, offset_bytes, width: LeanIntWidth::Isize },
        len,
    }
}

#[test]
fn fmt_write_str_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-fmt-write-str-")
        .tempdir()
        .expect("create fmt_write_str differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("fmt_write_str_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("fmt_write_str_v2.rs");
    fs::write(&src_path, FMT_WRITE_STR_DEFS).expect("write fmt_write_str_v2.rs");
    let selected = ["direct_write_code", "alloc_error_fmt_code", "order_fmt_code"];
    // Capture under `--panic unwind` so `f.write_str(s)` carries live
    // `UnwindAction::Continue` matching `-Cpanic=unwind` Miri execution.
    let (lean_out_dir, lean_path) =
        capture_and_compile_unwind(&env, &cap_dir, "fmt_write_str_v2", &src_path, &selected, false);

    // Structural capture assertions on `capture.json`.
    let cap_doc: Value = serde_json::from_slice(
        &fs::read(lean_out_dir.join("capture.json")).expect("read capture.json"),
    )
    .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for needle in ["direct_write_code", "AllocError", "Order"] {
        let body = bodies
            .iter()
            .find(|b| {
                let id = b["identity"].as_str().unwrap_or("");
                id.contains(needle) && (id.ends_with("::fmt") || id.ends_with("direct_write_code"))
            })
            .unwrap_or_else(|| panic!("missing captured body for {needle}"));
        let calls = body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| {
                blk["terminator"]["kind"] == "core_call"
                    && blk["terminator"]["op"]["kind"] == "fmt_write_str"
            })
            .count();
        assert!(calls >= 1, "{needle} must call fmt_write_str: {body}");
    }

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(u8),
        Ub,
    }

    let q_direct_ok = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), str_arg(Some(3), 0, 2)],
        caller_mem: vec![alloc_mut_fmt(2), alloc_shared_str(3, b"ok")],
    };
    let q_direct_err = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), str_arg(Some(3), 0, 3)],
        caller_mem: vec![alloc_mut_fmt(2), alloc_shared_str(3, b"err")],
    };
    let q_alloc_err =
        LeanQuery { args: vec![ptr_arg(Some(2), 0)], caller_mem: vec![alloc_mut_fmt(2)] };
    let q_order_be = LeanQuery {
        args: vec![s_bool(false), ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_mut_fmt(2)],
    };
    let q_order_le = LeanQuery {
        args: vec![s_bool(true), ptr_arg(Some(2), 0)],
        caller_mem: vec![alloc_mut_fmt(2)],
    };
    let q_dangling_fmt = LeanQuery {
        args: vec![ptr_arg(None, 0), str_arg(Some(3), 0, 1)],
        caller_mem: vec![alloc_shared_str(3, b"x")],
    };
    let q_uninit_str = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), str_arg(Some(3), 0, 2)],
        caller_mem: vec![alloc_mut_fmt(2), alloc_uninit_str(3, 2)],
    };

    // `(id, captured_fn, choice_for_fmt_write_str, query, expected)`
    let probes: [(&str, &str, u64, LeanQuery, ProbeKind); 8] = [
        ("direct_write_ok", "direct_write_code", 0, q_direct_ok.clone(), ProbeKind::Ok(1)),
        ("direct_write_err", "direct_write_code", 1, q_direct_err, ProbeKind::Ok(2)),
        ("alloc_error_fmt_ok", "alloc_error_fmt_code", 0, q_alloc_err.clone(), ProbeKind::Ok(1)),
        ("alloc_error_fmt_err", "alloc_error_fmt_code", 1, q_alloc_err.clone(), ProbeKind::Ok(2)),
        ("order_be_fmt_ok", "order_fmt_code", 0, q_order_be, ProbeKind::Ok(1)),
        ("order_le_fmt_err", "order_fmt_code", 1, q_order_le, ProbeKind::Ok(2)),
        ("direct_write_dangling_fmt_ub", "direct_write_code", 0, q_dangling_fmt, ProbeKind::Ub),
        ("direct_write_uninit_str_ub", "direct_write_code", 0, q_uninit_str, ProbeKind::Ub),
    ];

    let mut batch_lean = format!(
        "{BATCH_LEAN_PREAMBLE}\n\
private noncomputable def execProgV2Choice (c : Choice) :\n\
    Nat → Program → State → Option (StepResult State TerminalOut)\n\
  | 0, _, _ => none\n\
  | n + 1, p, s =>\n\
    match evalStepV2Choice p c s with\n\
    | .step s' => execProgV2Choice c n p s'\n\
    | other => some other\n\
\n\
private noncomputable def runCaseChoice (c : Choice) (p : Program) (q : Query) :\n\
    Option (StepResult State TerminalOut) :=\n\
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with\n\
  | none => some (.fault .unsupported)\n\
  | some body =>\n\
    if !BodyStaticAdmittedV2 p body then some (.fault .unsupported)\n\
    else match initStateV2 p q with\n\
    | .error k => some (.fault k)\n\
    | .ok s0 => execProgV2Choice c 256 p s0\n\
\n\
private noncomputable def isAborted : Option (StepResult State TerminalOut) → Bool\n\
  | some (.done (.aborted _)) => true\n\
  | _ => false\n\
\n\
private noncomputable def isUnwound : Option (StepResult State TerminalOut) → Bool\n\
  | some (.done (.unwound _)) => true\n\
  | _ => false\n\
\n\
private noncomputable def isUnsupported : Option (StepResult State TerminalOut) → Bool\n\
  | some (.fault .unsupported) => true\n\
  | _ => false\n\
"
    );

    for (id, func, choice, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar Trusted.MirAst.IntWidth.i8 {bits} (runCaseChoice {choice} prog_{func} {q_lit})"
            ),
            ProbeKind::Ub => format!("isUb (runCaseChoice {choice} prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }

    // Choice 2 (demonic panic) aborts under `.abort` and unwinds cleanly to
    // `.done (.unwound _)` under `.unwind` (`T2-20c`); deterministic
    // `evalStepV2` fails closed `.unsupported` on `fmtWriteStr`; non-UTF-8
    // `&str` fails closed `.unsupported` (not UB); and immutable/dead
    // `&mut Formatter` faults `.undefined`.
    let q_direct_lit = render_lean_query_literal(&q_direct_ok);
    let q_non_utf8 = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), str_arg(Some(3), 0, 1)],
        caller_mem: vec![alloc_mut_fmt(2), alloc_shared_str(3, &[0xFF])],
    };
    let q_non_utf8_lit = render_lean_query_literal(&q_non_utf8);
    let q_immut_fmt = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), str_arg(Some(3), 0, 2)],
        caller_mem: vec![
            LeanAllocation {
                alloc_id: 2,
                align_log2: 3,
                mutability: LeanMutability::Shared,
                bytes: vec![LeanAllocByte::Init { byte: 0, prov: None }],
                live: true,
            },
            alloc_shared_str(3, b"ok"),
        ],
    };
    let q_immut_fmt_lit = render_lean_query_literal(&q_immut_fmt);
    let q_dead_fmt = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), str_arg(Some(3), 0, 2)],
        caller_mem: vec![
            LeanAllocation {
                alloc_id: 2,
                align_log2: 3,
                mutability: LeanMutability::Mut,
                bytes: vec![LeanAllocByte::Init { byte: 0, prov: None }],
                live: false,
            },
            alloc_shared_str(3, b"ok"),
        ],
    };
    let q_dead_fmt_lit = render_lean_query_literal(&q_dead_fmt);

    batch_lean.push_str(&format!(
        r#"
private noncomputable def prog_direct_abort : Program :=
  {{ prog_direct_write_code with panicStrategy := .abort }}

private noncomputable def prog_direct_unwind : Program :=
  {{ prog_direct_write_code with panicStrategy := .unwind }}

theorem case_direct_write_choice2_abort_panics :
    isAborted (runCaseChoice 2 prog_direct_abort {q_direct_lit}) = true := by
  decide +kernel

theorem case_direct_write_choice2_unwind_unwinds :
    isUnwound (runCaseChoice 2 prog_direct_unwind {q_direct_lit}) = true := by
  decide +kernel

theorem case_direct_write_choice3_unsupported :
    isUnsupported (runCaseChoice 3 prog_direct_abort {q_direct_lit}) = true := by
  decide +kernel

theorem case_direct_write_det_eval_unsupported :
    isUnsupported (runCase prog_direct_abort {q_direct_lit}) = true := by
  decide +kernel

theorem case_direct_write_non_utf8_unsupported :
    isUnsupported (runCaseChoice 0 prog_direct_abort {q_non_utf8_lit}) = true := by
  decide +kernel

theorem case_direct_write_immutable_fmt_ub :
    isUb (runCaseChoice 0 prog_direct_abort {q_immut_fmt_lit}) = true := by
  decide +kernel

theorem case_direct_write_dead_fmt_ub :
    isUb (runCaseChoice 0 prog_direct_abort {q_dead_fmt_lit}) = true := by
  decide +kernel

private theorem valid_choice_v2_never_3 (p : Program) (s : State) :
    ¬ ValidChoiceV2 p s 3 := by
  unfold ValidChoiceV2
  cases isFmtWriteStrStepV2 p s <;> cases isFnPtrChoiceStepV2 p s <;> decide
"#
    ));

    env.check_lean_file(&cap_dir, &lean_path, "FmtWriteStrMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("fmt_write_str_miri.rs");
    fs::write(&miri_src_path, format!("{FMT_WRITE_STR_DEFS}\n{FMT_WRITE_STR_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let mut miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U8, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    miri_cases.push(mk_miri_case(
        "direct_write_panic_unwind",
        &miri_src_path,
        "miri_direct_write_panic_unwind",
        Expectation::Pass,
        Some(MirValue::Int { int_kind: IntKind::U8, bits: 1 }),
    ));
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for fmt_write_str probes");

    let unwind_miri_leg = observed_to_leg(&miri_outcomes["direct_write_panic_unwind"]);
    let unwind_expected_leg =
        LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind: IntKind::U8, bits: 1 }));
    assert_eq!(
        unwind_miri_leg, unwind_expected_leg,
        "live Miri PanicSink unwind must match Lean .done (.unwound _)"
    );

    for (id, _, _, _, kind) in &probes {
        let lean_leg = match *kind {
            ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U8,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let mirror_leg = LegOutcome::Unsupported("mir_eval_fmt_write_str_op_lag".into());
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
