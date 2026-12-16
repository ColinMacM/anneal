// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` (Profile v2 and Profile v3 Tree Borrows)
//! differential probes for comparisons of provenance-bearing function pointers.
//!
//! Whether two reified function pointers compare equal is not determined by
//! the abstract machine: Miri gives two reifications of one `fn` distinct
//! addresses on most seeds (but not all), a copy of one reified pointer always
//! compares equal to itself, and LLVM identical-code folding can merge distinct
//! functions. The Lean model therefore resolves `==`, `!=`, and
//! `core::ptr::fn_addr_eq` on provenance-bearing function pointers by a
//! demonic choice over `{false, true}` (`ValidChoiceV2` / `ValidChoiceTb`).
//!
//! 1. The deterministic evaluators (`evalStepV2`, `evalStepTbWith` at a fixed
//!    choice outside a comparison) refuse such a comparison with
//!    `.unsupported` instead of guessing.
//! 2. For every assignment of outcomes to the four comparisons in
//!    `reified_mask`, the matching choice sequence reaches exactly that mask,
//!    so whatever mask live Miri observes is a behavior the Lean model admits.
//! 3. Ordering comparisons (`<`) on reified function pointers stay refused at
//!    every choice.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{LeanQuery, LegOutcome},
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal,
};

const FNPTR_DEMONIC_FNS: &str = r#"
fn target_a() {}
fn target_b() {}

pub fn reified_mask() -> u8 {
    let a: fn() = target_a;
    let b: fn() = target_a;
    let c = a;
    let d: fn() = target_b;
    let mut m = 0u8;
    if a == b { m |= 1; }
    if a == c { m |= 2; }
    if a != d { m |= 4; }
    if core::ptr::fn_addr_eq(a, b) { m |= 8; }
    m
}

pub fn reified_lt() -> u8 {
    let a: fn() = target_a;
    let b: fn() = target_b;
    if a < b { 1 } else { 0 }
}
"#;

/// Lean helpers that run a program while taking the next choice from a list
/// at each demonic function-pointer comparison (choice `0` elsewhere).
const SEQ_V2_HELPERS: &str = "
private noncomputable def execProgV2Seq :
    Nat → List Choice → Program → State → Option (StepResult State TerminalOut)
  | 0, _, _, _ => none
  | n + 1, cs, p, s =>
    let (c, rest) : Choice × List Choice :=
      if isFnPtrChoiceStepV2 p s then
        match cs with
        | [] => (0, [])
        | c :: rest => (c, rest)
      else (0, cs)
    match evalStepV2Choice p c s with
    | .step s' => execProgV2Seq n rest p s'
    | other => some other

private noncomputable def runCaseSeq (cs : List Choice) (p : Program) (q : Query) :
    Option (StepResult State TerminalOut) :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => some (.fault .unsupported)
  | some body =>
    if !BodyStaticAdmittedV2 p body then some (.fault .unsupported)
    else match initStateV2 p q with
    | .error k => some (.fault k)
    | .ok s0 => execProgV2Seq 512 cs p s0

private noncomputable def isU8 (bits : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv =>
      IntWidth.beq sv.width .i8 && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isUnsupported : Option (StepResult State TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

const SEQ_TB_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgTbSeq :
    Nat → List Choice → Program → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _, _ => none
  | n + 1, cs, p, s =>
    let (c, rest) : Choice × List Choice :=
      if isFnPtrChoiceStepTb p s then
        match cs with
        | [] => (0, [])
        | c :: rest => (c, rest)
      else (0, cs)
    match evalStepTbWith p { bodyMeta := [] } c s with
    | .step s' => execProgTbSeq n rest p s'
    | other => some other

private noncomputable def runCaseTbSeq (cs : List Choice) (p : Program) (q : Query) :
    Option (StepResult StateTb TerminalOut) :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error k => some (.fault k)
  | .ok s0 => execProgTbSeq 512 cs p s0

private noncomputable def isU8Tb (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv =>
      IntWidth.beq sv.width .i8 && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isUnsupportedTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

/// The choice sequence that makes `reified_mask` return mask `m`. Each choice
/// is the result of one comparison, in evaluation order: choice `c` yields
/// `c == 1` for `==`, `!=`, and `fn_addr_eq` alike, and every comparison that
/// returns `true` sets its bit.
fn choices_for_mask(m: u8) -> String {
    let bit = |b: u8| if m & b != 0 { 1 } else { 0 };
    format!("[{}, {}, {}, {}]", bit(1), bit(2), bit(4), bit(8))
}

#[test]
fn fnptr_demonic_eq_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-fnptr-demonic-")
        .tempdir()
        .expect("create fnptr demonic differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let selected = ["reified_mask", "reified_lt"];
    let q = LeanQuery { args: vec![], caller_mem: vec![] };
    let q_lit = render_lean_query_literal(&q);

    // Profile v2.
    let cap_dir = work_dir.join("fnptr_demonic_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("fnptr_demonic_v2.rs");
    fs::write(&src_path, FNPTR_DEMONIC_FNS).expect("write fnptr_demonic_v2.rs");
    let compiled = env.capture_and_compile_v2(&cap_dir, "fnptr_demonic_v2", &src_path, &selected);
    let capture_text = fs::read_to_string(&compiled.capture_json).expect("read capture.json");
    for needle in ["\"reify_fn_ptr\"", "\"fn_addr_eq\""] {
        assert!(capture_text.contains(needle), "capture.json must carry {needle}");
    }
    let mut batch = format!("{BATCH_LEAN_PREAMBLE}\n{SEQ_V2_HELPERS}\n");
    batch.push_str(&format!(
        "theorem case_v2_det_refuses : isUnsupported (runCase prog_reified_mask {q_lit}) = true \
         := by decide +kernel\n"
    ));
    for m in 0u8..16 {
        batch.push_str(&format!(
            "theorem case_v2_mask_{m} : isU8 {m} (runCaseSeq {} prog_reified_mask {q_lit}) = true \
             := by decide +kernel\n",
            choices_for_mask(m)
        ));
    }
    for c in 0..2 {
        batch.push_str(&format!(
            "theorem case_v2_lt_refused_{c} : isUnsupported (runCaseSeq [{c}] prog_reified_lt \
             {q_lit}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "FnPtrDemonicV2Matrix.lean", &batch);

    // Profile v3 Tree Borrows.
    let cap_dir_tb = work_dir.join("fnptr_demonic_cap_tb");
    fs::create_dir_all(&cap_dir_tb).expect("create TB capture subdir");
    let src_path_tb = cap_dir_tb.join("fnptr_demonic_v3_tb.rs");
    fs::write(&src_path_tb, FNPTR_DEMONIC_FNS).expect("write fnptr_demonic_v3_tb.rs");
    let compiled_tb =
        env.capture_and_compile_v3_tb(&cap_dir_tb, "fnptr_demonic_v3_tb", &src_path_tb, &selected);
    let mut batch_tb = format!("{SEQ_TB_PREAMBLE}\n");
    for m in 0u8..16 {
        batch_tb.push_str(&format!(
            "theorem case_tb_mask_{m} : isU8Tb {m} (runCaseTbSeq {} prog_reified_mask {q_lit}) = \
             true := by decide +kernel\n",
            choices_for_mask(m)
        ));
    }
    for c in 0..2 {
        batch_tb.push_str(&format!(
            "theorem case_tb_lt_refused_{c} : isUnsupportedTb (runCaseTbSeq [{c}] prog_reified_lt \
             {q_lit}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir_tb, &compiled_tb.lean_path, "FnPtrDemonicTbMatrix.lean", &batch_tb);

    // Live Miri: every observed mask is one the Lean model admits (all 16 are
    // proven reachable above), and the run is not UB.
    let mut miri_src = String::from(FNPTR_DEMONIC_FNS);
    miri_src.push_str("\npub fn miri_reified_mask() -> u8 { reified_mask() }\n");
    let miri_src_path = work_dir.join("fnptr_demonic_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    // The Miri harness uses `expected_return` only for the return type that it
    // prints; the observed value comes from Miri's output, so `bits: 0` does
    // not constrain the mask.
    let miri_cases = [mk_miri_case(
        "reified_mask",
        &miri_src_path,
        "miri_reified_mask",
        Expectation::Pass,
        Some(MirValue::Int { int_kind: IntKind::U8, bits: 0 }),
    )];
    let miri_outcomes =
        env.miri_session.run_cases(&miri_cases).expect("execute live Miri batch for fnptr probes");
    let miri_leg = observed_to_leg(&miri_outcomes["reified_mask"]);
    let admitted: Vec<LegOutcome> = (0u128..16)
        .map(|m| LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind: IntKind::U8, bits: m })))
        .collect();
    assert!(
        admitted.contains(&miri_leg),
        "live Miri outcome {miri_leg:?} for reified_mask is outside the Lean-admitted masks"
    );
    eprintln!("fnptr_demonic_eq: live Miri reified_mask outcome = {miri_leg:?}");
}
