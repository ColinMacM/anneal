// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri (`-Zmiri-tree-borrows`) + Lean `decide +kernel` differential
//! probes for `core::ptr::NonNull<T>`, which capture lowers to the
//! first-class `MirTy.nonNull` (the layout and values of `*mut T`, minus the
//! null pointer), so `Option<NonNull<T>>` has the null-pointer niche:
//!
//! 1. Profile v2 (bodies holding raw pointers and `NonNull`, but no
//!    references): `NonNull::new_unchecked` + `cast` + `as_ptr` keeps the
//!    pointer's provenance; `new_unchecked` of a non-null provenance-free
//!    pointer succeeds; `NonNull::new` of a non-null pointer is `Some` and of
//!    a null pointer is `None`; a `NonNull` struct field; `size_of` of
//!    `NonNull<u32>` and `Option<NonNull<u32>>` is 8; `NonNull::add`; and
//!    `NonNull::<[T]>::slice_from_raw_parts` + `cast` + `add`.
//! 2. Profile v2 deliberate UB: `NonNull::new_unchecked(null)` faults
//!    `.undefined`, where live Miri reports undefined behavior (an invalid
//!    `NonNull`) or aborts on the `assert_unsafe_precondition!` check,
//!    depending on whether UB checks are enabled.
//! 3. Profile v3 Tree Borrows (bodies mixing references and `NonNull` or raw
//!    pointers, which Profile v2 refuses): `NonNull::{as_ref, as_mut}`,
//!    `NonNull == NonNull` within one allocation, `<*const T>::as_ref`, and
//!    `<*mut T>::{as_ref, as_mut}` (non-null is `Some`, null is `None`).
//! 4. Profile v3 Tree Borrows deliberate UB: `<*mut T>::as_mut` /
//!    `<*const T>::as_ref` of a non-null dangling provenance-free address.
//! 5. Direct kernel-checked theorems pinning the `Option<NonNull<u32>>` null
//!    niche: its layout is `NonNull<u32>`'s (8 bytes, 8-aligned), `None`
//!    encodes as 8 provenance-free zero bytes and decodes back, and the same
//!    bytes read as a `NonNull<u32>` fault `.undefined`. Their Miri legs run
//!    without a Lean leg, since capture refuses taking the address of a local
//!    holding a `NonNull` and `transmute` to or from `NonNull`: reading
//!    `None: Option<NonNull<u32>>` as a `usize` gives `0`, and overwriting a
//!    `NonNull` struct field with `0usize` and then reading it is UB.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

/// Profile v2 definitions shared by the captured crate and the live Miri
/// crate.
const NON_NULL_V2_DEFS: &str = r#"
use core::ptr::NonNull;

pub struct Holder {
    nn: NonNull<u32>,
    tag: u32,
}

pub fn nn_roundtrip(v: u32) -> u32 {
    let mut x = v;
    let p = &raw mut x;
    let nn = unsafe { NonNull::new_unchecked(p) };
    let q = nn.cast::<u32>().as_ptr();
    unsafe { *q }
}

pub fn nn_from_addr(addr: u32) -> u32 {
    let p = addr as usize as *mut u32;
    let nn = unsafe { NonNull::new_unchecked(p) };
    if nn.as_ptr().is_null() { 1 } else { 0 }
}

pub fn nn_new_some(v: u32) -> u32 {
    let mut x = v;
    match NonNull::new(&raw mut x) {
        Some(nn) => unsafe { *nn.as_ptr() },
        None => 99,
    }
}

pub fn nn_new_addr(addr: u32) -> u32 {
    match NonNull::new(addr as usize as *mut u32) {
        Some(_) => 1,
        None => 0,
    }
}

pub fn nn_struct_field(v: u32) -> u32 {
    let mut x = v;
    let h = Holder { nn: unsafe { NonNull::new_unchecked(&raw mut x) }, tag: 5 };
    let y = unsafe { *h.nn.as_ptr() };
    y.wrapping_add(h.tag)
}

pub fn nn_option_size(v: u32) -> u32 {
    let a = core::mem::size_of::<Option<NonNull<u32>>>() as u32;
    let b = core::mem::size_of::<NonNull<u32>>() as u32;
    a.wrapping_mul(10).wrapping_add(b).wrapping_add(v)
}

pub fn nn_add(v: u32) -> u32 {
    let mut a = [v, v.wrapping_add(1), v.wrapping_add(2), v.wrapping_add(3)];
    let nn = unsafe { NonNull::new_unchecked((&raw mut a).cast::<u32>()) };
    let e = unsafe { nn.add(2) };
    unsafe { *e.as_ptr() }
}

pub fn nn_slice_from_raw_parts(v: u32) -> u32 {
    let mut a = [v, v.wrapping_add(1), v.wrapping_add(2)];
    let nn = unsafe { NonNull::new_unchecked((&raw mut a).cast::<u32>()) };
    let s: NonNull<[u32]> = NonNull::slice_from_raw_parts(nn, 3);
    let last = unsafe { s.cast::<u32>().add(2) };
    unsafe { *last.as_ptr() }
}
"#;

const NON_NULL_V2_MIRI_WRAPPERS: &str = r#"
pub fn miri_roundtrip_ok() -> u32 {
    nn_roundtrip(core::hint::black_box(7))
}

pub fn miri_dangling_addr_ok() -> u32 {
    nn_from_addr(core::hint::black_box(8))
}

pub fn miri_null_ub() -> u32 {
    nn_from_addr(core::hint::black_box(0))
}

pub fn miri_new_some() -> u32 {
    nn_new_some(core::hint::black_box(42))
}

pub fn miri_new_null_none() -> u32 {
    nn_new_addr(core::hint::black_box(0))
}

pub fn miri_new_addr_some() -> u32 {
    nn_new_addr(core::hint::black_box(8))
}

pub fn miri_struct_field() -> u32 {
    nn_struct_field(core::hint::black_box(37))
}

pub fn miri_option_size() -> u32 {
    nn_option_size(core::hint::black_box(0))
}

pub fn miri_add() -> u32 {
    nn_add(core::hint::black_box(40))
}

pub fn miri_slice_from_raw_parts() -> u32 {
    nn_slice_from_raw_parts(core::hint::black_box(40))
}
"#;

/// Profile v3 Tree Borrows definitions: every body holds a reference next to
/// a `NonNull` or raw pointer.
const NON_NULL_TB_DEFS: &str = r#"
use core::ptr::NonNull;

pub fn nn_as_ref(v: u32) -> u32 {
    let mut x = v;
    let nn = unsafe { NonNull::new_unchecked(&raw mut x) };
    let r: &u32 = unsafe { nn.as_ref() };
    *r
}

pub fn nn_as_mut(v: u32) -> u32 {
    let mut x = v;
    let mut nn = unsafe { NonNull::new_unchecked(&raw mut x) };
    let r: &mut u32 = unsafe { nn.as_mut() };
    *r = r.wrapping_add(2);
    x
}

pub fn nn_eq(v: u32) -> u32 {
    let mut a = [v, v];
    let p = (&raw mut a).cast::<u32>();
    let n1 = unsafe { NonNull::new_unchecked(p) };
    let n2 = unsafe { NonNull::new_unchecked(p) };
    let n3 = unsafe { n1.add(1) };
    let same = n1 == n2;
    let differ = n1 == n3;
    if same && !differ { v } else { 0 }
}

pub fn ptr_const_as_ref(v: u32) -> u32 {
    let x = v;
    let p: *const u32 = &raw const x;
    match unsafe { p.as_ref() } {
        Some(r) => *r,
        None => 99,
    }
}

pub fn ptr_const_as_ref_addr(addr: u32) -> u32 {
    let p = addr as usize as *const u32;
    match unsafe { p.as_ref() } {
        Some(_) => 1,
        None => 0,
    }
}

pub fn ptr_mut_as_ref(v: u32) -> u32 {
    let mut x = v;
    let p: *mut u32 = &raw mut x;
    match unsafe { p.as_ref() } {
        Some(r) => *r,
        None => 99,
    }
}

pub fn ptr_mut_as_mut(v: u32) -> u32 {
    let mut x = v;
    let p: *mut u32 = &raw mut x;
    if let Some(r) = unsafe { p.as_mut() } {
        *r = r.wrapping_add(2);
    }
    x
}

pub fn ptr_mut_as_mut_addr(addr: u32) -> u32 {
    let p = addr as usize as *mut u32;
    match unsafe { p.as_mut() } {
        Some(_) => 1,
        None => 0,
    }
}
"#;

/// Miri-only null-niche probes, paired with `DIRECT_NICHE_THEOREMS`: capture
/// refuses both bodies (`Rvalue::AddressOf` on a local holding a `NonNull`).
const NON_NULL_NICHE_MIRI_ONLY: &str = r#"
pub struct NnBox {
    nn: NonNull<u32>,
}

#[allow(useless_ptr_null_checks)]
pub fn nn_null_field_ub(v: u32) -> u32 {
    let mut x = v;
    let mut h = NnBox { nn: unsafe { NonNull::new_unchecked(&raw mut x) } };
    let p = (&raw mut h).cast::<usize>();
    unsafe { *p = 0 };
    let nn = h.nn;
    if nn.as_ptr().is_null() { 1 } else { 0 }
}

pub fn opt_nn_none_bytes(v: u32) -> u32 {
    let o: Option<NonNull<u32>> = None;
    let p = (&raw const o).cast::<usize>();
    (unsafe { *p } as u32).wrapping_add(v)
}

pub fn miri_null_field_ub() -> u32 {
    nn_null_field_ub(core::hint::black_box(42))
}

pub fn miri_none_bytes_zero() -> u32 {
    opt_nn_none_bytes(core::hint::black_box(0))
}
"#;

const NON_NULL_TB_MIRI_WRAPPERS: &str = r#"
pub fn miri_tb_nn_as_ref() -> u32 {
    nn_as_ref(core::hint::black_box(42))
}

pub fn miri_tb_nn_as_mut() -> u32 {
    nn_as_mut(core::hint::black_box(40))
}

pub fn miri_tb_nn_eq() -> u32 {
    nn_eq(core::hint::black_box(42))
}

pub fn miri_tb_ptr_const_as_ref() -> u32 {
    ptr_const_as_ref(core::hint::black_box(42))
}

pub fn miri_tb_ptr_const_as_ref_null() -> u32 {
    ptr_const_as_ref_addr(core::hint::black_box(0))
}

pub fn miri_tb_ptr_const_as_ref_dangling_ub() -> u32 {
    ptr_const_as_ref_addr(core::hint::black_box(8))
}

pub fn miri_tb_ptr_mut_as_ref() -> u32 {
    ptr_mut_as_ref(core::hint::black_box(42))
}

pub fn miri_tb_ptr_mut_as_mut() -> u32 {
    ptr_mut_as_mut(core::hint::black_box(40))
}

pub fn miri_tb_ptr_mut_as_mut_null() -> u32 {
    ptr_mut_as_mut_addr(core::hint::black_box(0))
}

pub fn miri_tb_ptr_mut_as_mut_dangling_ub() -> u32 {
    ptr_mut_as_mut_addr(core::hint::black_box(8))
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

private noncomputable def isUbTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false
";

/// Direct theorems over the `Option<NonNull<u32>>` null niche
/// (`layoutOfTyV2`, `encodeValV2`, `decodeValV2`).
const DIRECT_NICHE_THEOREMS: &str = r#"
private def nnU32Ty : MirTy := .nonNull (.int .i32 false)

private def zeroPtrBytes : List AllocByte := List.replicate 8 (AllocByte.init 0 none)

private def isZeroNoProv : AllocByte → Bool
  | .init b none => b == 0
  | _ => false

private theorem direct_option_non_null_layout :
    (match layoutOfTyV2 (.option nnU32Ty), layoutOfTyV2 nnU32Ty with
     | some l, some n =>
       Nat.beq l.size 8 && Nat.beq l.alignLog2 3 &&
         Nat.beq n.size 8 && Nat.beq n.alignLog2 3
     | _, _ => false) = true := by decide +kernel

private theorem direct_option_non_null_none_encodes_null :
    (match encodeValV2 .little (.option nnU32Ty) (.optionVal none) with
     | .ok bs => Nat.beq bs.length 8 && bs.all isZeroNoProv
     | .error _ => false) = true := by decide +kernel

private theorem direct_option_non_null_null_decodes_none :
    (match decodeValV2 .little (.option nnU32Ty) zeroPtrBytes with
     | .ok (some (.optionVal none)) => true
     | _ => false) = true := by decide +kernel

private theorem direct_non_null_null_decode_ub :
    (match decodeValV2 .little nnU32Ty zeroPtrBytes with
     | .error .undefined => true
     | _ => false) = true := by decide +kernel
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

fn q_u32(x: u32) -> LeanQuery {
    LeanQuery { args: vec![s_u32(x)], caller_mem: vec![] }
}

#[derive(Clone, Copy)]
enum ProbeKind {
    /// Lean and Miri both return this `u32`.
    Ok(u32),
    /// Lean faults `.undefined`; Miri reports UB.
    Ub,
    /// Lean faults `.undefined`; Miri reports UB or aborts on the
    /// `NonNull::new_unchecked` precondition check.
    NullUb,
}

fn load_capture(capture_json: &std::path::Path) -> Value {
    serde_json::from_slice(&fs::read(capture_json).expect("read capture.json"))
        .expect("parse capture.json")
}

fn find_body<'a>(cap_doc: &'a Value, name: &str) -> &'a Value {
    cap_doc["program"]["bodies"]
        .as_array()
        .expect("bodies array")
        .iter()
        .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
        .unwrap_or_else(|| panic!("missing body {name}"))
}

/// The `op` objects of `body`'s `core_call` terminators whose `op.kind` is
/// `kind`.
fn core_call_ops<'a>(body: &'a Value, kind: &str) -> Vec<&'a Value> {
    body["blocks"]
        .as_array()
        .expect("blocks array")
        .iter()
        .filter(|blk| blk["terminator"]["kind"] == "core_call")
        .map(|blk| &blk["terminator"]["op"])
        .filter(|op| op["kind"] == kind)
        .collect()
}

/// Whether some JSON object nested in `v` has `"kind": kind`.
fn mentions_kind(v: &Value, kind: &str) -> bool {
    match v {
        Value::Object(m) => {
            m.get("kind").is_some_and(|k| k == kind) || m.values().any(|x| mentions_kind(x, kind))
        }
        Value::Array(a) => a.iter().any(|x| mentions_kind(x, kind)),
        _ => false,
    }
}

/// Require `body` to emit at least `min` `core_call`s of each `(kind,
/// mutability)` in `expected` (`mutability = None` skips the check).
fn assert_body_ops(cap_doc: &Value, name: &str, expected: &[(&str, Option<&str>, usize)]) {
    let body = find_body(cap_doc, name);
    for &(kind, mutability, min) in expected {
        let ops = core_call_ops(body, kind);
        let matching =
            ops.iter().filter(|op| mutability.is_none_or(|m| op["mutability"] == m)).count();
        assert!(
            matching >= min,
            "{name} must emit >= {min} `{kind}` core_call(s) with mutability {mutability:?}, \
             got {ops:?}"
        );
    }
}

/// Run the live Miri leg for `probes` and require agreement with the Lean
/// verdict pinned by the kernel-checked theorems.
fn run_miri_and_classify(
    env: &LiveV2Env,
    miri_src_path: &std::path::Path,
    probes: &[(&str, &str, LeanQuery, ProbeKind)],
    mirror_lag_tag: &str,
) {
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }),
                ),
                ProbeKind::Ub | ProbeKind::NullUb => (Expectation::Ub, None),
            };
            mk_miri_case(id, miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for NonNull probes");

    for (id, _, _, kind) in probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::Ok(v) => {
                let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: IntKind::U32,
                    bits: u128::from(v),
                }));
                let miri_leg = observed_to_leg(miri);
                // `tools/anneal-mir-eval` does not model `MirTy.nonNull` or the
                // `NonNull` core calls, so the optional mirror leg is not run.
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
            ProbeKind::Ub => {
                assert!(
                    matches!(miri, ObservedOutcome::UndefinedBehavior { .. }),
                    "{id}: Miri must report UB, got {miri:?}"
                );
            }
            ProbeKind::NullUb => {
                // With UB checks enabled, `assert_unsafe_precondition!` aborts
                // through `panic_nounwind`; otherwise the null `NonNull` is
                // an invalid value. The Lean theorem pins `.undefined`.
                assert!(
                    matches!(
                        miri,
                        ObservedOutcome::UndefinedBehavior { .. }
                            | ObservedOutcome::AbnormalAbort { .. }
                    ),
                    "{id}: Miri must reject the null NonNull, got {miri:?}"
                );
            }
        }
    }
}

#[test]
fn non_null_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-non-null-")
        .tempdir()
        .expect("create NonNull differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("non_null_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("non_null_v2.rs");
    fs::write(&src_path, NON_NULL_V2_DEFS).expect("write non_null_v2.rs");
    let selected = [
        "nn_roundtrip",
        "nn_from_addr",
        "nn_new_some",
        "nn_new_addr",
        "nn_struct_field",
        "nn_option_size",
        "nn_add",
        "nn_slice_from_raw_parts",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "non_null_v2", &src_path, &selected);

    let cap_doc = load_capture(&compiled.capture_json);
    assert!(mentions_kind(&cap_doc, "non_null"), "capture must use the `non_null` model type");
    for name in ["nn_roundtrip", "nn_from_addr"] {
        let calls = core_call_ops(find_body(&cap_doc, name), "non_null_new_unchecked").len();
        assert_eq!(calls, 1, "{name} must call non_null_new_unchecked once");
    }
    assert_body_ops(
        &cap_doc,
        "nn_roundtrip",
        &[("non_null_new_unchecked", None, 1), ("ptr_cast", Some("mut"), 2)],
    );
    assert_body_ops(&cap_doc, "nn_new_some", &[("non_null_new", None, 1)]);
    assert_body_ops(&cap_doc, "nn_new_addr", &[("non_null_new", None, 1)]);
    assert_body_ops(&cap_doc, "nn_struct_field", &[("non_null_new_unchecked", None, 1)]);
    assert_body_ops(&cap_doc, "nn_add", &[("ptr_add", Some("mut"), 1)]);
    assert_body_ops(
        &cap_doc,
        "nn_slice_from_raw_parts",
        &[("ptr_slice_from_raw_parts", Some("mut"), 1), ("ptr_add", Some("mut"), 1)],
    );

    let probes: [(&str, &str, LeanQuery, ProbeKind); 10] = [
        ("roundtrip_ok", "nn_roundtrip", q_u32(7), ProbeKind::Ok(7)),
        ("dangling_addr_ok", "nn_from_addr", q_u32(8), ProbeKind::Ok(0)),
        ("null_ub", "nn_from_addr", q_u32(0), ProbeKind::NullUb),
        ("new_some", "nn_new_some", q_u32(42), ProbeKind::Ok(42)),
        ("new_null_none", "nn_new_addr", q_u32(0), ProbeKind::Ok(0)),
        ("new_addr_some", "nn_new_addr", q_u32(8), ProbeKind::Ok(1)),
        ("struct_field", "nn_struct_field", q_u32(37), ProbeKind::Ok(42)),
        ("option_size", "nn_option_size", q_u32(0), ProbeKind::Ok(88)),
        ("add", "nn_add", q_u32(40), ProbeKind::Ok(42)),
        ("slice_from_raw_parts", "nn_slice_from_raw_parts", q_u32(40), ProbeKind::Ok(42)),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {bits} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0
            ),
            ProbeKind::Ub | ProbeKind::NullUb => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    batch_lean.push_str(DIRECT_NICHE_THEOREMS);
    env.check_lean_file(&cap_dir, &compiled.lean_path, "NonNullMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("non_null_miri.rs");
    fs::write(
        &miri_src_path,
        format!("{NON_NULL_V2_DEFS}\n{NON_NULL_V2_MIRI_WRAPPERS}\n{NON_NULL_NICHE_MIRI_ONLY}"),
    )
    .expect("write Miri source");
    run_miri_and_classify(&env, &miri_src_path, &probes, "mir_eval_non_null_op_lag");

    // Miri-only legs of the null niche; the Lean legs are the direct
    // `DIRECT_NICHE_THEOREMS` above (`None` encodes as 8 provenance-free zero
    // bytes; those bytes read as a `NonNull<u32>` fault `.undefined`).
    let niche_cases = [
        mk_miri_case(
            "none_bytes_zero",
            &miri_src_path,
            "miri_none_bytes_zero",
            Expectation::Pass,
            Some(MirValue::Int { int_kind: IntKind::U32, bits: 0 }),
        ),
        mk_miri_case("null_field_ub", &miri_src_path, "miri_null_field_ub", Expectation::Ub, None),
    ];
    let niche = env
        .miri_session
        .run_cases(&niche_cases)
        .expect("execute live Miri batch for NonNull niche probes");
    assert_eq!(
        observed_to_leg(&niche["none_bytes_zero"]),
        LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind: IntKind::U32, bits: 0 })),
        "Miri must read `None: Option<NonNull<u32>>` as 8 zero bytes"
    );
    assert!(
        matches!(niche["null_field_ub"], ObservedOutcome::UndefinedBehavior { .. }),
        "Miri must reject reading a null `NonNull` field, got {:?}",
        niche["null_field_ub"]
    );
}

#[test]
fn non_null_tb_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-non-null-tb-")
        .tempdir()
        .expect("create NonNull TB differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("non_null_tb_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("non_null_tb_v3.rs");
    fs::write(&src_path, NON_NULL_TB_DEFS).expect("write non_null_tb_v3.rs");
    let selected = [
        "nn_as_ref",
        "nn_as_mut",
        "nn_eq",
        "ptr_const_as_ref",
        "ptr_const_as_ref_addr",
        "ptr_mut_as_ref",
        "ptr_mut_as_mut",
        "ptr_mut_as_mut_addr",
    ];
    let compiled = env.capture_and_compile_v3_tb(&cap_dir, "non_null_tb_v3", &src_path, &selected);

    let cap_doc = load_capture(&compiled.capture_json);
    assert!(mentions_kind(&cap_doc, "non_null"), "capture must use the `non_null` model type");
    assert_body_ops(&cap_doc, "nn_as_ref", &[("non_null_as_ref", Some("shared"), 1)]);
    assert_body_ops(&cap_doc, "nn_as_mut", &[("non_null_as_ref", Some("mut"), 1)]);
    assert_body_ops(&cap_doc, "nn_eq", &[("non_null_eq", None, 2), ("ptr_add", Some("mut"), 1)]);
    for (name, ptr_mut, ref_mut) in [
        ("ptr_const_as_ref", "shared", "shared"),
        ("ptr_const_as_ref_addr", "shared", "shared"),
        ("ptr_mut_as_ref", "mut", "shared"),
        ("ptr_mut_as_mut", "mut", "mut"),
        ("ptr_mut_as_mut_addr", "mut", "mut"),
    ] {
        let ops = core_call_ops(find_body(&cap_doc, name), "ptr_as_ref");
        assert!(
            ops.iter().any(|op| op["ptr_mutability"] == ptr_mut && op["ref_mutability"] == ref_mut),
            "{name} must emit ptr_as_ref({ptr_mut}, {ref_mut}), got {ops:?}"
        );
    }

    let probes: [(&str, &str, LeanQuery, ProbeKind); 10] = [
        ("tb_nn_as_ref", "nn_as_ref", q_u32(42), ProbeKind::Ok(42)),
        ("tb_nn_as_mut", "nn_as_mut", q_u32(40), ProbeKind::Ok(42)),
        ("tb_nn_eq", "nn_eq", q_u32(42), ProbeKind::Ok(42)),
        ("tb_ptr_const_as_ref", "ptr_const_as_ref", q_u32(42), ProbeKind::Ok(42)),
        ("tb_ptr_const_as_ref_null", "ptr_const_as_ref_addr", q_u32(0), ProbeKind::Ok(0)),
        ("tb_ptr_const_as_ref_dangling_ub", "ptr_const_as_ref_addr", q_u32(8), ProbeKind::Ub),
        ("tb_ptr_mut_as_ref", "ptr_mut_as_ref", q_u32(42), ProbeKind::Ok(42)),
        ("tb_ptr_mut_as_mut", "ptr_mut_as_mut", q_u32(40), ProbeKind::Ok(42)),
        ("tb_ptr_mut_as_mut_null", "ptr_mut_as_mut_addr", q_u32(0), ProbeKind::Ok(0)),
        ("tb_ptr_mut_as_mut_dangling_ub", "ptr_mut_as_mut_addr", q_u32(8), ProbeKind::Ub),
    ];

    let mut batch_lean = format!("{BATCH_TB_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalarTb {} {bits} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0
            ),
            ProbeKind::Ub | ProbeKind::NullUb => {
                format!("isUbTb (runCaseTb prog_{func} {q_lit})")
            }
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "NonNullTbMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("non_null_tb_miri.rs");
    fs::write(&miri_src_path, format!("{NON_NULL_TB_DEFS}\n{NON_NULL_TB_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    run_miri_and_classify(&env, &miri_src_path, &probes, "mir_eval_profile_v3_tb_lag");
}
