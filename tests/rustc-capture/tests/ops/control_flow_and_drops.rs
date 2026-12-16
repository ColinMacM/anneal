// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Panic strategies, format_args erasure, unwind/cleanup handling, and drop
//! glue.

use crate::common::*;

#[test]
fn cleanup_blocks_are_refused_before_local_types() {
    // Non-Rust ABI (`extern "C"`) exports refuse cleanup blocks before local
    // type translation even when a local has an unsupported union-with-Drop
    // type; checking blocks first reports the cleanup block.
    let source = b"pub union Guard { _x: u8 }\n\
        impl Drop for Guard { fn drop(&mut self) {} }\n\
        pub fn callee() {}\n\
        pub extern \"C\" fn selected() { let _guard = Guard { _x: 0 }; callee(); }\n";
    let fixture = Capture::new(source);
    let output =
        fixture.selected_command().arg("--allow-foreign-exports").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("cleanup block bb"), "{failure}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn nostd_nomain_binary_selected_unit_captures_panic_handler_and_diverging_call() {
    let nostd_src = br#"#![no_std]
#![no_main]

use core::panic::PanicInfo;

unsafe extern "C" {
    fn zx_process_exit(code: i32) -> !;
}

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    unsafe { zx_process_exit(1) }
}

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    unsafe { zx_process_exit(0) }
}

#[inline(never)]
fn loop_forever() -> ! {
    loop {}
}

pub unsafe fn guarded_exit(x: u64) -> u64 {
    if x == 0 {
        unsafe { zx_process_exit(1) }
    }
    x
}

pub unsafe fn guarded_local_diverge(flag: bool) -> u64 {
    if flag {
        42
    } else {
        loop_forever()
    }
}

pub fn spin_never() -> ! {
    loop {}
}
"#;

    // 1. Selected function with diverging foreign `-> !` call compiles and
    // captures under `--crate-type=bin --panic=abort`, emitting `.unsupported`
    // for `target: None`.
    let fixture = Capture::new(nostd_src);
    let output = fixture
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=guarded_exit"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest_raw = std::fs::read_to_string(fixture.output.join("capture.json")).unwrap();
    let manifest: serde_json::Value = serde_json::from_str(&manifest_raw).unwrap();
    assert_eq!(manifest["configuration"]["crate_type"], "bin");
    assert_eq!(manifest["configuration"]["panic"], "abort");
    assert_eq!(manifest["program"]["panic"], "abort");
    assert_eq!(manifest["program"]["has_local_panic_handler"], true);
    let lean_path = fixture.output.join("Captured.lean");
    let lean_src = std::fs::read_to_string(&lean_path).unwrap();
    assert!(
        lean_src.contains("hasLocalPanicHandler := true"),
        "expected crate-local #[panic_handler] to emit hasLocalPanicHandler := true:\n{lean_src}"
    );
    assert!(
        lean_src.contains("Trusted.MirAst.TerminatorKind.unsupported"),
        "expected diverging `-> !` call to emit TerminatorKind.unsupported:\n{lean_src}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // 2. Selected function calling a local `-> !` helper also lowers
    // `target: None` cleanly without accepting returning calls.
    let local_div_fixture = Capture::new(nostd_src);
    let local_div_out = local_div_fixture
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=guarded_local_diverge"])
        .output()
        .unwrap();
    assert!(local_div_out.status.success(), "{local_div_out:?}");
    compile_captured_lean_if_trusted_sources_present(
        &local_div_fixture.output.join("Captured.lean"),
    );

    // 3. Selected function returning `!` (`MirTy.never`) captures cleanly.
    let spin_fixture = Capture::new(nostd_src);
    let spin_out = spin_fixture
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=spin_never"])
        .output()
        .unwrap();
    assert!(spin_out.status.success(), "{spin_out:?}");
    compile_captured_lean_if_trusted_sources_present(&spin_fixture.output.join("Captured.lean"));

    // 4. Selecting `_start` (`no_mangle` + `extern "C"`) or `panic`
    // (`&PanicInfo`) must still fail closed.
    for forbidden_root in ["_start", "panic"] {
        let bad_sel = Capture::new(nostd_src);
        let bad_out = bad_sel
            .command()
            .args(["--crate-type=bin", "--panic=abort", &format!("--select={forbidden_root}")])
            .output()
            .unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{forbidden_root}: {bad_out:?}");
        let failure = status(&bad_out);
        assert_eq!(failure["status"], "unsupported", "{failure}");
        bad_sel.assert_no_capture_artifacts();
    }

    // 5. Whole-crate mode refuses the `#![no_std]` binary crate because
    // `#[panic_handler]` (`PanicImpl`), `ForeignMod`, and `_start`
    // ABI/`no_mangle` are excluded from crate scope.
    let crate_bad = Capture::new(nostd_src);
    let crate_out = crate_bad
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert_eq!(crate_out.status.code(), Some(1), "{crate_out:?}");
    let crate_status = status(&crate_out);
    assert_eq!(crate_status["status"], "unsupported");
    assert!(
        crate_status.to_string().contains("PanicImpl"),
        "expected PanicImpl whole-crate refusal, got {crate_status}"
    );
    crate_bad.assert_no_capture_artifacts();

    // 6. Omitting `--panic=abort` defaults to `--panic=unwind` and fails
    // closed.
    let unwind_bad = Capture::new(nostd_src);
    let unwind_out =
        unwind_bad.command().args(["--crate-type=bin", "--select=guarded_exit"]).output().unwrap();
    assert_eq!(unwind_out.status.code(), Some(1), "{unwind_out:?}");
    assert_eq!(status(&unwind_out)["status"], "compiler_failed");
    unwind_bad.assert_no_capture_artifacts();
}

#[test]
fn unwind_actions_on_asserts_and_core_calls_are_captured_not_normalized() {
    let source = b"\
        pub fn div(a: u64, b: u64) -> u64 { a / b }\n\
        pub unsafe fn bump(p: *const u8) -> *const u8 { unsafe { p.add(1) } }\n";
    for (panic, expected, absent) in [
        ("--panic=abort", "UnwindAction.unreachable", "UnwindAction.continue_"),
        ("--panic=unwind", "UnwindAction.continue_", "UnwindAction.unreachable"),
    ] {
        let fixture = Capture::new(source);
        let output = fixture.command().args([panic, "--scope=crate"]).output().unwrap();
        assert!(
            output.status.success(),
            "{panic}: capture should succeed:\n{}\n{}",
            stdout(&output),
            stderr(&output)
        );
        let lean = std::fs::read_to_string(fixture.output.join("Captured.lean")).unwrap();
        let manifest = fixture.manifest();
        let manifest_text = manifest.to_string();
        // Each rendered terminator ends with its `UnwindAction`, and no
        // operand or place renders one, so the first `UnwindAction` after the
        // terminator constructor belongs to that terminator.
        for kind in ["TerminatorKind.assert", "TerminatorKind.coreCall"] {
            let start = lean.find(kind).unwrap_or_else(|| panic!("{panic}: no {kind} in\n{lean}"));
            let rest = &lean[start..];
            let unwind = rest.find("UnwindAction.").map(|at| &rest[at..]).unwrap();
            assert!(unwind.starts_with(expected), "{panic}: {kind} lacks {expected}: {rest}");
        }
        assert!(!lean.contains(absent), "{panic}: unexpected {absent} in\n{lean}");
        let unwind_json = expected.trim_start_matches("UnwindAction.").trim_end_matches('_');
        assert!(
            manifest_text.contains(&format!("\"unwind\":\"{unwind_json}\"")),
            "{panic}: manifest lacks unwind {unwind_json}: {manifest_text}"
        );
    }
}

#[test]
fn captures_panic_strategy_and_assert_unwind_action() {
    let source = b"pub fn selected(a: usize, b: usize) -> usize {\n\
                       a / b\n\
                   }\n";

    let unwind_fix = Capture::new(source);
    let unwind_out = unwind_fix.selected_command().output().unwrap();
    assert!(unwind_out.status.success(), "{unwind_out:?}");
    let unwind_manifest = unwind_fix.manifest();
    assert_eq!(unwind_manifest["program"]["mir_profile_version"], 1);
    assert_eq!(unwind_manifest["program"]["panic"], "unwind");
    assert_eq!(unwind_manifest["program"]["has_local_panic_handler"], false);
    let unwind_lean_path = unwind_fix.output.join("Captured.lean");
    let unwind_lean = std::fs::read_to_string(&unwind_lean_path).unwrap();
    assert!(
        unwind_lean.contains("panicStrategy := Trusted.MirAst.PanicStrategy.unwind"),
        "{unwind_lean}"
    );
    assert!(unwind_lean.contains("hasLocalPanicHandler := false"), "{unwind_lean}");
    assert!(unwind_lean.contains("Trusted.MirAst.UnwindAction.continue_"), "{unwind_lean}");
    assert!(!unwind_lean.contains("Trusted.MirAst.UnwindAction.unreachable"), "{unwind_lean}");
    compile_captured_lean_if_trusted_sources_present(&unwind_lean_path);

    let abort_fix = Capture::new(source);
    let abort_out = abort_fix.selected_command().arg("--panic=abort").output().unwrap();
    assert!(abort_out.status.success(), "{abort_out:?}");
    let abort_manifest = abort_fix.manifest();
    assert_eq!(abort_manifest["program"]["mir_profile_version"], 1);
    assert_eq!(abort_manifest["program"]["panic"], "abort");
    assert_eq!(abort_manifest["program"]["has_local_panic_handler"], false);
    let abort_lean_path = abort_fix.output.join("Captured.lean");
    let abort_lean = std::fs::read_to_string(&abort_lean_path).unwrap();
    assert!(
        abort_lean.contains("panicStrategy := Trusted.MirAst.PanicStrategy.abort"),
        "{abort_lean}"
    );
    assert!(abort_lean.contains("hasLocalPanicHandler := false"), "{abort_lean}");
    assert!(abort_lean.contains("Trusted.MirAst.UnwindAction.unreachable"), "{abort_lean}");
    assert!(!abort_lean.contains("Trusted.MirAst.UnwindAction.continue_"), "{abort_lean}");
    compile_captured_lean_if_trusted_sources_present(&abort_lean_path);

    // A `#![no_std]` binary with a crate-local `#[panic_handler]` records
    // `has_local_panic_handler = true` so Lean keeps failing `Assert`s
    // fail-closed as `.fault .unsupported` even under `--panic=abort`.
    let nostd_div = br#"#![no_std]
#![no_main]

use core::panic::PanicInfo;

#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    loop {}
}

pub fn div_u64(a: u64, b: u64) -> u64 {
    a / b
}
"#;
    let nostd_fix = Capture::new(nostd_div);
    let nostd_out = nostd_fix
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=div_u64"])
        .output()
        .unwrap();
    assert!(nostd_out.status.success(), "{nostd_out:?}");
    let nostd_manifest = nostd_fix.manifest();
    assert_eq!(nostd_manifest["program"]["mir_profile_version"], 1);
    assert_eq!(nostd_manifest["program"]["panic"], "abort");
    assert_eq!(nostd_manifest["program"]["has_local_panic_handler"], true);
    let nostd_lean_path = nostd_fix.output.join("Captured.lean");
    let nostd_lean = std::fs::read_to_string(&nostd_lean_path).unwrap();
    assert!(
        nostd_lean.contains("panicStrategy := Trusted.MirAst.PanicStrategy.abort"),
        "{nostd_lean}"
    );
    assert!(nostd_lean.contains("hasLocalPanicHandler := true"), "{nostd_lean}");
    compile_captured_lean_if_trusted_sources_present(&nostd_lean_path);
}

#[test]
fn captures_static_str_core_panicking_calls_and_erases_panic_fmt() {
    let positive = br#"#![no_std]
pub fn assert_plain(c: bool) {
    assert!(c);
}
pub fn panic_plain() -> u32 {
    panic!();
}
pub fn unreachable_branch(c: bool) -> u32 {
    if c { 1 } else { unreachable!() }
}
pub fn ebpf_insn_new(code: u8, dst: u8, src: u8, offset: i16, imm: i32) -> u64 {
    assert!(dst < 16);
    assert!(src < 16);
    (code as u64)
        | ((dst as u64) << 8)
        | ((src as u64) << 12)
        | ((offset as u16 as u64) << 16)
        | ((imm as u32 as u64) << 32)
}
"#;
    let fix = Capture::new(positive);
    let out = fix.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let manifest = fix.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2);
    assert_eq!(manifest["program"]["panic"], "abort");
    let lean_path = fix.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    let panic_count = lean.matches("Trusted.MirAst.CoreCallOp.panicAbort [").count();
    assert_eq!(
        panic_count, 5,
        "expected all 5 static-&str panic/assert calls to lower to CoreCallOp.panicAbort:\n{lean}"
    );
    assert!(
        lean.contains("Trusted.MirAst.MirTy.str")
            && lean.contains("Trusted.MirAst.ConstLit.rodataRef")
            && !lean.contains("TerminatorKind.unsupported"),
        "static-&str core::panicking calls must preserve their &str rodataRef operand:\n{lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    // Rust 2015 `panic!("boom")` expands directly to
    // `core::panicking::panic("boom")` with a non-default `&'static str`
    // literal, exercising UTF-8 byte capture on arbitrary static messages.
    let panic_2015 = br#"#![no_std]
pub fn panic_2015_boom() -> u32 {
    panic!("boom");
}
"#;
    let fix_2015 = Capture::new(panic_2015);
    let out_2015 = fix_2015
        .command()
        .args(["--edition=2015", "--panic=abort", "--scope=crate"])
        .output()
        .unwrap();
    assert!(out_2015.status.success(), "{out_2015:?}");
    let lean_2015_path = fix_2015.output.join("Captured.lean");
    let lean_2015 = std::fs::read_to_string(&lean_2015_path).unwrap();
    assert!(
        lean_2015.contains("Trusted.MirAst.CoreCallOp.panicAbort [")
            && lean_2015.contains("RodataByte.init 98")
            && lean_2015.contains("RodataByte.init 109")
            && lean_2015.contains("(some 4)"),
        "expected 4-byte \"boom\" rodataRef &str operand:\n{lean_2015}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_2015_path);

    // Shared `&str` and mutable `&mut str` are admitted as Profile v2
    // parameter/local types (raw `*const str` / `*mut str` are covered in
    // `raw_str_pointer_casts_capture`), while `Box<str>` fails closed.
    let str_local_src = br#"#![no_std]
pub fn str_id<'a>(s: &'a str) -> &'a str {
    s
}
pub fn mut_str_id<'a>(s: &'a mut str) -> &'a mut str {
    s
}
"#;
    let str_local_fix = Capture::new(str_local_src);
    let str_local_out =
        str_local_fix.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        str_local_out.status.success(),
        "&str and &mut str parameter/local must capture cleanly:\n{}\n{}",
        stdout(&str_local_out),
        stderr(&str_local_out)
    );
    let str_local_lean_path = str_local_fix.output.join("Captured.lean");
    let str_local_lean = std::fs::read_to_string(&str_local_lean_path).unwrap();
    assert!(
        str_local_lean.contains(
            "Trusted.MirAst.MirTy.ref \
             Trusted.MirAst.Mutability.shared Trusted.MirAst.MirTy.str"
        ) && str_local_lean.contains(
            "Trusted.MirAst.MirTy.ref \
             Trusted.MirAst.Mutability.mut Trusted.MirAst.MirTy.str"
        ),
        "{str_local_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&str_local_lean_path);

    for (label, bad_str_src) in [
        ("box_str", &b"pub fn f(s: Box<str>) -> usize { s.len() }\n"[..]),
    ] {
        let bad_fix = Capture::new(bad_str_src);
        let bad_out = bad_fix.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
        assert!(!bad_out.status.success(), "{label} must fail closed at capture: {bad_out:?}");
    }

    // Rust 2021 `panic!("boom")` and custom `assert!(c, "msg")` build their
    // literal message with `fmt::Arguments::from_str` and lower to
    // `CoreCallOp.panicAbort` under `--panic=abort`, while runtime formatted
    // `assert!(c, "x={}", x)` still erases its formatting tail to
    // `TerminatorKind.unsupported` and non-panic `format_args!` still fails
    // closed on `core::fmt::Arguments`.
    for (label, src, aborts) in [
        ("assert_custom_msg", &b"pub fn f(c: bool) { assert!(c, \"bad cond\"); }\n"[..], true),
        ("panic_2021_msg", &b"pub fn f() -> u32 { panic!(\"boom\") }\n"[..], true),
        (
            "assert_runtime_fmt",
            &b"pub fn f(c: bool, x: u32) { assert!(c, \"x={}\", x); }\n"[..],
            false,
        ),
    ] {
        let fmt_fix = Capture::new(src);
        let fmt_out = fmt_fix.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
        assert!(
            fmt_out.status.success(),
            "{label} must capture cleanly:\n{}\n{}",
            stdout(&fmt_out),
            stderr(&fmt_out)
        );
        let fmt_lean = fmt_fix.lean_source();
        assert_eq!(
            (
                fmt_lean.contains("CoreCallOp.panicAbort"),
                fmt_lean.contains("TerminatorKind.unsupported")
            ),
            (aborts, !aborts),
            "{label}: unexpected panic lowering:\n{fmt_lean}"
        );
    }

    let non_panic_fmt = br#"pub fn f(x: u32) -> bool {
    let _args = core::format_args!("x={}", x);
    true
}
"#;
    let non_panic_fix = Capture::new(non_panic_fmt);
    let non_panic_out =
        non_panic_fix.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        !non_panic_out.status.success(),
        "non-panic format_args! must fail closed at capture: {non_panic_out:?}"
    );
    assert!(
        status(&non_panic_out).to_string().contains("Arguments"),
        "non-panic format_args! must refuse core::fmt::Arguments local: {:?}",
        status(&non_panic_out)
    );

    // Local spoof of `core::panicking::panic` must never lower to
    // `CoreCallOp.panicAbort`. The spoof takes the same `&'static str`
    // operand as the real function, so only the sysroot-`core` callee pinning
    // (not the operand-type check) can reject it.
    let spoof = br#"#![no_std]
mod core {
    pub mod panicking {
        pub fn panic(_msg: &'static str) -> ! {
            loop {}
        }
    }
}
pub fn call_spoof(c: bool) {
    if !c {
        self::core::panicking::panic("spoof");
    }
}
"#;
    let spoof_fix = Capture::new(spoof);
    let spoof_out =
        spoof_fix.command().args(["--panic=abort", "--select=call_spoof"]).output().unwrap();
    assert!(spoof_out.status.success(), "{spoof_out:?}");
    let spoof_lean = spoof_fix.lean_source();
    assert!(
        !spoof_lean.contains("CoreCallOp.panicAbort")
            && spoof_lean.contains("TerminatorKind.unsupported"),
        "local core::panicking spoof must stay TerminatorKind.unsupported:\n{spoof_lean}"
    );

    // Under default `--panic=unwind` without a local `#[panic_handler]`,
    // `core::panicking::panic` and literal-`&str` `panic_fmt` lower to
    // `CoreCallOp.panicAbort` (routing to Profile v2 so panics follow their
    // unwind edges), while formatted `assert!(c, "bad cond: {x}")` still erases
    // its diverging formatting tail to `TerminatorKind.unsupported`.
    let unwind_plain = br#"#![no_std]
fn helper(x: u32) -> u32 {
    x.wrapping_add(1)
}
pub fn assert_plain_unwind(c: bool, x: u32) -> u32 {
    assert!(c);
    helper(x)
}
pub fn unreachable_unwind(c: bool, x: u32) -> u32 {
    if c { helper(x) } else { unreachable!() }
}
pub fn panic_plain_unwind() -> u32 {
    panic!();
}
"#;
    let unwind_fix = Capture::new(unwind_plain);
    let unwind_out = unwind_fix.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        unwind_out.status.success(),
        "crate with intra-crate calls + panic/unreachable must capture as \
         Profile v2 under --panic=unwind:\n{}\n{}",
        stdout(&unwind_out),
        stderr(&unwind_out)
    );
    let unwind_manifest = unwind_fix.manifest();
    assert_eq!(unwind_manifest["program"]["mir_profile_version"], 2, "{unwind_manifest}");
    assert_eq!(unwind_manifest["program"]["panic"], "unwind", "{unwind_manifest}");
    let unwind_lean_path = unwind_fix.output.join("Captured.lean");
    let unwind_lean = std::fs::read_to_string(&unwind_lean_path).unwrap();
    assert!(
        unwind_lean.contains("CoreCallOp.panicAbort"),
        "unwind capture must lower core::panicking::panic to CoreCallOp.panicAbort:\n{unwind_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&unwind_lean_path);

    let unwind_lit_fmt = br#"#![no_std]
pub fn assert_msg(c: bool) {
    assert!(c, "bad cond");
}
"#;
    let unwind_lit_fix = Capture::new(unwind_lit_fmt);
    let unwind_lit_out = unwind_lit_fix.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        unwind_lit_out.status.success(),
        "assert!(c, \"msg\") under --panic=unwind must capture:\n{}\n{}",
        stdout(&unwind_lit_out),
        stderr(&unwind_lit_out)
    );
    let unwind_lit_lean = unwind_lit_fix.lean_source();
    assert!(
        unwind_lit_lean.contains("CoreCallOp.panicAbort"),
        "literal-message assert under --panic=unwind must lower to CoreCallOp.panicAbort:\n{unwind_lit_lean}"
    );

    let unwind_fmt = br#"#![no_std]
pub fn assert_msg_fmt(c: bool, x: u32) {
    assert!(c, "bad cond: {x}");
}
"#;
    let unwind_fmt_fix = Capture::new(unwind_fmt);
    let unwind_fmt_out = unwind_fmt_fix.command().args(["--scope=crate"]).output().unwrap();
    assert!(
        unwind_fmt_out.status.success(),
        "formatted assert!(c, \"...: {{x}}\") under --panic=unwind must erase its formatting tail:\n{}\n{}",
        stdout(&unwind_fmt_out),
        stderr(&unwind_fmt_out)
    );
    let unwind_fmt_lean = unwind_fmt_fix.lean_source();
    assert!(
        !unwind_fmt_lean.contains("CoreCallOp.panicAbort")
            && unwind_fmt_lean.contains("TerminatorKind.unsupported"),
        "formatted assert under --panic=unwind must stay TerminatorKind.unsupported:\n{unwind_fmt_lean}"
    );

    // A `#![no_std]` binary with a crate-local `#[panic_handler]` also keeps
    // `core::panicking::*` calls unlowered under `--panic=abort`, preserving
    // Profile v1 for intra-crate calls while erasing diverging panic tails.
    let lh_v1 = br#"#![no_std]
#![no_main]
use core::panic::PanicInfo;
#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    loop {}
}
fn helper(x: u32) -> u32 {
    x.wrapping_add(1)
}
pub fn assert_plain_lh(c: bool, x: u32) -> u32 {
    assert!(c);
    helper(x)
}
"#;
    let lh_v1_fix = Capture::new(lh_v1);
    let lh_v1_out = lh_v1_fix
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=assert_plain_lh"])
        .output()
        .unwrap();
    assert!(
        lh_v1_out.status.success(),
        "local #[panic_handler] crate with intra-crate call + assert!(c) \
         must stay Profile v1:\n{}\n{}",
        stdout(&lh_v1_out),
        stderr(&lh_v1_out)
    );
    let lh_v1_manifest = lh_v1_fix.manifest();
    assert_eq!(lh_v1_manifest["program"]["mir_profile_version"], 1, "{lh_v1_manifest}");
    assert_eq!(lh_v1_manifest["program"]["has_local_panic_handler"], true, "{lh_v1_manifest}");
    let lh_v1_lean_path = lh_v1_fix.output.join("Captured.lean");
    let lh_v1_lean = std::fs::read_to_string(&lh_v1_lean_path).unwrap();
    assert!(
        !lh_v1_lean.contains("CoreCallOp.panicAbort")
            && lh_v1_lean.contains("TerminatorKind.unsupported"),
        "local #[panic_handler] capture must keep core::panicking calls unlowered:\n{lh_v1_lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&lh_v1_lean_path);

    let lh_fmt = br#"#![no_std]
#![no_main]
use core::panic::PanicInfo;
#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! {
    loop {}
}
pub fn assert_msg_lh(c: bool) {
    assert!(c, "bad cond");
}
"#;
    let lh_fmt_fix = Capture::new(lh_fmt);
    let lh_fmt_out = lh_fmt_fix
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=assert_msg_lh"])
        .output()
        .unwrap();
    assert!(
        lh_fmt_out.status.success(),
        "assert!(c, \"msg\") with local #[panic_handler] must erase its formatting tail:\n{}\n{}",
        stdout(&lh_fmt_out),
        stderr(&lh_fmt_out)
    );
    let lh_fmt_lean = lh_fmt_fix.lean_source();
    assert!(
        !lh_fmt_lean.contains("CoreCallOp.panicAbort")
            && lh_fmt_lean.contains("TerminatorKind.unsupported"),
        "local #[panic_handler] formatted assert must stay TerminatorKind.unsupported:\n{lh_fmt_lean}"
    );
}

#[test]
fn profile_v2_captures_no_drop_glue_drop_terminators_in_instantiations() {
    let src = b"extern crate alloc;\n\
                pub fn consume<T>(_x: T) {}\n";
    // Under `panic=abort`, `!needs_drop::<u8>()` elides the generic body's
    // `Drop` terminator directly to `Goto`, keeping `consume::<u8>` free of
    // `TerminatorKind.drop` (and in Profile v1).
    let cap = Capture::new(src);
    let out = cap
        .command()
        .arg("--panic=abort")
        .arg("--instantiate")
        .arg(r#"{"path":"consume","args":["u8"]}"#)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "no-drop-glue Drop capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.TerminatorKind.goto"), "{lean}");
    assert!(!lean.contains("Trusted.MirAst.TerminatorKind.drop"), "{lean}");

    // A type with real drop glue (`Vec<u8>`) still lowers to
    // `TerminatorKind.drop` and preserves `UnwindAction.unreachable` under
    // `panic=abort`.
    let cap_vec = Capture::new(src);
    let out_vec = cap_vec
        .command()
        .arg("--panic=abort")
        .arg("--instantiate")
        .arg(r#"{"path":"consume","args":["alloc::vec::Vec<u8, alloc::alloc::Global>"]}"#)
        .output()
        .unwrap();
    assert!(
        out_vec.status.success(),
        "Vec<u8> Drop capture should succeed:\n{}\n{}",
        stdout(&out_vec),
        stderr(&out_vec)
    );
    let lean_vec = std::fs::read_to_string(cap_vec.output.join("Captured.lean")).unwrap();
    assert!(lean_vec.contains("Trusted.MirAst.TerminatorKind.drop"), "{lean_vec}");
    assert!(lean_vec.contains("1 Trusted.MirAst.UnwindAction.unreachable)"), "{lean_vec}");
    assert!(!lean_vec.contains("Trusted.MirAst.UnwindAction.continue_"), "{lean_vec}");

    // A body that drops a `Box` whose pointee has a custom `Drop` impl is
    // refused fail-closed (`Vec`/`Box` drop glue cannot invoke user `Drop`).
    let bad = Capture::new(
        b"extern crate alloc;\n\
          pub struct Guard(pub u8);\n\
          impl Drop for Guard { fn drop(&mut self) {} }\n\
          pub fn selected(_b: alloc::boxed::Box<Guard>) {}\n",
    );
    let out = bad.selected_command().arg("--panic=abort").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("Drop of Vec/Box with user Drop impl"),
        "{failure}"
    );
    bad.assert_no_capture_artifacts();
}

/// A local that no statement, terminator, or debuginfo entry mentions is
/// unobservable, so capture keeps it with type `()` when the model cannot
/// express its type. `rustc` leaves such locals behind when it removes the
/// fake borrows of a match guard, but those are admitted two-level locals and
/// keep their types: the `&&T` borrow of `ws`'s scrutinee (`_2`), as in
/// Starnix eBPF's `Type::written_scalar`, and the `& &mut T` borrow of
/// `big_b`'s (`_4`), as in `Type::set_null`, so neither body erases a local;
/// a unit test of `dead_local_ty` in `ir.rs` covers erasure itself. A local
/// that is mentioned, even only by storage markers and debuginfo, keeps its
/// type and still fails closed.
#[test]
fn profile_v2_erases_only_dead_locals_of_unsupported_types() {
    let src = br#"
        pub enum T { A(u64), B { id: u64, v: Vec<u8> }, C }

        impl T {
            pub fn ws(&self) -> Option<u64> {
                match self {
                    T::A(d) if *d > 3 => Some(*d),
                    _ => None,
                }
            }

            pub fn big_b(&mut self, n: u64) -> u8 {
                match self {
                    T::B { .. } if n > 3 => 1,
                    _ => 0,
                }
            }
        }
    "#;
    let fixture = Capture::new(src);
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    for (name, erased) in [("ws", Vec::<usize>::new()), ("big_b", vec![])] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap().ends_with(name))
            .unwrap_or_else(|| panic!("missing {name}: {manifest}"));
        let units: Vec<usize> = body["local_tys"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .filter(|(_, t)| t["kind"] == "unit")
            .map(|(i, _)| i)
            .collect();
        assert_eq!(units, erased, "{name}: {body}");
    }

    let fixture = Capture::new(b"pub fn uninit() -> u8 { let _x: &'static dyn Send; 0 }\n");
    let out = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert!(
        failure
            .to_string()
            .contains("marker-only trait objects without a principal trait are unsupported"),
        "{failure}"
    );
}

#[test]
fn profile_v2_captures_struct_index_and_drop_e2e_fixture_crates() {
    let lib = b"\
        #[derive(PartialEq)]\n\
        pub struct Digest(pub [u8; 4]);\n\
        pub struct Pair {\n\
            pub tag: u8,\n\
            pub value: u32,\n\
        }\n\
        pub fn make_pair(tag: u8, value: u32) -> Pair {\n\
            Pair { tag, value }\n\
        }\n\
        pub fn pair_tag(p: &Pair) -> u8 {\n\
            p.tag\n\
        }\n\
        pub fn digest_byte(d: &Digest, i: u8) -> u8 {\n\
            d.0[(i & 3) as usize]\n\
        }\n\
        pub fn digests_differ(a: &Digest, b: &Digest) -> bool {\n\
            *a != *b\n\
        }\n";
    let cap = Capture::new(lib);
    let out = cap.command().arg("--scope=crate").output().unwrap();
    assert!(
        out.status.success(),
        "struct/index fixture crate should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert!(
        body_terminator_kinds(&manifest, "rust-path-v1::digests_differ")
            .contains(&"call_ne".into())
    );
    let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.ProjectionElem.index"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.CoreCallOp.arrayEq"), "{lean}");

    // Under `panic=unwind`, `drop(_2)` keeps a live cleanup block (`cleanup :=
    // true`, `TerminatorKind.unwindResume`) in Profile v2, while under
    // `--panic=abort` no-drop-glue `u8` drops elide to `Goto`.
    let drop_src = b"pub fn first<T>(x: T, _y: T) -> T {\n    x\n}\n";
    let unwind = Capture::new(drop_src);
    let out = unwind
        .command()
        .arg("--instantiate")
        .arg(r#"{"path":"first","args":["u8"]}"#)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "drop fixture instantiation under -Cpanic=unwind should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let unwind_lean = std::fs::read_to_string(unwind.output.join("Captured.lean")).unwrap();
    assert!(unwind_lean.contains("cleanup := true"), "{unwind_lean}");
    assert!(unwind_lean.contains("TerminatorKind.unwindResume"), "{unwind_lean}");
    let drop = Capture::new(drop_src);
    let out = drop
        .command()
        .arg("--panic=abort")
        .arg("--instantiate")
        .arg(r#"{"path":"first","args":["u8"]}"#)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "drop fixture instantiation should capture:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = std::fs::read_to_string(drop.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.TerminatorKind.goto"), "{lean}");
    assert!(!lean.contains("Trusted.MirAst.TerminatorKind.drop"), "{lean}");
}

/// `Drop` of heap-owning places runs the modeled drop glue: `Vec` and `Box`
/// locals, a tuple holding a `Vec`, owned data nesting handles (an
/// `Option<Vec<u8>>`, a `Vec<Vec<u8>>`, and a struct with `Vec` and
/// `Box<[u8]>` fields), and `*v = ...` through `&mut Vec<u8>` (whose old
/// value is dropped through the reference). A conditional drop
/// after a possible move is already lowered by drop elaboration to an
/// explicit boolean flag local and `SwitchInt`, and a moved-out local is never
/// dropped again.
#[test]
fn profile_v2_captures_heap_owning_drop_glue() {
    let src = b"\
        pub fn vec_build_and_drop() -> usize {\n\
            let mut v: Vec<u8> = Vec::with_capacity(4);\n\
            v.push(1);\n\
            v.len()\n\
        }\n\
        pub fn consume(v: Vec<u8>) -> usize { v.len() }\n\
        pub fn maybe_consume(b: bool) -> usize {\n\
            let v: Vec<u8> = Vec::new();\n\
            if b { consume(v); }\n\
            0\n\
        }\n\
        pub fn moved_out() -> usize {\n\
            let v: Vec<u8> = Vec::new();\n\
            let w = v;\n\
            w.len()\n\
        }\n\
        pub fn reassign(v: &mut Vec<u8>) { *v = Vec::new(); }\n\
        pub fn box_drop() -> u8 { let b = Box::new(1u8); *b }\n\
        pub fn box_slice_drop(b: Box<[u8]>) -> usize { b.len() }\n\
        pub fn tuple_with_vec() -> u8 {\n\
            let t: (Vec<u8>, u8) = (Vec::new(), 1);\n\
            t.1\n\
        }\n\
        pub fn option_vec_drop(_o: Option<Vec<u8>>) {}\n\
        pub fn nested_vec_drop(_v: Vec<Vec<u8>>) {}\n\
        pub struct S { pub v: Vec<u8>, pub b: Box<[u8]> }\n\
        pub fn struct_drop(_s: S) {}\n";
    let cap = Capture::new(src);
    let out = cap.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "heap-owning Drop capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    let drops = |identity: &str| {
        body_terminator_kinds(&manifest, identity).iter().filter(|kind| *kind == "drop").count()
    };
    for identity in [
        "rust-path-v1::vec_build_and_drop",
        "rust-path-v1::consume",
        "rust-path-v1::maybe_consume",
        "rust-path-v1::reassign",
        "rust-path-v1::box_drop",
        "rust-path-v1::box_slice_drop",
        "rust-path-v1::tuple_with_vec",
        "rust-path-v1::option_vec_drop",
        "rust-path-v1::nested_vec_drop",
        "rust-path-v1::struct_drop",
    ] {
        assert_eq!(drops(identity), 1, "{identity}: {manifest}");
    }
    // `v` is moved into `w`, so only `w` is dropped.
    assert_eq!(drops("rust-path-v1::moved_out"), 1, "{manifest}");
    // The drop of `v` after `if b { consume(v) }` is guarded by a drop flag.
    let maybe = body_terminator_kinds(&manifest, "rust-path-v1::maybe_consume");
    assert!(maybe.iter().filter(|kind| *kind == "switch_int").count() >= 2, "{maybe:?}");
    let lean = cap.lean_source();
    assert!(
        lean.contains(
            "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
             [Trusted.MirAst.ProjectionElem.deref])"
        ),
        "{lean}"
    );
}

/// `Drop` of projected and dereferenced places: the drop half of
/// `s.v = ...` through `&mut S` (`drop((*_1).0)`), of `*e = ...` through
/// `&mut E` for a payload enum (`drop(*_1)`), and of `a[i] = ...` and
/// `r.regs[i] = ...` through references to arrays of handles
/// (`drop((*_1)[_2])`, `drop((*_1).0[_2])`), after their bounds check, and of
/// `s.v = ...` and `r.regs[i] = ...` on locals (`drop(_1.0)`,
/// `drop(_1.0[_2])`). (A tuple whose field has drop glue owns a heap handle
/// and is lowered to a struct, whose partial move is refused at the move, so a
/// tuple-field `Drop` is covered by the `ir` unit test instead.)
#[test]
fn profile_v2_captures_projected_and_deref_drops() {
    let src = b"\
        pub struct S { pub v: Vec<u8>, pub n: u32 }\n\
        pub fn clear(s: &mut S) { s.v = Vec::new(); }\n\
        pub enum E { A(Vec<u8>), B }\n\
        pub fn set(e: &mut E, v: E) { *e = v; }\n\
        pub fn set_elem(a: &mut [Vec<u8>; 2], i: usize) { a[i] = Vec::new(); }\n\
        pub struct R { pub regs: [Vec<u8>; 2] }\n\
        pub fn set_reg(r: &mut R, i: usize) { r.regs[i] = Vec::new(); }\n\
        pub fn clear_local(mut s: S) -> S { s.v = Vec::new(); s }\n\
        pub fn set_local_reg(mut r: R, i: usize) -> R { r.regs[i] = Vec::new(); r }\n";
    let cap = Capture::new(src);
    let out = cap.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "projected Drop capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    for identity in [
        "rust-path-v1::clear",
        "rust-path-v1::set",
        "rust-path-v1::set_elem",
        "rust-path-v1::set_reg",
        "rust-path-v1::clear_local",
        "rust-path-v1::set_local_reg",
    ] {
        let kinds = body_terminator_kinds(&manifest, identity);
        assert!(kinds.iter().any(|kind| *kind == "drop"), "{identity}: {kinds:?}");
    }
    let lean = cap.lean_source();
    let needle = "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                  [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.field 0";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    let needle = "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                  [Trusted.MirAst.ProjectionElem.deref, (Trusted.MirAst.ProjectionElem.index";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    let needle = "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                  [(Trusted.MirAst.ProjectionElem.field 0";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
}

/// Partial moves out of struct locals: `s.v` out of a local `S`, and the
/// nested `o.s.v` out of a local `O`, move the field out of the local's stack
/// allocation (`moveLocalPlaceV2`); the remaining fields are dropped in
/// place (`drop(_1.1)` style). A variant field (`(p.t as B).1`) is moved out
/// of a local `P` the same way, and the variant's other field is dropped in
/// place. A variant field of a tuple temporary (`(_t.1 as Some).0`, from a
/// `match` on `(x, o)`) is moved out of the tuple's value
/// (`moveTuplePathV2`).
#[test]
fn profile_v2_captures_struct_partial_moves() {
    let src = b"\
        pub struct S { pub v: Vec<u8>, pub w: Vec<u8> }\n\
        pub fn take(s: S) -> Vec<u8> { s.v }\n\
        pub struct O { pub s: S, pub n: u32 }\n\
        pub fn take_nested(o: O) -> Vec<u8> { o.s.v }\n\
        pub enum T { A(u32), B(Box<u8>, Vec<u8>) }\n\
        pub struct P { pub t: T, pub n: u32 }\n\
        pub fn take_variant(p: P) -> Vec<u8> {\n\
            match p.t { T::B(_, v) => v, T::A(_) => Vec::new() }\n\
        }\n\
        pub struct A { pub x: u32, pub y: u64 }\n\
        pub fn take_tuple(x: u32, o: Option<A>) -> u32 {\n\
            match (x, o) { (_, Some(a)) => a.x, (y, None) => y }\n\
        }\n";
    let cap = Capture::new(src);
    let out = cap.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "struct partial move capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = cap.lean_source();
    let needle = "Trusted.MirAst.ProjectionElem.downcast 1";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    let needle = "(Trusted.MirAst.Operand.move (Trusted.MirAst.Place.mk 1 \
                  [(Trusted.MirAst.ProjectionElem.field 0";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
    let needle = "Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                  [(Trusted.MirAst.ProjectionElem.field";
    assert!(lean.contains(needle), "missing {needle}:\n{lean}");
}

/// Drop glue the model does not run is refused fail-closed: `Box`/`Vec`
/// carrying user `Drop` or drop-bearing `ManuallyDrop` payloads, zero-variant
/// `Drop` enums, and user `Drop` under `-Cpanic=unwind`.
#[test]
fn profile_v2_refuses_unmodeled_drop_glue() {
    for (name, source, extra_args, needle) in [
        (
            "box-user-drop",
            "extern crate alloc;\n\
             pub struct G(pub u8);\n\
             impl Drop for G { fn drop(&mut self) {} }\n\
             pub fn selected(_b: alloc::boxed::Box<G>) {}\n",
            &["--panic=abort"][..],
            "Drop of Vec/Box with user Drop impl",
        ),
        (
            "vec-user-drop",
            "extern crate alloc;\n\
             pub struct G(pub u8);\n\
             impl Drop for G { fn drop(&mut self) {} }\n\
             pub fn selected(_v: alloc::vec::Vec<G>) {}\n",
            &["--panic=abort"][..],
            "Drop of Vec/Box with user Drop impl",
        ),
        (
            "vec-manually-drop-box",
            "extern crate alloc;\n\
             pub fn selected(_v: alloc::vec::Vec<core::mem::ManuallyDrop<alloc::boxed::Box<u8>>>) {}\n",
            &["--panic=abort"][..],
            "Drop of Vec/Box with user Drop impl or ManuallyDrop payload",
        ),
        (
            "zero-variant-drop-enum",
            "pub enum Empty {}\n\
             impl Drop for Empty { fn drop(&mut self) {} }\n\
             pub fn selected(e: Empty) -> ! { match e {} }\n",
            &["--panic=abort"][..],
            "enums with a Drop impl are unsupported",
        ),
        (
            "extern-c-user-drop-under-panic-unwind",
            "pub struct G(pub u8);\n\
             impl Drop for G { fn drop(&mut self) {} }\n\
             pub extern \"C\" fn selected(_g: G) {}\n",
            &["--allow-foreign-exports"][..],
            "cleanup block",
        ),
    ] {
        let fixture = Capture::new(source.as_bytes());
        let mut cmd = fixture.selected_command();
        cmd.args(extra_args);
        let output = cmd.output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(failure.to_string().contains(needle), "{name}: {failure}");
        fixture.assert_no_capture_artifacts();
    }
}

/// Unconditionally diverging panic-formatting subgraphs (`panic!`, `assert!`,
/// `assert_eq!`, `assert_ne!`, `debug_assert!`, `debug_assert_eq!`, `todo!`,
/// `unimplemented!`, raw pointers, `&mut`, slices, dynamic widths, and
/// arithmetic/branches in format args) erase cleanly to
/// `TerminatorKind.unsupported` and compile in Lean, while non-panic
/// `format_args!`, dead unsupported locals, `Location::caller()`, and foreign
/// calls inside panic args remain refused.
#[test]
fn profile_v2_erases_panic_format_args_tails_and_refuses_non_panic_formatting() {
    let positive_std = br#"
pub fn panic_fmt_scalar(x: u32) -> ! {
    panic!("val={x}");
}
pub fn assert_fmt_scalar(c: bool, x: u32) {
    assert!(c, "x={x}");
}
pub fn assert_eq_plain(a: u32, b: u32) {
    assert_eq!(a, b);
}
pub fn assert_eq_fmt(a: u32, b: u32) {
    assert_eq!(a, b, "eq: {a} != {b}");
}
pub fn assert_ne_fmt(a: u32, b: u32) {
    assert_ne!(a, b, "ne: {a}");
}
pub fn debug_assert_fmt(c: bool, x: u32) -> u32 {
    debug_assert!(c, "dbg: {x}");
    x
}
pub fn debug_assert_eq_fmt(a: u32, b: u32) -> u32 {
    debug_assert_eq!(a, b, "dbg eq: {a} != {b}");
    a
}
pub fn unimpl_fmt(x: u32) -> ! {
    unimplemented!("unimpl: {x}");
}
pub fn todo_fmt(x: u32) -> ! {
    todo!("todo: {x}");
}
pub fn mut_ref_fmt(r: &mut u32) {
    assert!(*r > 0, "r={r}");
}
pub fn str_and_slice_fmt(s: &str, xs: &[u8]) {
    assert!(!xs.is_empty(), "s={s}, xs={xs:?}");
}
pub fn dyn_width_and_array_fmt(x: u32, w: usize, arr: [u8; 2]) {
    assert!(x > 0, "{x:0w$} {}", arr[0]);
}
pub fn arith_branch_fmt(x: u32, b: bool) {
    assert!(x > 10, "{} {}", x.wrapping_add(1), if b { 1u8 } else { 2u8 });
}
pub fn raw_ptr_fmt(p: *const u8, c: bool) {
    assert!(c, "ptr={p:p}");
}
"#;
    let fix = Capture::new(positive_std);
    let out = fix.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        out.status.success(),
        "formatted panic/assert suite must capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean_path = fix.output.join("Captured.lean");
    let lean = std::fs::read_to_string(&lean_path).unwrap();
    assert!(
        lean.contains("TerminatorKind.unsupported") && !lean.contains("CoreCallOp.panicAbort"),
        "formatted panics must lower formatting tails to TerminatorKind.unsupported:\n{lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&lean_path);

    let positive_no_std = br#"#![no_std]
pub fn no_std_panics(c: bool, a: u32, b: u32) -> u32 {
    debug_assert!(c, "dbg={a}");
    assert_eq!(a, b, "eq={a} vs {b}");
    a
}
"#;
    let ns_fix = Capture::new(positive_no_std);
    let ns_out = ns_fix.command().args(["--panic=abort", "--scope=crate"]).output().unwrap();
    assert!(
        ns_out.status.success(),
        "#![no_std] formatted panic/assert suite must capture cleanly:\n{}\n{}",
        stdout(&ns_out),
        stderr(&ns_out)
    );
    compile_captured_lean_if_trusted_sources_present(&ns_fix.output.join("Captured.lean"));

    for (label, source, needle) in [
        (
            "non_panic_format_args",
            &b"pub fn selected(x: u32) -> bool {\n\
                   let _args = core::format_args!(\"x={}\", x);\n\
                   true\n\
               }\n"[..],
            "Arguments",
        ),
        (
            "dead_uninit_dyn_stays_refused",
            &b"pub fn selected() -> u32 {\n\
                   let _x: &'static dyn Send;\n\
                   0\n\
               }\n"[..],
            "marker-only trait objects without a principal trait are unsupported",
        ),
        (
            "dead_dyn_scope_exiting_into_erased_panic",
            &b"pub fn selected(c: bool, x: u32) -> u32 {\n\
                   {\n\
                       let _dead: &'static dyn Send;\n\
                       if c {\n\
                           return x;\n\
                       }\n\
                   }\n\
                   panic!(\"x={x}\");\n\
               }\n"[..],
            "marker-only trait objects without a principal trait are unsupported",
        ),
        (
            "dead_dyn_inside_erased_panic_branch",
            &b"pub fn selected(c: bool, x: u32) {\n\
                   if !c {\n\
                       let _dead: &'static dyn Send;\n\
                       panic!(\"x={x}\");\n\
                   }\n\
               }\n"[..],
            "marker-only trait objects without a principal trait are unsupported",
        ),
        (
            "dead_mut_ref_in_raw_ptr_fn_with_erased_panic",
            &b"pub fn selected(p: *const u8, c: bool) {\n\
                   {\n\
                       let _r: &mut u32;\n\
                       if c {\n\
                           return;\n\
                       }\n\
                   }\n\
                   panic!(\"ptr={p:p}\");\n\
               }\n"[..],
            "mixes reference and raw-pointer locals",
        ),
        (
            "track_caller_location_in_panic_args",
            &b"#[track_caller]\n\
               pub fn selected() -> ! {\n\
                   panic!(\"line {}\", core::panic::Location::caller().line());\n\
               }\n"[..],
            "Location",
        ),
        (
            "foreign_call_in_panic_args",
            &b"unsafe extern \"C\" { fn ext_u32() -> u32; }\n\
               pub fn selected() -> ! {\n\
                   panic!(\"ext={}\", unsafe { ext_u32() });\n\
               }\n"[..],
            "lacks an extractable callable MIR body",
        ),
        (
            "inline_binop_in_panic_fmt_setup_stays_refused",
            &b"pub fn selected(c: bool, x: u32) {\n\
                   assert!(c, \"mask={}\", x & 1);\n\
               }\n"[..],
            "Argument",
        ),
    ] {
        let neg_fix = Capture::new(source);
        let neg_out = neg_fix.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(neg_out.status.code(), Some(1), "{label}: {neg_out:?}");
        let failure = status(&neg_out);
        assert_eq!(failure["status"], "unsupported", "{label}: {failure}");
        assert!(failure.to_string().contains(needle), "{label}: expected {needle:?} in {failure}");
    }
}

/// Under an eligible `--panic=abort` capture, panics whose message is a single
/// literal (Rust 2021 `panic!("boom")`, `assert!(c, "msg")`,
/// `unreachable!("msg")`, which build `fmt::Arguments::from_str`) lower to
/// `CoreCallOp.panicAbort` with the literal as the message, exactly like
/// `core::panicking::panic`. Panics whose message has arguments still erase
/// to `TerminatorKind.unsupported`, because the panic hook reads (and, for
/// user types, formats) the arguments outside the model before the abort, as
/// do literal panics whose erased blocks contain other statements and literal
/// panics under `-Cpanic=unwind` or with a crate-local `#[panic_handler]`.
/// Capture refuses `std::panic::panic_any` and `std::rt::begin_panic`
/// outright.
#[test]
fn panic_abort_lowers_literal_panic_fmt_and_keeps_formatted_unsupported() {
    let boom = Capture::new(b"pub fn selected() -> u32 { panic!(\"boom\") }\n");
    let out = boom.selected_command().arg("--panic=abort").output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = boom.lean_source();
    assert!(
        lean.contains("Trusted.MirAst.CoreCallOp.panicAbort [")
            && lean.contains("RodataByte.init 98")
            && lean.contains("(some 4)")
            && !lean.contains("TerminatorKind.unsupported"),
        "panic!(\"boom\") must abort with its 4-byte literal message:\n{lean}"
    );
    compile_captured_lean_if_trusted_sources_present(&boom.output.join("Captured.lean"));

    for (label, source) in [
        ("assert_lit", &b"pub fn selected(c: bool) { assert!(c, \"bad cond\"); }\n"[..]),
        (
            "unreachable_lit",
            b"pub fn selected(x: u8) -> u8 { if x > 3 { unreachable!(\"x\") } x }\n",
        ),
        (
            "match_arm_lit",
            b"pub enum E { A(u8), B }\n\
              pub fn selected(e: E) -> u8 { match e { E::A(x) => x, E::B => panic!(\"no B\") } }\n",
        ),
        ("no_std_assert", b"#![no_std]\npub fn selected(c: bool) { assert!(c, \"bad\"); }\n"),
    ] {
        let fix = Capture::new(source);
        let out = fix.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{label}: {out:?}");
        let lean = fix.lean_source();
        assert!(
            lean.contains("Trusted.MirAst.CoreCallOp.panicAbort [")
                && !lean.contains("TerminatorKind.unsupported"),
            "{label}: literal panic must lower to CoreCallOp.panicAbort:\n{lean}"
        );
        compile_captured_lean_if_trusted_sources_present(&fix.output.join("Captured.lean"));
    }

    for (label, source) in [
        ("inline_u32", &b"pub fn selected(x: u32) -> u32 { panic!(\"x={x}\") }\n"[..]),
        ("display_u32", b"pub fn selected(x: u32) -> u32 { panic!(\"{}\", x) }\n"),
        ("assert_msg", b"pub fn selected(c: bool, x: i64) { assert!(c, \"bad {}\", x); }\n"),
        ("unreachable_fmt", b"pub fn selected(x: u8) -> u32 { unreachable!(\"u {}\", x) }\n"),
        ("bool_arg", b"pub fn selected(b: bool) -> u32 { panic!(\"{b}\") }\n"),
        (
            "user_display",
            b"pub struct W(pub u32);\n\
              impl core::fmt::Display for W {\n\
                  fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                      write!(f, \"{}\", self.0)\n\
                  }\n\
              }\n\
              pub fn selected(w: W) -> u32 { panic!(\"w={}\", w) }\n",
        ),
        ("str_arg", b"pub fn selected(s: &str) -> u32 { panic!(\"s={s}\") }\n"),
        ("pointer_fmt", b"pub fn selected(p: *const u8) -> u32 { panic!(\"p={p:p}\") }\n"),
        (
            "raw_ptr_borrow",
            b"pub unsafe fn selected(p: *const u32) -> u32 { unsafe { panic!(\"{}\", *p) } }\n",
        ),
        ("assert_eq", b"pub fn selected(a: u32, b: u32) { assert_eq!(a, b, \"a\"); }\n"),
        (
            "region_with_assignment",
            b"pub fn selected(c: bool, d: bool) -> u32 {\n\
                  if c {\n\
                      if d {\n\
                          let _y = 5u32;\n\
                      }\n\
                      panic!(\"boom\")\n\
                  }\n\
                  1\n\
              }\n",
        ),
    ] {
        let fix = Capture::new(source);
        let out = fix.selected_command().arg("--panic=abort").output().unwrap();
        assert!(out.status.success(), "{label}: {out:?}");
        let lean = fix.lean_source();
        assert!(
            lean.contains("TerminatorKind.unsupported") && !lean.contains("CoreCallOp.panicAbort"),
            "{label}: formatted panic must stay TerminatorKind.unsupported:\n{lean}"
        );
    }

    // `std::panic::panic_any` and `std::rt::begin_panic` (Rust 2015
    // `panic!(x)`) are `#[track_caller]` items outside `core`, so capture
    // refuses their caller-location constants outright.
    for (label, source, extra_args, needle) in [
        (
            "panic_any",
            &b"pub fn selected() -> u32 { std::panic::panic_any(7u32) }\n"[..],
            &[] as &[&str],
            "panic_any",
        ),
        (
            "begin_panic_2015",
            b"pub fn selected(x: u32) -> u32 { panic!(x) }\n",
            &["--edition=2015"][..],
            "begin_panic",
        ),
    ] {
        let fix = Capture::new(source);
        let out = fix.selected_command().arg("--panic=abort").args(extra_args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        assert!(status(&out).to_string().contains(needle), "{label}: {out:?}");
    }

    let unwind = Capture::new(b"pub fn selected() -> u32 { panic!(\"boom\") }\n");
    let out = unwind.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = unwind.lean_source();
    assert!(
        lean.contains("CoreCallOp.panicAbort") && !lean.contains("TerminatorKind.unsupported"),
        "-Cpanic=unwind without local panic handler lowers literal panics to CoreCallOp.panicAbort:\n{lean}"
    );

    let local_handler = Capture::new(
        b"#![no_std]\n\
          #![no_main]\n\
          #[panic_handler]\n\
          fn on_panic(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }\n\
          pub fn selected() -> u32 { panic!(\"boom\") }\n",
    );
    let out = local_handler
        .command()
        .args(["--crate-type=bin", "--panic=abort", "--select=selected"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = local_handler.lean_source();
    assert!(
        lean.contains("TerminatorKind.unsupported") && !lean.contains("CoreCallOp.panicAbort"),
        "a crate-local #[panic_handler] must keep literal panics unsupported:\n{lean}"
    );
}

#[test]
fn panic_abort_elides_dead_cleanup_blocks_for_rust_abi_and_fails_closed_otherwise() {
    // An unreachable diverging `extern "C-unwind"` call while holding a
    // `Vec<u8>` causes `rustc` to retain a real `is_cleanup` block and
    // `UnwindAction::Cleanup` edge in `Runtime(PostCleanup)` MIR even under
    // `-Cpanic=abort` (`fn_can_unwind` stays true for foreign `C-unwind`).
    // Under `-Cpanic=abort` + Rust ABI, capture lowers the diverging foreign
    // call to `TerminatorKind.unsupported`, erases the dead cleanup block to
    // an empty `TerminatorKind.unsupported` block preserving block indices,
    // and rewrites `UnwindAction::Cleanup(_)` to `UnwindAction.unreachable`.
    let cleanup_src = b"\
        extern crate alloc;\n\
        unsafe extern \"C-unwind\" { fn foreign_may_unwind() -> !; }\n\
        pub fn selected(flag: bool, x: u32) -> u32 {\n\
            let _v = alloc::vec::Vec::<u8>::new();\n\
            if flag {\n\
                unsafe { foreign_may_unwind() }\n\
            }\n\
            x\n\
        }\n";

    // Positive: Rust ABI + `--panic=abort` succeeds and erases cleanup blocks.
    let ok_cap = Capture::new(cleanup_src);
    let ok_out = ok_cap.selected_command().arg("--panic=abort").output().unwrap();
    assert!(
        ok_out.status.success(),
        "-Cpanic=abort Rust-ABI dead cleanup elision should succeed:\n{}\n{}",
        stdout(&ok_out),
        stderr(&ok_out)
    );
    let lean = std::fs::read_to_string(ok_cap.output.join("Captured.lean")).unwrap();
    assert!(lean.contains("Trusted.MirAst.TerminatorKind.unsupported"), "{lean}");
    assert!(!lean.contains("UnwindAction.cleanup"), "{lean}");
    let cap_json: serde_json::Value =
        serde_json::from_slice(&std::fs::read(ok_cap.output.join("capture.json")).unwrap())
            .unwrap();
    let blocks = cap_json["program"]["bodies"][0]["blocks"].as_array().expect("captured blocks");
    let unsupported_blocks =
        blocks.iter().filter(|b| b["terminator"]["kind"] == "unsupported").count();
    assert!(
        unsupported_blocks >= 2,
        "expected both the diverging foreign call and the erased cleanup block to lower to unsupported: {blocks:?}"
    );

    // Under default `--panic=unwind`, the diverging foreign call stays
    // `TerminatorKind.unsupported` while the Rust-ABI cleanup block is captured
    // live (`cleanup := true`, `TerminatorKind.unwindResume`). A returning
    // `extern "C-unwind"` call with a cleanup edge remains refused fail-closed.
    let unwind_cap = Capture::new(cleanup_src);
    let unwind_out = unwind_cap.selected_command().output().unwrap();
    assert!(
        unwind_out.status.success(),
        "diverging foreign call under -Cpanic=unwind captures as unsupported with live cleanup:\n{}\n{}",
        stdout(&unwind_out),
        stderr(&unwind_out)
    );
    let unwind_lean = unwind_cap.lean_source();
    assert!(unwind_lean.contains("TerminatorKind.unsupported"), "{unwind_lean}");
    assert!(unwind_lean.contains("cleanup := true"), "{unwind_lean}");

    let foreign_ret_unwind_src = b"\
        #![feature(register_tool)]\n\
        #![register_tool(anneal)]\n\
        extern crate alloc;\n\
        unsafe extern \"C-unwind\" {\n\
            #[anneal::assume_stub(reason = \"external unwinding C helper\")]\n\
            fn foreign_c_unwind_stub(x: u32) -> u32;\n\
        }\n\
        pub fn selected(b: alloc::boxed::Box<u32>) -> u32 {\n\
            unsafe { foreign_c_unwind_stub(*b) }\n\
        }\n";
    let foreign_cap = Capture::new(foreign_ret_unwind_src);
    let foreign_out = foreign_cap
        .selected_command()
        .arg("--allow-unstable-feature=register_tool")
        .output()
        .unwrap();
    assert_eq!(foreign_out.status.code(), Some(1), "{foreign_out:?}");
    let foreign_fail = status(&foreign_out);
    assert_eq!(foreign_fail["status"], "unsupported", "{foreign_fail}");
    assert!(
        foreign_fail.to_string().contains("cleanup unwinds on call are unsupported"),
        "expected returning foreign-call cleanup refusal under -Cpanic=unwind: {foreign_fail}"
    );
    foreign_cap.assert_no_capture_artifacts();

    // Negative 2: Non-Rust ABI (`extern "C"`) with `--allow-foreign-exports`
    // stays refused fail-closed on cleanup blocks even under `--panic=abort`.
    let c_abi_src = b"\
        extern crate alloc;\n\
        unsafe extern \"C-unwind\" { fn foreign_may_unwind() -> !; }\n\
        pub extern \"C\" fn selected(flag: bool, x: u32) -> u32 {\n\
            let _v = alloc::vec::Vec::<u8>::new();\n\
            if flag {\n\
                unsafe { foreign_may_unwind() }\n\
            }\n\
            x\n\
        }\n";
    let c_cap = Capture::new(c_abi_src);
    let c_out = c_cap
        .selected_command()
        .args(["--panic=abort", "--allow-foreign-exports"])
        .output()
        .unwrap();
    assert_eq!(c_out.status.code(), Some(1), "{c_out:?}");
    let c_fail = status(&c_out);
    assert_eq!(c_fail["status"], "unsupported", "{c_fail}");
    assert!(
        c_fail.to_string().contains("cleanup block"),
        "expected cleanup block refusal for extern \"C\" even under -Cpanic=abort: {c_fail}"
    );
    c_cap.assert_no_capture_artifacts();

    // Negative 3: Unrelated dead unsupported locals (`&'static dyn Send`) and
    // live custom `Drop` impls stay refused under `--panic=abort` even with
    // cleanup blocks.
    for (name, bad_src, needle) in [
        (
            "dead-dyn-alongside-cleanup",
            &b"extern crate alloc;\n\
               unsafe extern \"C-unwind\" { fn foreign_may_unwind() -> !; }\n\
               pub fn selected(flag: bool, x: u32) -> u32 {\n\
                   let _dead: &'static dyn Send;\n\
                   let _v = alloc::vec::Vec::<u8>::new();\n\
                   if flag { unsafe { foreign_may_unwind() } }\n\
                   x\n\
               }\n"[..],
            "marker-only trait objects without a principal trait are unsupported",
        ),
        (
            "box-custom-drop-impl-under-abort",
            &b"extern crate alloc;\n\
               pub struct Guard(pub u32);\n\
               impl Drop for Guard { fn drop(&mut self) {} }\n\
               unsafe extern \"C-unwind\" { fn foreign_may_unwind() -> !; }\n\
               pub fn selected(flag: bool, x: u32) -> u32 {\n\
                   let _g = alloc::boxed::Box::new(Guard(x));\n\
                   if flag { unsafe { foreign_may_unwind() } }\n\
                   x\n\
               }\n"[..],
            "Drop of Vec/Box with user Drop impl",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let bad_out = bad.selected_command().arg("--panic=abort").output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{name}: {bad_out:?}");
        let fail = status(&bad_out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(fail.to_string().contains(needle), "{name}: expected {needle:?} in {fail}");
        bad.assert_no_capture_artifacts();
    }

    // Negative 4: Returning `ForeignMod` calls with an unwinding ABI (such as
    // `extern "C-unwind"`) can still unwind under `-Cpanic=abort`
    // (`fn_can_unwind` returns `true`), so `rustc` retains a live
    // `UnwindAction::Cleanup` edge when the caller holds droppable state.
    // Capture must refuse that live cleanup edge fail-closed immediately in
    // `extract/calls.rs` even when the foreign item carries
    // `#[anneal::assume_stub]` and `--panic=abort` is active.
    let foreign_unwind_src = b"\
        #![feature(register_tool)]\n\
        #![register_tool(anneal)]\n\
        extern crate alloc;\n\
        unsafe extern \"C-unwind\" {\n\
            #[anneal::assume_stub(reason = \"external unwinding C helper\")]\n\
            fn foreign_c_unwind_stub(x: u32) -> u32;\n\
        }\n\
        pub fn selected(b: alloc::boxed::Box<u32>) -> u32 {\n\
            unsafe { foreign_c_unwind_stub(*b) }\n\
        }\n";
    let foreign_unwind_cap = Capture::new(foreign_unwind_src);
    let foreign_unwind_out = foreign_unwind_cap
        .selected_command()
        .args(["--panic=abort", "--allow-unstable-feature=register_tool"])
        .output()
        .unwrap();
    assert_eq!(foreign_unwind_out.status.code(), Some(1), "{foreign_unwind_out:?}");
    let foreign_unwind_fail = status(&foreign_unwind_out);
    assert_eq!(foreign_unwind_fail["status"], "unsupported", "{foreign_unwind_fail}");
    assert!(
        foreign_unwind_fail.to_string().contains("cleanup unwinds on call are unsupported"),
        "expected foreign unwinding cleanup refusal before stub ABI check: {foreign_unwind_fail}"
    );
    foreign_unwind_cap.assert_no_capture_artifacts();

    // Positive 2: Admitted `ForeignMod` `extern "C"` and `extern "Rust"` stubs
    // emit `UnwindAction::Unreachable` (not `Cleanup`) under `-Cpanic=abort`,
    // so calling them while holding droppable state alongside a dead cleanup
    // block stays admitted under `--panic=abort`.
    let foreign_admitted_src = b"\
        #![feature(register_tool)]\n\
        #![register_tool(anneal)]\n\
        extern crate alloc;\n\
        unsafe extern \"C\" {\n\
            #[anneal::assume_stub(reason = \"external non-unwinding C helper\")]\n\
            fn foreign_c_stub(x: u32) -> u32;\n\
        }\n\
        unsafe extern \"Rust\" {\n\
            #[anneal::assume_stub(reason = \"external Rust helper\")]\n\
            fn foreign_rust_stub(x: u32) -> u32;\n\
        }\n\
        unsafe extern \"C-unwind\" {\n\
            fn foreign_may_unwind() -> !;\n\
        }\n\
        pub fn selected(flag: bool, b: alloc::boxed::Box<u32>) -> u32 {\n\
            if flag {\n\
                unsafe { foreign_may_unwind() }\n\
            }\n\
            let mid = unsafe { foreign_c_stub(*b) };\n\
            unsafe { foreign_rust_stub(mid) }\n\
        }\n";
    let foreign_admitted_cap = Capture::new(foreign_admitted_src);
    let foreign_admitted_out = foreign_admitted_cap
        .selected_command()
        .args(["--panic=abort", "--allow-unstable-feature=register_tool"])
        .output()
        .unwrap();
    assert!(
        foreign_admitted_out.status.success(),
        "admitted extern \"C\" and extern \"Rust\" foreign stubs with dead cleanup block should succeed:\n{}\n{}",
        stdout(&foreign_admitted_out),
        stderr(&foreign_admitted_out)
    );
}

#[test]
fn no_drop_glue_drop_elides_to_goto_and_refuses_drop_manually_drop_and_wrappers() {
    // Positive cases: monomorphized `!needs_drop::<T>()` drops across scalars,
    // structs, arrays, zero-length drop-element arrays, tuples, references,
    // `&mut T` / `&mut [T]` / `*mut T` overwrites all elide to `Goto` with
    // zero `TerminatorKind.drop` terminators in the captured Lean AST.
    let src = b"\
        extern crate alloc;\n\
        pub struct Pair { pub a: u8, pub b: u32 }\n\
        pub fn drop_val<T>(_x: T) {}\n\
        pub fn keep_first<T, U>(pair: (T, U)) -> T { pair.0 }\n\
        pub fn overwrite_ref<T>(r: &mut T, v: T) { *r = v; }\n\
        pub fn overwrite_slice<T>(s: &mut [T], i: usize, v: T) { s[i] = v; }\n\
        pub unsafe fn overwrite_ptr<T>(p: *mut T, v: T) { unsafe { *p = v; } }\n";

    for (label, inst) in [
        ("scalar-u8", r#"{"path":"drop_val","args":["u8"]}"#),
        ("struct-pair", r#"{"path":"drop_val","args":["Pair"]}"#),
        ("array-u8-4", r#"{"path":"drop_val","args":["[u8; 4]"]}"#),
        (
            "zero-len-vec-array",
            r#"{"path":"drop_val","args":["[alloc::vec::Vec<u8, alloc::alloc::Global>; 0]"]}"#,
        ),
        ("tuple-partial-move", r#"{"path":"keep_first","args":["u8","u16"]}"#),
        ("ref-overwrite", r#"{"path":"overwrite_ref","args":["Pair"]}"#),
        ("slice-overwrite", r#"{"path":"overwrite_slice","args":["u8"]}"#),
        ("raw-ptr-overwrite", r#"{"path":"overwrite_ptr","args":["u8"]}"#),
        ("manually-drop-u8", r#"{"path":"drop_val","args":["core::mem::ManuallyDrop<u8>"]}"#),
        (
            "manually-drop-box",
            r#"{"path":"drop_val","args":["core::mem::ManuallyDrop<alloc::boxed::Box<u8, alloc::alloc::Global>>"]}"#,
        ),
        (
            "manually-drop-vec",
            r#"{"path":"drop_val","args":["core::mem::ManuallyDrop<alloc::vec::Vec<u8, alloc::alloc::Global>>"]}"#,
        ),
        ("phantom-data-u8", r#"{"path":"drop_val","args":["core::marker::PhantomData<u8>"]}"#),
        (
            "phantom-data-unsafe-cell",
            r#"{"path":"drop_val","args":["core::marker::PhantomData<core::cell::UnsafeCell<u8>>"]}"#,
        ),
    ] {
        let cap = Capture::new(src);
        let out =
            cap.command().arg("--panic=abort").arg("--instantiate").arg(inst).output().unwrap();
        assert!(
            out.status.success(),
            "{label} (`{inst}`) should capture cleanly:\n{}\n{}",
            stdout(&out),
            stderr(&out)
        );
        let lean = std::fs::read_to_string(cap.output.join("Captured.lean")).unwrap();
        assert!(
            lean.contains("Trusted.MirAst.TerminatorKind.goto"),
            "{label}: expected elided Goto terminator:\n{lean}"
        );
        assert!(
            !lean.contains("Trusted.MirAst.TerminatorKind.drop"),
            "{label}: expected zero Drop terminators:\n{lean}"
        );
    }

    // Negative cases: `Box`/`Vec` carrying user `Drop` or drop-bearing
    // `ManuallyDrop` payloads, `ManuallyDrop::drop`, `!Unpin` `PhantomData`,
    // `Wrapping`, `Saturating`, and `async fn` / coroutines stay strictly
    // refused.
    for (name, bad_src, inst_opt, expected_needle) in [
        (
            "box-custom-drop-generic",
            &b"extern crate alloc;\n\
               pub struct Inner(pub u8);\n\
               impl Drop for Inner { fn drop(&mut self) {} }\n\
               pub struct Guard(pub Inner);\n\
               impl Drop for Guard { fn drop(&mut self) {} }\n\
               pub struct BoxGuard(pub alloc::boxed::Box<Guard>);\n\
               pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(r#"{"path":"drop_val","args":["BoxGuard"]}"#),
            "Drop of Vec/Box with user Drop impl",
        ),
        (
            "vec-manually-drop-live-drop",
            &b"extern crate alloc;\n\
               use alloc::boxed::Box;\n\
               use alloc::vec::Vec;\n\
               use core::mem::ManuallyDrop;\n\
               pub fn selected(_v: Vec<ManuallyDrop<Box<u8>>>) {}\n"[..],
            None,
            "Drop of Vec/Box with user Drop impl or ManuallyDrop payload",
        ),
        (
            "manually-drop-explicit-drop-call",
            &b"use core::mem::ManuallyDrop;\n\
               pub unsafe fn selected(m: &mut ManuallyDrop<u8>) {\n\
                   unsafe { ManuallyDrop::drop(m) }\n\
               }\n"[..],
            None,
            "ManuallyDrop",
        ),
        (
            "phantom-data-pinned",
            &b"pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(
                r#"{"path":"drop_val","args":["core::marker::PhantomData<core::marker::PhantomPinned>"]}"#,
            ),
            "!Unpin",
        ),
        (
            "wrapping-u8",
            &b"pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(r#"{"path":"drop_val","args":["core::num::Wrapping<u8>"]}"#),
            "Wrapping",
        ),
        (
            "saturating-u8",
            &b"pub fn drop_val<T>(_x: T) {}\n"[..],
            Some(r#"{"path":"drop_val","args":["core::num::Saturating<u8>"]}"#),
            "Saturating",
        ),
        (
            "async-fn-coroutine",
            &b"pub async fn selected(x: u8) -> u8 { x }\n"[..],
            None,
            "unsupported type",
        ),
    ] {
        let bad = Capture::new(bad_src);
        let mut cmd = if let Some(inst) = inst_opt {
            let mut c = bad.command();
            c.arg("--instantiate").arg(inst);
            c
        } else {
            bad.selected_command()
        };
        let out = cmd.arg("--panic=abort").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{name}: {out:?}");
        let fail = status(&out);
        assert_eq!(fail["status"], "unsupported", "{name}: {fail}");
        assert!(
            fail.to_string().contains(expected_needle),
            "{name}: expected {expected_needle:?} in {fail}"
        );
        bad.assert_no_capture_artifacts();
    }
}

#[test]
fn runtime_checks_and_noop_control_flow_capture_cleanly() {
    // 1. `Operand::RuntimeChecks` (`UbChecks` and `OverflowChecks`) emitted by
    //    `LowerIntrinsics` under `--stdlib-crate=core` lower to constant `bool`
    //    (`ConstLit.scalar (BitVec.ofNat 128 0)`) matching session flags.
    let core_src = br#"#![feature(no_core, lang_items, intrinsics)]
#![allow(internal_features)]
#![no_core]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}

impl Copy for bool {}
impl Copy for u8 {}

#[rustc_intrinsic]
pub const fn ub_checks() -> bool;
#[rustc_intrinsic]
pub const fn overflow_checks() -> bool;

pub fn check_ub() -> u8 {
    if ub_checks() { 1 } else { 0 }
}

pub fn check_overflow() -> u8 {
    if overflow_checks() { 1 } else { 0 }
}
"#;
    let core_cap = Capture::new(core_src);
    let core_out = core_cap
        .command_with("core", true)
        .args([
            "--stdlib-crate=core",
            "--panic=abort",
            "--select=check_ub",
            "--select=check_overflow",
        ])
        .output()
        .unwrap();
    assert!(
        core_out.status.success(),
        "stdlib-core RuntimeChecks capture should succeed:\n{}\n{}",
        stdout(&core_out),
        stderr(&core_out)
    );
    let core_lean = std::fs::read_to_string(core_cap.output.join("Captured.lean")).unwrap();
    assert!(
        core_lean.contains("MirTy.bool")
            && core_lean.contains("ConstLit.scalar (BitVec.ofNat 128 0)"),
        "expected RuntimeChecks to lower to constant false bool in Captured.lean:\n{core_lean}"
    );
    assert!(
        !core_lean.contains(".unsupported"),
        "expected no unsupported AST nodes for RuntimeChecks:\n{core_lean}"
    );

    // 2. Match guards (`FakeRead` / `FalseEdge` pre-cleanup), `const fn` loops
    //    (`ConstEvalCounter` in CTFE), type annotations (`AscribeUserType`
    //    pre-cleanup), and drop scopes (`FalseUnwind` pre-cleanup) capture
    //    cleanly under Profile v2.
    let v2_src = br#"
pub const fn sum_loop(n: u32) -> u32 {
    let mut i: u32 = 0;
    let mut acc: u32 = 0;
    while i < n {
        acc = acc.wrapping_add(i);
        i = i.wrapping_add(1);
    }
    acc
}

pub fn match_guard_and_loop(x: u8, n: u32) -> u32 {
    let r: &u8 = &x;
    let base: u32 = match *r {
        v if v > 10 => (v - 10) as u32,
        v => (v as u32).wrapping_add(1),
    };
    base.wrapping_add(sum_loop(n))
}
"#;
    let v2_cap = Capture::new(v2_src);
    let v2_out = v2_cap
        .command()
        .args(["--panic=abort", "--select=match_guard_and_loop"])
        .output()
        .unwrap();
    assert!(
        v2_out.status.success(),
        "match guard + const fn loop Profile v2 capture should succeed:\n{}\n{}",
        stdout(&v2_out),
        stderr(&v2_out)
    );

    // 3. Non-no-op statements (`StatementKind::Intrinsic(Assume)`) are not
    //    collapsed into `Nop`: they route to Profile v2 and therefore stay
    //    refused fail-closed under Profile v1-only `--stdlib-crate=core`.
    let assume_src = br#"#![feature(no_core, lang_items, intrinsics)]
#![allow(internal_features)]
#![no_core]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}

impl Copy for bool {}
impl Copy for u8 {}

#[rustc_intrinsic]
pub unsafe fn assume(b: bool);

pub unsafe fn selected(b: bool) -> u8 {
    unsafe { assume(b) };
    0
}
"#;
    let assume_cap = Capture::new(assume_src);
    let assume_out = assume_cap
        .command_with("core", true)
        .args(["--stdlib-crate=core", "--select=selected"])
        .output()
        .unwrap();
    assert_eq!(assume_out.status.code(), Some(1), "{assume_out:?}");
    let assume_fail = status(&assume_out);
    assert_eq!(assume_fail["status"], "unsupported", "{assume_fail}");
    assert!(
        assume_fail
            .to_string()
            .contains("--stdlib-crate admits only Profile v1"),
        "expected Profile v1 refusal for Intrinsic::Assume under --stdlib-crate: {assume_fail}"
    );
    assume_cap.assert_no_capture_artifacts();
}

/// A diverging `core::hint::unreachable_unchecked()` call lowers to
/// `TerminatorKind.unreachable` under either panic strategy, because reaching
/// it is immediate undefined behavior, exactly like MIR `Unreachable`. Other
/// diverging `core` calls keep their own lowering: under `-Cpanic=unwind`,
/// `assert!(c)` calls `core::panicking::panic`, which is not undefined
/// behavior and stays `TerminatorKind.unsupported`.
#[test]
fn unreachable_unchecked_lowers_to_unreachable_under_either_panic_strategy() {
    let cases: [(&str, &[&str]); 2] = [("unwind", &[]), ("abort", &["--panic=abort"])];
    for (label, extra_args) in cases {
        let fix = Capture::new(
            b"pub fn selected(x: u8) -> u8 {\n\
              if x > 3 { unsafe { core::hint::unreachable_unchecked() } }\n\
              x }\n",
        );
        let out = fix.selected_command().args(extra_args).output().unwrap();
        assert!(out.status.success(), "{label}: {out:?}");
        let lean = fix.lean_source();
        assert!(
            lean.contains("TerminatorKind.unreachable")
                && !lean.contains("TerminatorKind.unsupported"),
            "{label}: unreachable_unchecked() must lower to TerminatorKind.unreachable:\n{lean}"
        );
        compile_captured_lean_if_trusted_sources_present(&fix.output.join("Captured.lean"));
    }

    let other = Capture::new(b"pub fn selected(x: u8) -> u8 { assert!(x != 0); x }\n");
    let out = other.selected_command().output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let lean = other.lean_source();
    assert!(
        !lean.contains("TerminatorKind.unreachable"),
        "other diverging core calls must not lower to TerminatorKind.unreachable:\n{lean}"
    );
    assert!(lean.contains("CoreCallOp.panicAbort"), "{lean}");

    let formatted =
        Capture::new(b"pub fn selected(x: u8) -> u8 { assert!(x != 0, \"x={x}\"); x }\n");
    let fmt_out = formatted.selected_command().output().unwrap();
    assert!(fmt_out.status.success(), "{fmt_out:?}");
    let fmt_lean = formatted.lean_source();
    assert!(
        !fmt_lean.contains("TerminatorKind.unreachable")
            && fmt_lean.contains("TerminatorKind.unsupported"),
        "formatted assert must lower to TerminatorKind.unsupported, not unreachable:\n{fmt_lean}"
    );
}

#[test]
fn captures_intra_crate_unsafe_fn_callee_as_profile_v2() {
    let source = br#"
pub unsafe fn unsafe_helper(x: u32) -> u32 {
    x.wrapping_add(1)
}

pub fn call_unsafe_helper(x: u32) -> u32 {
    unsafe { unsafe_helper(x) }
}
"#;
    let cap = Capture::new(source);
    let out = cap.command().arg("--select=call_unsafe_helper").output().unwrap();
    assert!(
        out.status.success(),
        "capture of intra-crate unsafe fn callee should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert!(
        bodies.iter().any(|b| {
            b["identity"].as_str().is_some_and(|s| s.ends_with("unsafe_helper"))
                && b["is_unsafe"] == true
        }),
        "expected captured callee body with is_unsafe=true: {bodies:?}"
    );
    let lean = cap.lean_source();
    assert!(lean.contains("mirProfileVersion := 2"), "{lean}");
    assert!(lean.contains("isUnsafe := true"), "{lean}");
    assert!(lean.contains("TerminatorKind.call\n"), "{lean}");
}

/// Under `--panic=abort`, recursive/field user `Drop::drop` glue (structs,
/// tuples, arrays, enums, `Option`, composite `ManuallyDrop` beside live
/// siblings, and `core::mem::drop`) plus sysroot `core::cell::Ref`/`RefMut`
/// drops under `--experimental-tree-borrows` elaborate and compile cleanly in
/// Lean.
#[test]
fn captures_elaborated_user_drops_composite_manually_drop_and_cell_ref_under_abort() {
    let source = br#"
extern crate alloc;
use alloc::boxed::Box;
use core::mem::ManuallyDrop;

pub struct Leaf {
    pub tag: u32,
}
impl Drop for Leaf {
    fn drop(&mut self) {
        self.tag = self.tag.wrapping_add(1);
    }
}

pub struct Outer {
    pub first: Leaf,
    pub skipped: ManuallyDrop<Box<u8>>,
    pub live_box: Box<u8>,
}
impl Drop for Outer {
    fn drop(&mut self) {
        self.first.tag = self.first.tag.wrapping_mul(2);
    }
}

pub enum Choice {
    Empty,
    One(Leaf),
}
impl Drop for Choice {
    fn drop(&mut self) {
        if let Choice::One(l) = self {
            l.tag = l.tag.wrapping_add(7);
        }
    }
}

pub fn drop_struct_and_mem_drop(x: u32) -> u32 {
    let o = Outer {
        first: Leaf { tag: x },
        skipped: ManuallyDrop::new(Box::new(1)),
        live_box: Box::new(2),
    };
    core::mem::drop(o);
    x
}

pub fn drop_tuple_array_option_enum(x: u32, flag: bool) -> u32 {
    let _tup = (Leaf { tag: x }, 42u8);
    let _arr = [Leaf { tag: 1 }, Leaf { tag: 2 }];
    let _opt = if flag { Some(Leaf { tag: 4 }) } else { None };
    let _ch = if flag { Choice::One(Leaf { tag: 5 }) } else { Choice::Empty };
    x
}
"#;
    let cap = Capture::new(source);
    let out = cap
        .command()
        .args([
            "--panic=abort",
            "--select=drop_struct_and_mem_drop",
            "--select=drop_tuple_array_option_enum",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "elaborated user drops should capture cleanly:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let lean = cap.lean_source();
    assert!(lean.contains("TerminatorKind.call"), "{lean}");
    compile_captured_lean_if_trusted_sources_present(&cap.output.join("Captured.lean"));

    // Sysroot `core::cell::Ref` / `RefMut` drops under Tree Borrows + abort.
    let cell_src = br#"
use core::cell::{Ref, RefMut};

pub fn drop_cell_ref<'a>(r: Ref<'a, [u8]>) {
    core::mem::drop(r);
}

pub fn drop_cell_ref_mut<'a>(_r: RefMut<'a, [u8]>) {}
"#;
    let cell_cap = Capture::new(cell_src);
    let cell_out = cell_cap
        .command()
        .args([
            "--panic=abort",
            "--experimental-tree-borrows",
            "--select=drop_cell_ref",
            "--select=drop_cell_ref_mut",
        ])
        .output()
        .unwrap();
    assert!(
        cell_out.status.success(),
        "sysroot cell::Ref/RefMut drops should capture cleanly:\n{}\n{}",
        stdout(&cell_out),
        stderr(&cell_out)
    );
    let cell_lean = cell_cap.lean_source();
    assert!(cell_lean.contains("CoreCallOp.cellGet"), "{cell_lean}");
    assert!(cell_lean.contains("CoreCallOp.cellReplace"), "{cell_lean}");
    assert!(cell_lean.contains("structFieldFacts"), "{cell_lean}");
    compile_captured_lean_if_trusted_sources_present(&cell_cap.output.join("Captured.lean"));
}

#[test]
fn captures_unwind_cleanup_blocks_resume_terminate_and_composite_drops() {
    let source = br#"
pub struct Leaf {
    pub tag: u32,
}

impl Drop for Leaf {
    fn drop(&mut self) {
        if self.tag == 0 {
            panic!("leaf");
        }
    }
}

pub struct Pair {
    pub a: Leaf,
    pub b: Leaf,
}

impl Drop for Pair {
    fn drop(&mut self) {
        if self.a.tag == 99 {
            panic!("pair");
        }
    }
}

pub enum Choice {
    Empty,
    One(Leaf),
}

impl Drop for Choice {
    fn drop(&mut self) {}
}

pub fn may_panic(flag: bool) {
    if flag {
        panic!("boom");
    }
}

pub fn unwind_single_and_composite(flag: bool, x: u32) -> u32 {
    let _p = Pair { a: Leaf { tag: x }, b: Leaf { tag: 1 } };
    let _t = (Leaf { tag: 2 }, 7u8);
    let _arr = [Leaf { tag: 3 }, Leaf { tag: 4 }];
    let _ch = if flag { Choice::One(Leaf { tag: 5 }) } else { Choice::Empty };
    may_panic(flag);
    x
}
"#;
    let cap = Capture::new(source);
    let out = cap
        .command()
        .args(["--select=unwind_single_and_composite"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "-Cpanic=unwind composite drop and cleanup capture should succeed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let manifest = cap.manifest();
    assert_eq!(manifest["program"]["mir_profile_version"], 2, "{manifest}");
    assert_eq!(manifest["program"]["panic"], "unwind", "{manifest}");
    let lean = cap.lean_source();
    assert!(lean.contains("cleanup := true"), "{lean}");
    assert!(lean.contains("UnwindAction.cleanup"), "{lean}");
    assert!(lean.contains("TerminatorKind.unwindResume"), "{lean}");
    assert!(lean.contains("UnwindAction.terminate"), "{lean}");
    compile_captured_lean_if_trusted_sources_present(&cap.output.join("Captured.lean"));

    // TB v3 `core::cell::Ref` / `RefMut` cleanup drops under `-Cpanic=unwind`.
    let cell_src = br#"
use core::cell::{Ref, RefMut};

pub fn may_panic(flag: bool) {
    if flag {
        panic!("boom");
    }
}

pub fn unwind_cell_ref<'a>(_r: Ref<'a, u32>, flag: bool) {
    may_panic(flag);
}

pub fn unwind_cell_ref_mut<'a>(_r: RefMut<'a, u32>, flag: bool) {
    may_panic(flag);
}
"#;
    let cell_cap = Capture::new(cell_src);
    let cell_out = cell_cap
        .command()
        .args([
            "--experimental-tree-borrows",
            "--select=unwind_cell_ref",
            "--select=unwind_cell_ref_mut",
        ])
        .output()
        .unwrap();
    assert!(
        cell_out.status.success(),
        "TB v3 cell::Ref/RefMut cleanup under -Cpanic=unwind should capture cleanly:\n{}\n{}",
        stdout(&cell_out),
        stderr(&cell_out)
    );
    let cell_lean = cell_cap.lean_source();
    assert!(cell_lean.contains("cleanup := true"), "{cell_lean}");
    assert!(cell_lean.contains("UnwindAction.cleanup"), "{cell_lean}");
    assert!(cell_lean.contains("TerminatorKind.unwindResume"), "{cell_lean}");
    assert!(cell_lean.contains("CoreCallOp.cellReplace"), "{cell_lean}");
    compile_captured_lean_if_trusted_sources_present(&cell_cap.output.join("Captured.lean"));
}
