// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_rustc_capture::family`:
//! - Member-independent MIR family lowering (`useRetag`, fail-closed
//!   `CopyForDeref`, `Drop`, non-folded `size_of::<T>`)
//! - Crate-level admission guards (errored sessions, spoofed `--extern alloc`,
//!   `--cfg miri`)
//! - `tcx.predicates_of` classifier + fail-closed unmapped checks
//! - Parity tripwire against concrete instance lowering (including local
//!   callees and negative unwind/type/const-fold checks)
//! - Real unmodified `zerocopy` generic wrapper lowering, parity, and Lean
//!   4.35 Type-0 (`levelParams = []`) elaboration (including non-prebuilt
//!   fallback and `u128::MAX` const generics)
//! - Negative canaries (#11 `.useRetag` erasure caught at `Box<u32>`, #15
//!   non-vacuous `hyp_dup` rejection of `&mut i32`, #16 duplicate `instName`,
//!   unmapped traits, trait-method calls, and generic const assertions)

#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_target;

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::Command,
    sync::{Mutex, Once},
};

use anneal_rustc_capture::family::{
    BuiltinHyp, ConstParamKind, FamilyBody, FamilyConstVal, FamilyGenArgs, FamilyRvalue,
    FamilyTerminator, HypClass, IntTy, IntWidth, PredicateDisposition, StructReprKind,
    check_parity, check_unique_inst_names, compare_normalized_bodies, configure_session,
    emit_lean_epilogue, emit_lean_family, emit_lean_gen_args, emit_lean_prelude,
    extract_closed_gen_args, extract_concrete_body, lower_family, override_session_queries,
};
use anneal_testkit::{default_lean_path, default_prebuilt_dir, default_rust_sysroot};
use rustc_hir::def::DefKind;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::LocalDefId;

static ICE_HOOK_ONCE: Once = Once::new();
static COMPILER_LOCK: Mutex<()> = Mutex::new(());

fn run_with_crate_source_edition<R: Send>(
    source: &str,
    crate_name: &str,
    edition: &str,
    extra_args: &[&str],
    f: impl for<'tcx> FnOnce(TyCtxt<'tcx>) -> R + Send,
) -> R {
    let dir = tempfile::tempdir().expect("create temporary crate dir");
    let src_path = dir.path().join("lib.rs");
    std::fs::write(&src_path, source).expect("write fixture crate");
    run_with_crate_file(&src_path, crate_name, edition, extra_args, f)
}

fn run_with_crate_source<R: Send>(
    source: &str,
    crate_name: &str,
    extra_args: &[&str],
    f: impl for<'tcx> FnOnce(TyCtxt<'tcx>) -> R + Send,
) -> R {
    run_with_crate_source_edition(source, crate_name, "2024", extra_args, f)
}

fn run_with_crate_file<R: Send>(
    crate_root: &Path,
    crate_name: &str,
    edition: &str,
    extra_args: &[&str],
    f: impl for<'tcx> FnOnce(TyCtxt<'tcx>) -> R + Send,
) -> R {
    run_with_crate_file_env(crate_root, crate_name, edition, extra_args, &[], f)
}

fn run_with_crate_file_env<R: Send>(
    crate_root: &Path,
    crate_name: &str,
    edition: &str,
    extra_args: &[&str],
    logical_env: &[(&str, &str)],
    f: impl for<'tcx> FnOnce(TyCtxt<'tcx>) -> R + Send,
) -> R {
    run_with_crate_file_env_opts(crate_root, crate_name, edition, extra_args, logical_env, true, f)
}

fn run_with_crate_file_env_opts<R: Send>(
    crate_root: &Path,
    crate_name: &str,
    edition: &str,
    extra_args: &[&str],
    logical_env: &[(&str, &str)],
    install_ctfe_hooks: bool,
    f: impl for<'tcx> FnOnce(TyCtxt<'tcx>) -> R + Send,
) -> R {
    let _guard = COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    ICE_HOOK_ONCE.call_once(|| {
        rustc_driver::install_ice_hook("https://github.com/google/anneal/issues/new", |_| ());
    });
    let sysroot = default_rust_sysroot().expect("resolve rustc sysroot");
    let mut args = vec![
        "anneal-rustc-capture-test".to_owned(),
        crate_root.to_string_lossy().into_owned(),
        format!("--crate-name={crate_name}"),
        format!("--edition={edition}"),
        "--crate-type=lib".to_owned(),
        "--emit=metadata".to_owned(),
        "--color=never".to_owned(),
        "-Copt-level=0".to_owned(),
        "-Cdebug-assertions=no".to_owned(),
        "-Coverflow-checks=no".to_owned(),
        "-Zmir-preserve-ub".to_owned(),
        "-Zmir-opt-level=0".to_owned(),
        "-Zallow-features=".to_owned(),
        "-Zthreads=1".to_owned(),
        "--sysroot".to_owned(),
        sysroot.to_string_lossy().into_owned(),
    ];
    for arg in extra_args {
        args.push((*arg).to_owned());
    }

    struct TestCallbacks<'a, F, R> {
        logical_env: &'a [(&'a str, &'a str)],
        install_ctfe_hooks: bool,
        func: Option<F>,
        result: Option<std::thread::Result<R>>,
    }

    impl<F, R> rustc_driver::Callbacks for TestCallbacks<'_, F, R>
    where
        F: for<'tcx> FnOnce(TyCtxt<'tcx>) -> R,
    {
        fn config(&mut self, config: &mut rustc_interface::interface::Config) {
            if self.install_ctfe_hooks {
                if self.logical_env.is_empty() {
                    config.override_queries = Some(override_session_queries);
                } else {
                    let declared: BTreeMap<String, String> = self
                        .logical_env
                        .iter()
                        .map(|&(k, v)| (k.to_owned(), v.to_owned()))
                        .collect();
                    configure_session(config, &declared)
                        .expect("configure_session with declared env");
                }
            } else {
                for &(key, value) in self.logical_env {
                    config.opts.logical_env.insert(key.to_owned(), value.to_owned());
                }
            }
        }

        fn after_analysis<'tcx>(
            &mut self,
            _: &rustc_interface::interface::Compiler,
            tcx: TyCtxt<'tcx>,
        ) -> rustc_driver::Compilation {
            assert!(tcx.dcx().has_errors().is_none(), "compiler fixture had errors");
            let func = self.func.take().expect("callback invoked once");
            self.result =
                Some(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| func(tcx))));
            rustc_driver::Compilation::Stop
        }
    }

    let mut callbacks =
        TestCallbacks { logical_env, install_ctfe_hooks, func: Some(f), result: None };
    rustc_driver::run_compiler(&args, &mut callbacks);
    match callbacks.result.expect("analysis callback must produce a result") {
        Ok(val) => val,
        Err(payload) => std::panic::resume_unwind(payload),
    }
}

fn find_local_fn(tcx: TyCtxt<'_>, needle: &str) -> LocalDefId {
    let mut matches = Vec::new();
    for local in tcx.hir_crate_items(()).definitions() {
        if matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn) {
            let path = tcx.def_path_str(local.to_def_id());
            if path == needle || path.ends_with(&format!("::{needle}")) {
                matches.push((path, local));
            }
        }
    }
    assert_eq!(matches.len(), 1, "expected unique match for `{needle}`, found {matches:?}");
    matches[0].1
}

fn check_instance_parity<'tcx>(
    tcx: TyCtxt<'tcx>,
    local: LocalDefId,
    family: &FamilyBody,
    args: ty::GenericArgsRef<'tcx>,
    callee_map: &BTreeMap<String, usize>,
) -> FamilyGenArgs {
    let typing_env = TypingEnv::fully_monomorphized();
    let instance = ty::Instance::try_resolve(tcx, typing_env, local.to_def_id(), args)
        .expect("try_resolve ok")
        .expect("resolved instance");
    let lookup = |id: &str| callee_map.get(id).copied();
    let gen_args =
        extract_closed_gen_args(tcx, family, instance, &lookup).expect("extract closed GenArgs");
    let concrete_body =
        extract_concrete_body(tcx, instance, &lookup).expect("extract concrete body");
    check_parity(family, &gen_args, &concrete_body).expect("family parity against concrete");
    gen_args
}

#[test]
fn member_independent_lowering_and_parity_invariants() {
    let src = r#"
#![allow(dead_code, unused_variables)]

pub fn retag_move<T>(x: T) -> T {
    x
}

pub fn drop_generic<T>(_x: T) {}

pub fn drop_two<T>(_a: T, _b: T) {}

pub fn size_of_generic<T>() -> usize {
    core::mem::size_of::<T>()
}

pub fn dup<T: Copy>(x: T) -> [T; 2] {
    [x, x]
}

pub fn ref_pair<T>(x: &T) -> (&T, usize) {
    (x, 1)
}

pub fn hrtb_copy<T>(x: T) -> T
where
    for<'a> &'a u32: Copy,
{
    x
}

pub fn make_box(v: u32) -> Box<u32> {
    Box::new(v)
}

pub fn irrelevant_bounds<'a, T: 'a + Send + Sync + Unpin + ?Sized>(x: &'a T) -> &'a T {
    x
}

pub fn local_helper_inc(v: u32) -> u32 {
    v.wrapping_add(1)
}

pub fn call_local_helper<T>(_x: T, v: u32) -> u32 {
    local_helper_inc(v)
}

pub fn const_u128_echo<const X: u128>() -> u128 {
    X
}

pub fn call_const_u128_max() -> u128 {
    const_u128_echo::<{ u128::MAX }>()
}

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Pair {
    pub a: u8,
    pub b: u64,
}

#[repr(transparent)]
pub struct Wrapper<T: ?Sized> {
    inner: T,
}

impl<T> Wrapper<T> {
    pub fn new(inner: T) -> Self {
        Wrapper { inner }
    }

    pub fn into_inner(w: Self) -> T {
        w.inner
    }
}

impl<T: ?Sized> Wrapper<T> {
    pub fn as_mut(w: &mut Self) -> &mut T {
        &mut w.inner
    }
}

pub fn wrap_twice<T>(x: T) -> Wrapper<Wrapper<T>> {
    Wrapper { inner: Wrapper { inner: x } }
}
"#;

    run_with_crate_source(src, "family_invariants", &["-Cpanic=abort"], |tcx| {
        let empty = BTreeMap::new();
        let make_box = find_local_fn(tcx, "make_box");
        let box_u32_ty =
            tcx.fn_sig(make_box.to_def_id()).instantiate_identity().skip_binder().output();
        let box_args = tcx.mk_args(&[box_u32_ty.into()]);

        // `.useRetag` preserved on param moves, normalized at retag-free `u32`.
        let retag_fn = find_local_fn(tcx, "retag_move");
        let retag_family = lower_family(tcx, retag_fn).expect("lower retag_move");
        let has_use_retag = retag_family.blocks.iter().any(|b| {
            b.statements.iter().any(|s| {
                matches!(
                    s,
                    anneal_rustc_capture::family::FamilyStatement::Assign {
                        value: FamilyRvalue::UseRetag { .. },
                        ..
                    }
                )
            })
        });
        assert!(has_use_retag, "retag_move<T> must emit UseRetag on parameter move");
        let u32_args = tcx.mk_args(&[tcx.types.u32.into()]);
        let ga_u32 = check_instance_parity(tcx, retag_fn, &retag_family, u32_args, &empty);
        let mut_ref_ty = ty::Ty::new_mut_ref(tcx, tcx.lifetimes.re_static, tcx.types.i32);
        let mut_ref_args = tcx.mk_args(&[mut_ref_ty.into()]);
        let ga_mut_ref = check_instance_parity(tcx, retag_fn, &retag_family, mut_ref_args, &empty);
        check_unique_inst_names(&[ga_u32, ga_mut_ref]).expect("unique instNames");

        // `Drop` retained on parameter-typed place (single and multi-drop).
        let drop_fn = find_local_fn(tcx, "drop_generic");
        let drop_family = lower_family(tcx, drop_fn).expect("lower drop_generic");
        let has_drop = drop_family
            .blocks
            .iter()
            .any(|b| matches!(b.terminator, FamilyTerminator::Drop { .. }));
        assert!(has_drop, "drop_generic<T> must retain Drop terminator on parameter place");
        check_instance_parity(tcx, drop_fn, &drop_family, u32_args, &empty);
        check_instance_parity(tcx, drop_fn, &drop_family, mut_ref_args, &empty);

        let drop_two_fn = find_local_fn(tcx, "drop_two");
        let drop_two_family = lower_family(tcx, drop_two_fn).expect("lower drop_two");
        assert_eq!(drop_two_family.schema.dropped_tys.len(), 2);
        check_instance_parity(tcx, drop_two_fn, &drop_two_family, u32_args, &empty);
        check_instance_parity(tcx, drop_two_fn, &drop_two_family, box_args, &empty);

        // 1(d). `core::mem::size_of::<T>()` never folded during lowering.
        let size_fn = find_local_fn(tcx, "size_of_generic");
        let size_family = lower_family(tcx, size_fn).expect("lower size_of_generic");
        let has_mem_size_of = size_family.blocks.iter().any(|b| {
            matches!(
                b.terminator,
                FamilyTerminator::CoreCall {
                    op: anneal_rustc_capture::family::FamilyCoreCallOp::MemSizeOf(_),
                    ..
                }
            )
        });
        assert!(has_mem_size_of, "size_of_generic<T> must keep CoreCallOp::MemSizeOf symbolic");
        check_instance_parity(tcx, size_fn, &size_family, u32_args, &empty);
        let arr_ty = ty::Ty::new_array(tcx, tcx.types.u8, 8);
        let arr_args = tcx.mk_args(&[arr_ty.into()]);
        check_instance_parity(tcx, size_fn, &size_family, arr_args, &empty);
        let pair_did = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "Pair")
            .expect("find Pair")
            .to_def_id();
        let pair_ty = ty::Ty::new_adt(tcx, tcx.adt_def(pair_did), ty::List::empty());
        let pair_args = tcx.mk_args(&[pair_ty.into()]);
        check_instance_parity(tcx, size_fn, &size_family, pair_args, &empty);
        let ovf_pair_ty = ty::Ty::new_tup(tcx, &[tcx.types.u32, tcx.types.bool]);
        let ovf_pair_args = tcx.mk_args(&[ovf_pair_ty.into()]);
        check_instance_parity(tcx, size_fn, &size_family, ovf_pair_args, &empty);

        // Open `MemSizeOf` layout cross-check must reject oversized arrays
        // (`SizeOverflow`) and unsupported v2 local types (`&mut &mut u32`).
        let oversized_arr_ty = ty::Ty::new_array(tcx, tcx.types.u8, 1u64 << 63);
        let oversized_args = tcx.mk_args(&[oversized_arr_ty.into()]);
        let oversized_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            size_fn.to_def_id(),
            oversized_args,
        )
        .unwrap()
        .unwrap();
        assert!(
            extract_closed_gen_args(tcx, &size_family, oversized_inst, &|_| None).is_err(),
            "oversized array size_of::<[u8; 1 << 63]> must fail closed in extract_closed_gen_args"
        );
        let nested_mut_ref_ty = ty::Ty::new_mut_ref(tcx, tcx.lifetimes.re_static, mut_ref_ty);
        let nested_mut_ref_args = tcx.mk_args(&[nested_mut_ref_ty.into()]);
        let nested_mut_ref_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            size_fn.to_def_id(),
            nested_mut_ref_args,
        )
        .unwrap()
        .unwrap();
        let err = extract_closed_gen_args(tcx, &size_family, nested_mut_ref_inst, &|_| None)
            .expect_err("size_of::<&mut &mut i32> must fail closed in extract_closed_gen_args");
        assert!(
            err.contains("unsupported core::mem::size_of"),
            "unexpected nested_mut_ref size_of error: {err}"
        );

        // `dup<T: Copy>` classifies `Copy` + `Sized` and passes parity (`u32`,
        // `Pair`, `[u8; 8]`).
        let dup_fn = find_local_fn(tcx, "dup");
        let dup_family = lower_family(tcx, dup_fn).expect("lower dup");
        assert!(
            dup_family.hypotheses.builtins.iter().any(|h| matches!(h, BuiltinHyp::CopyOk(_))),
            "dup<T: Copy> must record copyOkV2 hypothesis"
        );
        assert!(
            dup_family.hypotheses.builtins.iter().any(|h| matches!(h, BuiltinHyp::Sized(_))),
            "dup<T: Copy> must record sizedV2 hypothesis"
        );
        check_instance_parity(tcx, dup_fn, &dup_family, u32_args, &empty);
        let shared_ref_ty = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_static, tcx.types.i32);
        let shared_ref_args = tcx.mk_args(&[shared_ref_ty.into()]);
        let dup_ref_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            dup_fn.to_def_id(),
            shared_ref_args,
        )
        .unwrap()
        .unwrap();
        // Profile v2 arrays hold owned data, so `[&i32; 2]` is rejected in
        // `extract_closed_gen_args` (which validates via
        // `instantiate_concrete`).
        assert!(
            extract_closed_gen_args(tcx, &dup_family, dup_ref_inst, &|_| None).is_err(),
            "dup::<&i32> must fail closed in extract_closed_gen_args because [&i32; 2] is rejected"
        );
        check_instance_parity(tcx, dup_fn, &dup_family, pair_args, &empty);
        check_instance_parity(tcx, dup_fn, &dup_family, arr_args, &empty);

        // Unsatisfiable trait bounds (`Box<u32>` and `&mut i32` for
        // `dup<T: Copy>`) must fail closed in both `extract_closed_gen_args`
        // and `extract_concrete_body` via `resolve_concrete_instance`.
        for (label, bad_args) in [("Box<u32>", box_args), ("&mut i32", mut_ref_args)] {
            let bad_inst = ty::Instance::try_resolve(
                tcx,
                TypingEnv::fully_monomorphized(),
                dup_fn.to_def_id(),
                bad_args,
            )
            .unwrap()
            .unwrap();
            let err = extract_closed_gen_args(tcx, &dup_family, bad_inst, &|_| None)
                .expect_err(&format!("dup::<{label}> must fail closed in extract_closed_gen_args"));
            assert!(
                err.contains("predicates unsatisfied"),
                "unexpected dup::<{label}> GenArgs error: {err}"
            );
            let err = extract_concrete_body(tcx, bad_inst, &|_| None)
                .expect_err(&format!("dup::<{label}> must fail closed in extract_concrete_body"));
            assert!(
                err.contains("predicates unsatisfied"),
                "unexpected dup::<{label}> concrete error: {err}"
            );
        }

        // `ref_pair<T>(&T) -> (&T, usize)` passes parity across primitives
        // and non-primitives without member-dependent tuple divergence.
        let ref_pair_fn = find_local_fn(tcx, "ref_pair");
        let ref_pair_fam = lower_family(tcx, ref_pair_fn).expect("lower ref_pair");
        check_instance_parity(tcx, ref_pair_fn, &ref_pair_fam, u32_args, &empty);
        check_instance_parity(tcx, ref_pair_fn, &ref_pair_fam, pair_args, &empty);
        check_instance_parity(tcx, ref_pair_fn, &ref_pair_fam, arr_args, &empty);

        // Higher-ranked region binder in `where for<'a> &'a u32: Copy`.
        let hrtb_fn = find_local_fn(tcx, "hrtb_copy");
        let hrtb_fam = lower_family(tcx, hrtb_fn).expect("lower hrtb_copy");
        check_instance_parity(tcx, hrtb_fn, &hrtb_fam, u32_args, &empty);

        // Irrelevant bounds (`'a`, `Send`, `Sync`, `Unpin`, `?Sized`).
        let irrel_fn = find_local_fn(tcx, "irrelevant_bounds");
        let irrel_family = lower_family(tcx, irrel_fn).expect("lower irrelevant_bounds");
        let disps: Vec<_> =
            irrel_family.hypotheses.predicates.iter().map(|p| p.disposition).collect();
        assert!(disps.contains(&PredicateDisposition::ErasedLifetime));
        assert!(disps.contains(&PredicateDisposition::ThreadIsolation));
        assert!(disps.contains(&PredicateDisposition::UnpinOrAuto));
        assert!(disps.contains(&PredicateDisposition::MaybeSized));

        assert!(
            dup_family
                .hypotheses
                .predicates
                .iter()
                .any(|p| p.disposition == PredicateDisposition::Mapped(HypClass::BuiltinBound))
        );

        let irrel_args = tcx.mk_args(&[tcx.lifetimes.re_static.into(), tcx.types.u32.into()]);
        check_instance_parity(tcx, irrel_fn, &irrel_family, irrel_args, &empty);

        // Local-callee family parity resolves both `GenArgs.callees` and
        // concrete `extracted.resolve(...)` with the same callee map.
        let call_helper_fn = find_local_fn(tcx, "call_local_helper");
        let call_helper_family =
            lower_family(tcx, call_helper_fn).expect("lower call_local_helper");
        assert_eq!(call_helper_family.schema.callees.len(), 1);
        let mut callee_map = BTreeMap::new();
        callee_map.insert(call_helper_family.schema.callees[0].expected_identity.clone(), 7usize);
        let helper_ga =
            check_instance_parity(tcx, call_helper_fn, &call_helper_family, u32_args, &callee_map);
        assert_eq!(helper_ga.callees, vec![7usize]);

        // Full `u128::MAX` (`>= 2^127`) const generic round-trip + parity.
        let u128_fn = find_local_fn(tcx, "const_u128_echo");
        let u128_family = lower_family(tcx, u128_fn).expect("lower const_u128_echo");
        let u128_caller = find_local_fn(tcx, "call_const_u128_max");
        let u128_caller_mir = tcx.mir_drops_elaborated_and_const_checked(u128_caller).borrow();
        let u128_args = u128_caller_mir
            .basic_blocks
            .iter()
            .find_map(|bb| {
                let term = bb.terminator.as_ref()?;
                if let rustc_middle::mir::TerminatorKind::Call {
                    func: rustc_middle::mir::Operand::Constant(fc),
                    ..
                } = &term.kind
                    && let ty::FnDef(did, args) = *fc.const_.ty().kind()
                    && did == u128_fn.to_def_id()
                {
                    Some(args)
                } else {
                    None
                }
            })
            .expect("recover const_u128_echo args from call_const_u128_max");
        let u128_ga = check_instance_parity(tcx, u128_fn, &u128_family, u128_args, &empty);
        assert_eq!(u128_ga.consts, vec![FamilyConstVal::Unsigned(u128::MAX)]);

        // Negative parity checks on `CoreCallOp::MemSizeOf`: mismatched
        // `UnwindAction`, mismatched same-sized `ty`, and forbidden constant
        // folding must all fail closed.
        let size_u32_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            size_fn.to_def_id(),
            u32_args,
        )
        .unwrap()
        .unwrap();
        let size_u32_ga = extract_closed_gen_args(tcx, &size_family, size_u32_inst, &|_| None)
            .expect("extract GenArgs for size_of_generic::<u32>");
        let size_u32_concrete = extract_concrete_body(tcx, size_u32_inst, &|_| None)
            .expect("extract concrete size_of_generic::<u32>");

        // (a) Mismatched `UnwindAction` on `CoreCallOp::MemSizeOf`.
        let mut wrong_unwind_family = size_family.clone();
        let mut flipped_unwind = false;
        for blk in &mut wrong_unwind_family.blocks {
            if let FamilyTerminator::CoreCall {
                op: anneal_rustc_capture::family::FamilyCoreCallOp::MemSizeOf(_),
                unwind,
                ..
            } = &mut blk.terminator
            {
                *unwind = match *unwind {
                    anneal_rustc_capture::family::UnwindAction::Continue => {
                        anneal_rustc_capture::family::UnwindAction::Unreachable
                    }
                    _ => anneal_rustc_capture::family::UnwindAction::Continue,
                };
                flipped_unwind = true;
            }
        }
        assert!(flipped_unwind, "size_of_generic must contain MemSizeOf terminator");
        let wrong_unwind_body =
            wrong_unwind_family.instantiate_concrete(&size_u32_ga).expect("build wrong_unwind");
        let err = compare_normalized_bodies(&wrong_unwind_body, &size_u32_concrete)
            .expect_err("mismatched UnwindAction on MemSizeOf must fail parity");
        assert!(err.contains("parity terminator mismatch"), "unexpected unwind error: {err}");

        // (b) Mismatched same-sized type (`i32` vs `u32`) on `MemSizeOf`.
        let mut wrong_ty_family = size_family.clone();
        let i32_ty =
            anneal_rustc_capture::family::Ty::Int(IntTy { width: IntWidth::I32, signed: true });
        for blk in &mut wrong_ty_family.blocks {
            if let FamilyTerminator::CoreCall {
                op: anneal_rustc_capture::family::FamilyCoreCallOp::MemSizeOf(ty_slot),
                ..
            } = &mut blk.terminator
            {
                *ty_slot = anneal_rustc_capture::family::FamilyTy::Concrete(i32_ty.clone());
            }
        }
        let wrong_ty_body =
            wrong_ty_family.instantiate_concrete(&size_u32_ga).expect("build wrong_ty");
        let err = compare_normalized_bodies(&wrong_ty_body, &size_u32_concrete)
            .expect_err("mismatched same-sized MemSizeOf type (i32 vs u32) must fail parity");
        assert!(err.contains("parity terminator mismatch"), "unexpected type error: {err}");

        // (c) Forbidden constant folding of `MemSizeOf` into `Assign + Goto`.
        let mut folded_family = size_family.clone();
        let usize_ty =
            anneal_rustc_capture::family::Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        for blk in &mut folded_family.blocks {
            if let FamilyTerminator::CoreCall {
                op: anneal_rustc_capture::family::FamilyCoreCallOp::MemSizeOf(_),
                dst,
                target: Some(next_bb),
                ..
            } = blk.terminator.clone()
            {
                blk.statements.push(anneal_rustc_capture::family::FamilyStatement::Assign {
                    local: dst.local,
                    value: FamilyRvalue::Use {
                        operand: anneal_rustc_capture::family::FamilyOperand::Constant {
                            ty: anneal_rustc_capture::family::FamilyTy::Concrete(usize_ty.clone()),
                            val: anneal_rustc_capture::family::FamilyConst::Concrete(
                                anneal_rustc_capture::family::ConstLit::Scalar { bits: 4 },
                            ),
                        },
                        with_retag: false,
                    },
                });
                blk.terminator = FamilyTerminator::Goto { block: next_bb };
            }
        }
        let folded_body =
            folded_family.instantiate_concrete(&size_u32_ga).expect("build folded body");
        let err = compare_normalized_bodies(&folded_body, &size_u32_concrete)
            .expect_err("constant-folding MemSizeOf into Assign+Goto must fail parity");
        assert!(err.contains("parity"), "unexpected constant-fold error: {err}");

        // `#[repr(transparent)]` Wrapper<T> lowering, `GenArgs`, instantiation.
        // Concrete capture keys `Wrapper<u32>` by its whole instantiation.
        let w_new = find_local_fn(tcx, "Wrapper::<T>::new");
        let w_new_family = lower_family(tcx, w_new).expect("lower Wrapper::new");
        assert_eq!(w_new_family.schema.layouts[0].repr, StructReprKind::ReprTransparent);
        let w_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            w_new.to_def_id(),
            u32_args,
        )
        .unwrap()
        .unwrap();
        let w_ga = extract_closed_gen_args(tcx, &w_new_family, w_inst, &|_| None)
            .expect("extract GenArgs for Wrapper<u32>");
        assert_eq!(w_ga.layouts[0].size, 4);
        assert_eq!(w_ga.layouts[0].align_log2, 2);
        assert_eq!(w_ga.layouts[0].field_offsets, vec![0]);
        assert!(w_new_family.instantiate_concrete(&w_ga).is_ok());
        let w_concrete =
            extract_concrete_body(tcx, w_inst, &|_| None).expect("concrete Wrapper<u32>::new");
        // Family capture and concrete capture share `local_adt_instance_key`,
        // so `Wrapper<u32>::new` satisfies full parity.
        check_parity(&w_new_family, &w_ga, &w_concrete)
            .expect("family parity for Wrapper<u32>::new");

        let w_box_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            w_new.to_def_id(),
            box_args,
        )
        .unwrap()
        .unwrap();
        let w_box_ga = extract_closed_gen_args(tcx, &w_new_family, w_box_inst, &|_| None)
            .expect("extract GenArgs for Wrapper<Box<u32>>");
        assert!(w_new_family.instantiate_concrete(&w_box_ga).is_ok());

        let w_into = find_local_fn(tcx, "Wrapper::<T>::into_inner");
        let w_into_family = lower_family(tcx, w_into).expect("lower Wrapper::into_inner");
        let w_into_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            w_into.to_def_id(),
            u32_args,
        )
        .unwrap()
        .unwrap();
        let w_into_ga =
            extract_closed_gen_args(tcx, &w_into_family, w_into_inst, &|_| None).unwrap();
        assert!(w_into_family.instantiate_concrete(&w_into_ga).is_ok());

        let w_as_mut = find_local_fn(tcx, "Wrapper::<T>::as_mut");
        let w_as_mut_family = lower_family(tcx, w_as_mut).expect("lower Wrapper::as_mut");
        let w_as_mut_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            w_as_mut.to_def_id(),
            u32_args,
        )
        .unwrap()
        .unwrap();
        let w_as_mut_ga =
            extract_closed_gen_args(tcx, &w_as_mut_family, w_as_mut_inst, &|_| None).unwrap();
        assert!(w_as_mut_family.instantiate_concrete(&w_as_mut_ga).is_ok());

        let slice_u8_ty = ty::Ty::new_slice(tcx, tcx.types.u8);
        let slice_args = tcx.mk_args(&[slice_u8_ty.into()]);
        let w_unsized_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            w_as_mut.to_def_id(),
            slice_args,
        )
        .unwrap()
        .unwrap();
        assert!(
            extract_closed_gen_args(tcx, &w_as_mut_family, w_unsized_inst, &|_| None).is_err(),
            "unsized Wrapper<[u8]> must fail closed in extract_closed_gen_args"
        );

        // Nested non-recursive generic struct `Wrapper<Wrapper<T>>` must lower,
        // extract both layout slots, and instantiate cleanly.
        let wt_fn = find_local_fn(tcx, "wrap_twice");
        let wt_family = lower_family(tcx, wt_fn).expect("lower wrap_twice");
        assert_eq!(wt_family.schema.layouts.len(), 2);
        let wt_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            wt_fn.to_def_id(),
            u32_args,
        )
        .unwrap()
        .unwrap();
        let wt_ga = extract_closed_gen_args(tcx, &wt_family, wt_inst, &|_| None)
            .expect("extract GenArgs for wrap_twice::<u32>");
        assert_eq!(wt_ga.layouts.len(), 2);
        assert_eq!(wt_ga.layouts[0].size, 4);
        assert_eq!(wt_ga.layouts[1].size, 4);
        assert!(wt_family.instantiate_concrete(&wt_ga).is_ok());
    });

    // Rust 2015 `#![no_std]` `panic!("boom")` expands directly to
    // `core::panicking::panic("boom")` with `&'static str`, exercising
    // `FamilyTerminator::CoreCall` `PanicAbort` and `ConstLit::RodataRef`
    // instance-argument parity.
    let panic_src = r#"#![no_std]
pub fn panic_generic<T>(_x: T) -> ! {
    panic!("boom")
}
"#;
    run_with_crate_source_edition(
        panic_src,
        "panic_2015_family",
        "2015",
        &["-Cpanic=abort"],
        |tcx| {
            let empty = BTreeMap::new();
            let u32_args = tcx.mk_args(&[tcx.types.u32.into()]);
            let panic_fn = find_local_fn(tcx, "panic_generic");
            let panic_family = lower_family(tcx, panic_fn).expect("lower panic_generic");
            assert!(panic_family.blocks.iter().any(|b| matches!(
                b.terminator,
                FamilyTerminator::CoreCall {
                    op: anneal_rustc_capture::family::FamilyCoreCallOp::PanicAbort,
                    ..
                }
            )));
            check_instance_parity(tcx, panic_fn, &panic_family, u32_args, &empty);
        },
    );
}

#[test]
fn box_use_retag_parity_and_canary11() {
    let src = r#"
pub fn retag_move<T>(x: T) -> T {
    x
}

pub fn make_box(v: u32) -> Box<u32> {
    Box::new(v)
}

pub fn drop_generic<T>(_x: T) {}

pub fn drop_two<T>(_a: T, _b: T) {}
"#;
    run_with_crate_source(src, "box_retag_parity", &["-Cpanic=abort"], |tcx| {
        let empty = BTreeMap::new();
        // Recover exact `Box<u32>` (with Global alloc) from `make_box` sig.
        let make_box = find_local_fn(tcx, "make_box");
        let sig = tcx.fn_sig(make_box.to_def_id()).instantiate_identity().skip_binder();
        let box_u32_ty = sig.output();
        let box_args = tcx.mk_args(&[box_u32_ty.into()]);

        // Parity passes at `T = Box<u32>` for `retag_move` and `drop_generic`.
        let retag_fn = find_local_fn(tcx, "retag_move");
        let retag_family = lower_family(tcx, retag_fn).expect("lower retag_move");
        let ga_box = check_instance_parity(tcx, retag_fn, &retag_family, box_args, &empty);

        let drop_fn = find_local_fn(tcx, "drop_generic");
        let drop_family = lower_family(tcx, drop_fn).expect("lower drop_generic");
        let ga_drop_box = check_instance_parity(tcx, drop_fn, &drop_family, box_args, &empty);

        // Canary #11: if a buggy family lowering erased `.useRetag` to `.use`,
        // parity MUST catch it at `T = Box<u32>` (does not erase retag).
        let mut erased_family = retag_family.clone();
        for blk in &mut erased_family.blocks {
            for stmt in &mut blk.statements {
                if let anneal_rustc_capture::family::FamilyStatement::Assign { value, .. } = stmt
                    && let FamilyRvalue::UseRetag { operand } = value
                {
                    *value = FamilyRvalue::Use { operand: operand.clone(), with_retag: false };
                }
            }
        }
        let inst_erased = erased_family.instantiate_concrete(&ga_box).expect("erased body builds");
        let typing_env = TypingEnv::fully_monomorphized();
        let instance = ty::Instance::try_resolve(tcx, typing_env, retag_fn.to_def_id(), box_args)
            .unwrap()
            .unwrap();
        let concrete_box = extract_concrete_body(tcx, instance, &|_| None).unwrap();
        let err = compare_normalized_bodies(&inst_erased, &concrete_box)
            .expect_err("Canary #11: erasing UseRetag at Box<u32> must fail parity");
        assert!(err.contains("parity"), "unexpected error for Canary #11: {err}");

        // Canary #12: if a buggy family lowering elided `Drop` to `Goto` at a
        // type with real drop glue (`T = Box<u32>`), parity MUST catch it.
        let mut erased_drop_family = drop_family.clone();
        let mut erased_any_drop = false;
        for blk in &mut erased_drop_family.blocks {
            if let FamilyTerminator::Drop { target, .. } = blk.terminator {
                blk.terminator = FamilyTerminator::Goto { block: target };
                erased_any_drop = true;
            }
        }
        assert!(erased_any_drop, "drop_generic must contain Drop terminator");
        let inst_erased_drop = erased_drop_family
            .instantiate_concrete(&ga_drop_box)
            .expect("erased drop body builds");
        let drop_inst = ty::Instance::try_resolve(tcx, typing_env, drop_fn.to_def_id(), box_args)
            .unwrap()
            .unwrap();
        let concrete_drop_box = extract_concrete_body(tcx, drop_inst, &|_| None).unwrap();
        let err = compare_normalized_bodies(&inst_erased_drop, &concrete_drop_box)
            .expect_err("Canary #12: erasing Drop at Box<u32> must fail parity");
        assert!(
            err.contains("parity terminator mismatch"),
            "unexpected error for Canary #12: {err}"
        );
    });
}

#[test]
fn negative_canaries_and_fail_closed_rejections() {
    let src = r#"
#![allow(dead_code)]

pub trait Custom {
    fn f(&self) -> u32;
}

impl Custom for u32 {
    fn f(&self) -> u32 {
        *self
    }
}

pub fn bad_clone_bound<T: Clone>(x: T) -> T {
    x
}

pub fn bad_trait_call<T: Custom>(x: &T) -> u32 {
    x.f()
}

pub fn bad_concrete_trait_call(x: &u32) -> u32 {
    x.f()
}

pub fn bad_const_assert<T>() -> usize {
    const {
        assert!(!core::mem::needs_drop::<T>());
    }
    0
}

pub fn bad_option_param<T>(x: Option<T>) -> Option<T> {
    x
}

pub fn bad_range_param<T>(x: core::ops::Range<T>) -> core::ops::Range<T> {
    x
}

pub fn bad_tup_pair<T: Copy>(x: T) -> (T, T) {
    (x, x)
}

pub fn bad_tup_bool<T>(x: T) -> (T, bool) {
    (x, false)
}

#[repr(C, packed)]
pub struct PackedWrap<T>(pub T);

pub fn bad_packed_wrap<T>(x: T) -> PackedWrap<T> {
    PackedWrap(x)
}

pub struct RecNode<T> {
    pub val: T,
    pub next: Option<Box<RecNode<T>>>,
}

pub struct RecNodeDirect<T> {
    pub val: T,
    pub next: Box<RecNodeDirect<T>>,
}

pub fn bad_rec_struct<T>(x: RecNodeDirect<T>) -> RecNodeDirect<T> {
    x
}

pub struct MutualA<T> {
    pub val: T,
    pub next: Box<MutualB<T>>,
}

pub struct MutualB<T> {
    pub back: Box<MutualA<T>>,
}

pub fn bad_mutual_rec_struct<T>(x: MutualA<T>) -> MutualA<T> {
    x
}

#[unsafe(no_mangle)]
pub extern "Rust" fn bad_no_mangle<T>(x: T) -> T {
    x
}

pub enum DropEnum {
    A,
}

impl Drop for DropEnum {
    fn drop(&mut self) {}
}

pub fn drop_any<T>(_x: T) {}

pub fn bad_size_of_nested_mut_ref<T>(_x: T) -> usize {
    core::mem::size_of::<&mut &mut u32>()
}

pub fn bad_size_of_ptr_vec<T>(_x: T) -> usize {
    core::mem::size_of::<*const Vec<u8>>()
}

pub fn bad_size_of_ref_array<T>(_x: T) -> usize {
    core::mem::size_of::<[&u32; 2]>()
}
"#;
    run_with_crate_source(src, "neg_canaries", &["-Cpanic=abort"], |tcx| {
        for (name, expected_substr) in [
            ("bad_clone_bound", "unmapped trait predicate"),
            ("bad_trait_call", "trait-method"),
            ("bad_concrete_trait_call", "trait-method"),
            ("bad_const_assert", "generic const"),
            ("bad_option_param", "member-dependent"),
            ("bad_range_param", "member-dependent"),
            ("bad_tup_pair", "member-dependent"),
            ("bad_tup_bool", "member-dependent"),
            ("bad_packed_wrap", "packed"),
            ("bad_rec_struct", "recursive generic struct"),
            ("bad_mutual_rec_struct", "recursive generic struct"),
            ("bad_no_mangle", "NO_MANGLE"),
            ("bad_size_of_nested_mut_ref", "unsupported core::mem::size_of"),
            ("bad_size_of_ptr_vec", "unsupported core::mem::size_of"),
            ("bad_size_of_ref_array", "unsupported core::mem::size_of"),
        ] {
            let local = find_local_fn(tcx, name);
            let err =
                lower_family(tcx, local).expect_err(&format!("expected `{name}` to fail closed"));
            assert!(
                err.contains(expected_substr),
                "`{name}` error `{err}` missing expected `{expected_substr}`"
            );
        }

        // Fieldless custom-Drop enum must fail closed on Drop extraction.
        let drop_any = find_local_fn(tcx, "drop_any");
        let drop_fam = lower_family(tcx, drop_any).expect("lower drop_any");
        let de_did = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "DropEnum")
            .expect("find DropEnum")
            .to_def_id();
        let de_ty = ty::Ty::new_adt(tcx, tcx.adt_def(de_did), ty::List::empty());
        let de_args = tcx.mk_args(&[de_ty.into()]);
        let de_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            drop_any.to_def_id(),
            de_args,
        )
        .unwrap()
        .unwrap();
        let err = extract_closed_gen_args(tcx, &drop_fam, de_inst, &|_| None)
            .expect_err("DropEnum must fail closed in extract_closed_gen_args");
        assert!(err.contains("Drop"), "unexpected DropEnum error: {err}");
    });

    // ConstParamKind::encode_const_lit boundaries (including i128, u128::MAX,
    // and char).
    let i128_kind = ConstParamKind::Int(IntTy { width: IntWidth::I128, signed: true });
    assert!(i128_kind.encode_const_lit(FamilyConstVal::Signed(i128::MIN)).is_ok());
    assert!(i128_kind.encode_const_lit(FamilyConstVal::Signed(i128::MAX)).is_ok());
    assert!(i128_kind.encode_const_lit(FamilyConstVal::Signed(-1)).is_ok());
    let u128_kind = ConstParamKind::Int(IntTy { width: IntWidth::I128, signed: false });
    assert!(u128_kind.encode_const_lit(FamilyConstVal::Unsigned(u128::MAX)).is_ok());
    assert!(u128_kind.encode_const_lit(FamilyConstVal::Unsigned(1u128 << 127)).is_ok());
    assert!(u128_kind.encode_const_lit(FamilyConstVal::Signed(-1)).is_err());
    let i8_kind = ConstParamKind::Int(IntTy { width: IntWidth::I8, signed: true });
    assert!(i8_kind.encode_const_lit(FamilyConstVal::Signed(-5)).is_ok());
    assert!(i8_kind.encode_const_lit(FamilyConstVal::Signed(128)).is_err());
    assert!(ConstParamKind::Char.encode_const_lit(FamilyConstVal::Unsigned('a' as u128)).is_ok());
    assert!(ConstParamKind::Char.encode_const_lit(FamilyConstVal::Unsigned(0xD800)).is_err());

    // Canary #16: duplicate `instName` must fail closed.
    let a1 = FamilyGenArgs {
        tys: vec![],
        consts: vec![],
        layouts: vec![],
        callees: vec![],
        inst_name: "rust-path-v1::dup::<u32>".to_owned(),
    };
    let a2 = a1.clone();
    assert!(check_unique_inst_names(&[a1, a2]).is_err());
}

fn run_with_crate_source_errored_session<R: Send>(
    source: &str,
    f: impl for<'tcx> FnOnce(TyCtxt<'tcx>) -> R + Send,
) -> R {
    let _guard = COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    ICE_HOOK_ONCE.call_once(|| {
        rustc_driver::install_ice_hook("https://github.com/google/anneal/issues/new", |_| ());
    });
    static USING_INTERNAL_FEATURES: std::sync::atomic::AtomicBool =
        std::sync::atomic::AtomicBool::new(false);
    let sysroot = default_rust_sysroot().expect("resolve rustc sysroot");
    let mut opts = rustc_session::config::Options::default();
    opts.sysroot.explicit = Some(sysroot.clone());
    opts.sysroot.default = sysroot;
    opts.crate_types = vec![rustc_session::config::CrateType::Rlib];
    opts.edition = rustc_span::edition::Edition::Edition2024;
    opts.optimize = rustc_session::config::OptLevel::No;
    opts.debug_assertions = false;
    opts.cg.overflow_checks = Some(false);
    opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort);
    opts.unstable_opts.mir_preserve_ub = true;
    opts.unstable_opts.mir_opt_level = Some(0);
    opts.unstable_opts.allow_features = Some(Vec::new());
    let config = rustc_interface::Config {
        opts,
        crate_cfg: Vec::new(),
        crate_check_cfg: Vec::new(),
        input: rustc_session::config::Input::Str {
            name: rustc_span::FileName::Custom("errored_session_test".into()),
            input: source.to_owned(),
        },
        output_dir: None,
        output_file: None,
        ice_file: None,
        file_loader: None,
        lint_caps: Default::default(),
        psess_created: None,
        track_state: None,
        register_lints: None,
        override_queries: Some(override_session_queries),
        extra_symbols: Vec::new(),
        make_codegen_backend: None,
        using_internal_features: &USING_INTERNAL_FEATURES,
    };
    let mut result = None;
    let _ = rustc_driver::catch_fatal_errors(|| {
        rustc_interface::run_compiler(config, |compiler| {
            let krate = rustc_interface::passes::parse(&compiler.sess);
            rustc_interface::passes::create_and_enter_global_ctxt(compiler, krate, |tcx| {
                result = Some(f(tcx));
            });
        });
    });
    result.expect("global_ctxt callback must produce a result")
}

#[test]
fn crate_admission_guards_reject_errors_spoofed_alloc_and_cfg_miri() {
    // Capture a valid `FamilyBody` in a clean session so we can also pass it
    // to `extract_closed_gen_args` inside the errored and spoofed sessions.
    let clean_src = "pub fn id<T>(x: T) -> T { x }\n";
    let clean_family =
        run_with_crate_source(clean_src, "clean_id_ref", &["-Cpanic=abort"], |tcx| {
            let id_fn = find_local_fn(tcx, "id");
            lower_family(tcx, id_fn).expect("lower clean id")
        });

    // 1. Errored compilation session: target generic fn `id<T>` is clean, but
    //    `unrelated_error` triggers a real `E0308` type error via `tcx.typeck`.
    //    All three public entry points must fail closed.
    let err_src = r#"
pub fn id<T>(x: T) -> T {
    x
}

pub fn unrelated_error() -> u32 {
    "not a u32"
}
"#;
    run_with_crate_source_errored_session(err_src, |tcx| {
        let bad_fn = find_local_fn(tcx, "unrelated_error");
        let _ = tcx.typeck(bad_fn);
        assert!(tcx.dcx().has_errors().is_some(), "fixture must trigger a compiler error");

        let id_fn = find_local_fn(tcx, "id");
        let u32_args = tcx.mk_args(&[tcx.types.u32.into()]);
        let inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            id_fn.to_def_id(),
            u32_args,
        )
        .unwrap()
        .unwrap();

        let err =
            lower_family(tcx, id_fn).expect_err("lower_family must fail closed on errored session");
        assert!(err.contains("diagnostics"), "unexpected lower_family error: {err}");

        let err = extract_closed_gen_args(tcx, &clean_family, inst, &|_| None)
            .expect_err("extract_closed_gen_args must fail closed on errored session");
        assert!(err.contains("diagnostics"), "unexpected extract_closed_gen_args error: {err}");

        let err = extract_concrete_body(tcx, inst, &|_| None)
            .expect_err("extract_concrete_body must fail closed on errored session");
        assert!(err.contains("diagnostics"), "unexpected extract_concrete_body error: {err}");
    });

    // 2. Spoofed non-sysroot `--extern alloc=...`: compile a fake `alloc`
    //    crate into a tempdir and pass `--extern alloc=<fake.rlib>`. All three
    //    public entry points must reject it via `verify_sysroot_only_crates`.
    let spoof_dir = tempfile::tempdir().expect("create spoof alloc dir");
    let fake_alloc_rs = spoof_dir.path().join("alloc.rs");
    let fake_alloc_rlib = spoof_dir.path().join("liballoc.rlib");
    std::fs::write(
        &fake_alloc_rs,
        "#![no_std]\npub mod vec { pub struct Vec<T>(pub T); }\npub mod alloc { pub struct Global; }\n",
    )
    .expect("write fake alloc crate");
    let sysroot = default_rust_sysroot().expect("resolve sysroot");
    let rustc_bin = sysroot.join("bin/rustc");
    let build_fake = Command::new(&rustc_bin)
        .arg("--crate-name=alloc")
        .arg("--crate-type=rlib")
        .arg("--edition=2024")
        .arg("--sysroot")
        .arg(&sysroot)
        .arg("-o")
        .arg(&fake_alloc_rlib)
        .arg(&fake_alloc_rs)
        .output()
        .expect("compile fake alloc rlib");
    assert!(
        build_fake.status.success(),
        "compile fake alloc rlib failed:\n{}",
        String::from_utf8_lossy(&build_fake.stderr)
    );

    let spoof_client_src = "#![no_std]\nextern crate alloc;\npub fn id<T>(x: T) -> T { x }\npub fn use_fake<T>(v: alloc::vec::Vec<T>) -> alloc::vec::Vec<T> { v }\n";
    let extern_flag = format!("--extern=alloc={}", fake_alloc_rlib.display());
    run_with_crate_source(
        spoof_client_src,
        "spoof_alloc_client",
        &["-Cpanic=abort", &extern_flag],
        |tcx| {
            let id_fn = find_local_fn(tcx, "id");
            let use_fake_fn = find_local_fn(tcx, "use_fake");
            let u32_args = tcx.mk_args(&[tcx.types.u32.into()]);
            let inst = ty::Instance::try_resolve(
                tcx,
                TypingEnv::fully_monomorphized(),
                id_fn.to_def_id(),
                u32_args,
            )
            .unwrap()
            .unwrap();

            assert!(
                lower_family(tcx, use_fake_fn).is_err(),
                "lower_family must reject spoofed --extern alloc"
            );
            assert!(
                lower_family(tcx, id_fn).is_err(),
                "lower_family must reject any crate loaded with spoofed --extern alloc"
            );
            assert!(
                extract_closed_gen_args(tcx, &clean_family, inst, &|_| None).is_err(),
                "extract_closed_gen_args must reject spoofed --extern alloc"
            );
            assert!(
                extract_concrete_body(tcx, inst, &|_| None).is_err(),
                "extract_concrete_body must reject spoofed --extern alloc"
            );
        },
    );

    // 3. `--cfg miri` must fail closed across family entry points.
    run_with_crate_source(clean_src, "miri_cfg_family", &["-Cpanic=abort", "--cfg=miri"], |tcx| {
        let id_fn = find_local_fn(tcx, "id");
        let err = lower_family(tcx, id_fn).expect_err("lower_family must reject --cfg miri");
        assert!(err.contains("miri"), "unexpected --cfg miri error: {err}");
    });

    // Helper asserting all three public entry points fail closed with a
    // message matching `expected_substr`.
    let assert_all_three_fail = |tcx: TyCtxt<'_>, family: &FamilyBody, expected_substr: &str| {
        let id_fn = find_local_fn(tcx, "id");
        let u32_args = tcx.mk_args(&[tcx.types.u32.into()]);
        let inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            id_fn.to_def_id(),
            u32_args,
        )
        .unwrap()
        .unwrap();
        let err = lower_family(tcx, id_fn)
            .expect_err(&format!("lower_family must reject ({expected_substr})"));
        assert!(
            err.contains(expected_substr),
            "lower_family expected `{expected_substr}` in error: {err}"
        );
        let err = extract_closed_gen_args(tcx, family, inst, &|_| None)
            .expect_err(&format!("extract_closed_gen_args must reject ({expected_substr})"));
        assert!(
            err.contains(expected_substr),
            "extract_closed_gen_args expected `{expected_substr}` in error: {err}"
        );
        let err = extract_concrete_body(tcx, inst, &|_| None)
            .expect_err(&format!("extract_concrete_body must reject ({expected_substr})"));
        assert!(
            err.contains(expected_substr),
            "extract_concrete_body expected `{expected_substr}` in error: {err}"
        );
    };

    // 4. `-Cpanic=immediate-abort` must fail closed on all three entry points.
    run_with_crate_source(
        clean_src,
        "imm_abort_family",
        &["-Zunstable-options", "-Cpanic=immediate-abort"],
        |tcx| assert_all_three_fail(tcx, &clean_family, "panic strategy"),
    );

    // 5. `-Coverflow-checks=yes` must fail closed on all three entry points.
    run_with_crate_source(
        clean_src,
        "ovf_yes_family",
        &["-Cpanic=abort", "-Coverflow-checks=yes"],
        |tcx| assert_all_three_fail(tcx, &clean_family, "-Coverflow-checks=no"),
    );

    // 6. Ambient built-in macros (`line!()`, `file!()`) must fail closed on
    //    all three entry points.
    let line_src = r#"
pub fn id<T>(x: T) -> T { x }
pub fn ambient_line() -> u32 { line!() }
"#;
    run_with_crate_source(line_src, "ambient_line_family", &["-Cpanic=abort"], |tcx| {
        assert_all_three_fail(tcx, &clean_family, "line!()");
    });
    let file_src = r#"
pub fn id<T>(x: T) -> T { x }
pub fn ambient_file() -> &'static str { file!() }
"#;
    run_with_crate_source(file_src, "ambient_file_family", &["-Cpanic=abort"], |tcx| {
        assert_all_three_fail(tcx, &clean_family, "file!()");
    });

    // 7. Unaudited CTFE constants (both direct `Location::caller().line()` and
    //    transitive `const fn` calling `Location::caller().line()`) must fail
    //    closed on all three entry points.
    let ctfe_loc_src = r#"
const BAD_LINE: usize = core::panic::Location::caller().line() as usize;
pub fn id<T>(x: T) -> T {
    let _ = BAD_LINE;
    x
}
"#;
    run_with_crate_source(ctfe_loc_src, "ctfe_loc_family", &["-Cpanic=abort"], |tcx| {
        assert_all_three_fail(tcx, &clean_family, "Location");
    });

    let ctfe_transitive_loc_src = r#"
#[track_caller]
const fn tracked_line() -> usize {
    core::panic::Location::caller().line() as usize
}
const BAD_TRANSITIVE: usize = tracked_line();
pub fn id<T>(x: T) -> T {
    let _ = BAD_TRANSITIVE;
    x
}
"#;
    run_with_crate_source(
        ctfe_transitive_loc_src,
        "ctfe_transitive_loc_family",
        &["-Cpanic=abort"],
        |tcx| {
            assert_all_three_fail(tcx, &clean_family, "Location");
        },
    );

    // 8. A session that does NOT install `family::override_session_queries`
    //    must fail closed on all three entry points even after prior sessions
    //    installed hooks in the same process.
    let no_hook_dir = tempfile::tempdir().expect("create no-hook crate dir");
    let no_hook_src = no_hook_dir.path().join("lib.rs");
    std::fs::write(&no_hook_src, clean_src).expect("write no-hook crate");
    run_with_crate_file_env_opts(
        &no_hook_src,
        "no_ctfe_hooks_family",
        "2024",
        &["-Cpanic=abort"],
        &[],
        false,
        |tcx| assert_all_three_fail(tcx, &clean_family, "CTFE query hooks"),
    );

    // 9. Phase-0 crate tripwire selftest via `logical_env` must fail closed.
    let tw_dir = tempfile::tempdir().expect("create tripwire crate dir");
    let tw_src = tw_dir.path().join("lib.rs");
    std::fs::write(&tw_src, clean_src).expect("write tripwire crate");
    run_with_crate_file_env(
        &tw_src,
        "tripwire_crate_family",
        "2024",
        &["-Cpanic=abort"],
        &[("ANNEAL_PHASE0_TRIPWIRE_SELFTEST", "ITREE-DEMO_CRATE-000000000001")],
        |tcx| assert_all_three_fail(tcx, &clean_family, "ITREE-DEMO_CRATE-000000000001"),
    );

    // 10. Undeclared `option_env!()` access must fail closed on all three
    //     public entry points via `check_env_depinfo`.
    let undecl_env_src = r#"
pub fn id<T>(x: T) -> T { x }
pub fn read_env() -> Option<&'static str> { option_env!("ANNEAL_UNDECLARED_TEST_VAR") }
"#;
    run_with_crate_source(undecl_env_src, "undeclared_env_family", &["-Cpanic=abort"], |tcx| {
        assert_all_three_fail(tcx, &clean_family, "ANNEAL_UNDECLARED_TEST_VAR");
    });

    // 11. Item-less `#[link(name = ...)]` native-library directives must fail
    //     closed on all three public entry points.
    let native_link_src = r#"
#[link(name = "anneal_nonexistent_native_lib")]
unsafe extern "C" {}
pub fn id<T>(x: T) -> T { x }
"#;
    run_with_crate_source(native_link_src, "native_link_family", &["-Cpanic=abort"], |tcx| {
        assert_all_three_fail(tcx, &clean_family, "native libraries");
    });

    // 12. Incremental compilation (`-Cincremental=<dir>`) must fail closed on
    //     all three entry points.
    let inc_dir = tempfile::tempdir().expect("create incremental cache dir");
    let inc_arg = format!("-Cincremental={}", inc_dir.path().display());
    run_with_crate_source(clean_src, "incremental_family", &["-Cpanic=abort", &inc_arg], |tcx| {
        assert_all_three_fail(tcx, &clean_family, "-Cincremental")
    });

    // 13. Non-default MIR-pass and UB-check flags (`-Zmir-enable-passes`,
    //     `-Zinline-mir`, `-Zunsound-mir-opts`, `-Zub-checks=yes`) must fail
    //     closed on all three entry points.
    run_with_crate_source(
        clean_src,
        "mir_enable_passes_family",
        &["-Cpanic=abort", "-Zmir-enable-passes=+RemovePlaceMention"],
        |tcx| assert_all_three_fail(tcx, &clean_family, "-Zmir-enable-passes"),
    );
    run_with_crate_source(
        clean_src,
        "inline_mir_family",
        &["-Cpanic=abort", "-Zinline-mir=yes"],
        |tcx| assert_all_three_fail(tcx, &clean_family, "-Zinline-mir"),
    );
    run_with_crate_source(
        clean_src,
        "unsound_mir_opts_family",
        &["-Cpanic=abort", "-Zunsound-mir-opts"],
        |tcx| assert_all_three_fail(tcx, &clean_family, "-Zunsound-mir-opts"),
    );
    run_with_crate_source(
        clean_src,
        "ub_checks_yes_family",
        &["-Cpanic=abort", "-Zub-checks=yes"],
        |tcx| assert_all_three_fail(tcx, &clean_family, "-Zub-checks"),
    );

    // 14. Raw compiler `--env-set K=V` must fail closed on all three entry
    //     points instead of tautologically satisfying `check_env_depinfo`.
    let raw_env_src = r#"
pub fn id<T>(x: T) -> T { x }
pub fn read_raw_env() -> &'static str { env!("ANNEAL_RAW_ENV_SET_TEST") }
"#;
    run_with_crate_source(
        raw_env_src,
        "raw_env_set_family",
        &["-Cpanic=abort", "-Zunstable-options", "--env-set", "ANNEAL_RAW_ENV_SET_TEST=spoofed"],
        |tcx| assert_all_three_fail(tcx, &clean_family, "--env-set"),
    );

    // 15. `configure_session` must also fail closed if raw `--env-set` already
    //     populated `config.opts.logical_env`.
    {
        let _guard = COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let dir = tempfile::tempdir().expect("create raw env-set config dir");
        let src_path = dir.path().join("lib.rs");
        std::fs::write(&src_path, clean_src).expect("write clean crate");
        let sysroot = default_rust_sysroot().expect("resolve rustc sysroot");
        let args = vec![
            "anneal-rustc-capture-test".to_owned(),
            src_path.to_string_lossy().into_owned(),
            "--crate-name=raw_env_set_configure_session".to_owned(),
            "--edition=2024".to_owned(),
            "--crate-type=lib".to_owned(),
            "--emit=metadata".to_owned(),
            "-Cpanic=abort".to_owned(),
            "-Copt-level=0".to_owned(),
            "-Cdebug-assertions=no".to_owned(),
            "-Coverflow-checks=no".to_owned(),
            "-Zmir-preserve-ub".to_owned(),
            "-Zmir-opt-level=0".to_owned(),
            "-Zallow-features=".to_owned(),
            "-Zunstable-options".to_owned(),
            "--env-set".to_owned(),
            "ANNEAL_RAW_ENV_SET_TEST=spoofed".to_owned(),
            "--sysroot".to_owned(),
            sysroot.to_string_lossy().into_owned(),
        ];
        struct RawEnvCheckCallbacks {
            observed_err: Option<String>,
            observed_ctrl_err: Option<String>,
        }
        impl rustc_driver::Callbacks for RawEnvCheckCallbacks {
            fn config(&mut self, config: &mut rustc_interface::interface::Config) {
                let declared =
                    BTreeMap::from([("CARGO_PKG_VERSION".to_owned(), "0.8.64".to_owned())]);
                self.observed_err = configure_session(config, &declared).err();
                config.opts.logical_env.clear();
                let bad_ctrl =
                    BTreeMap::from([("BAD\naxiom evil : False".to_owned(), "v".to_owned())]);
                self.observed_ctrl_err = configure_session(config, &bad_ctrl).err();
                config.override_queries = Some(override_session_queries);
            }

            fn after_analysis<'tcx>(
                &mut self,
                _: &rustc_interface::interface::Compiler,
                _: TyCtxt<'tcx>,
            ) -> rustc_driver::Compilation {
                rustc_driver::Compilation::Stop
            }
        }
        let mut cb = RawEnvCheckCallbacks { observed_err: None, observed_ctrl_err: None };
        rustc_driver::run_compiler(&args, &mut cb);
        let err = cb
            .observed_err
            .expect("configure_session must reject pre-existing raw --env-set entries");
        assert!(err.contains("--env-set"), "unexpected configure_session error: {err}");
        let ctrl_err = cb
            .observed_ctrl_err
            .expect("configure_session must reject control characters in declared_env keys");
        assert!(
            ctrl_err.contains("invalid declared environment variable name"),
            "unexpected configure_session ctrl error: {ctrl_err}"
        );
    }
}

#[test]
fn callee_defid_collisions_shadowing_and_generic_struct_ambiguity_fail_closed() {
    let src = r#"
#![allow(dead_code, unused_variables)]

// 1. Two distinct same-named helpers in sibling blocks produce the same
//    printed `canonical_def_path` (`sibling_helpers::helper`).
pub fn sibling_helpers<T>(_x: &T) -> u32 {
    let a = {
        fn helper() -> u32 { 1 }
        helper()
    };
    let b = {
        fn helper() -> u32 { 2 }
        helper()
    };
    a + b
}

// 2. Two distinct non-colliding helpers and a single helper called twice.
pub fn distinct_a() -> u32 { 10 }
pub fn distinct_b() -> u32 { 20 }

pub fn call_two_distinct<T>(_x: &T) -> u32 {
    distinct_a() + distinct_b()
}

pub fn call_same_twice<T>(_x: &T) -> u32 {
    distinct_a() + distinct_a()
}

// 3. Crate-local `mod core` shadowing external crate `core`.
pub mod core {
    pub fn shadowed_generic<T>(x: T) -> T {
        x
    }

    pub fn shadowed_helper() -> u32 {
        42
    }

    #[repr(C)]
    pub struct ShadowStruct(pub u32);

    #[repr(C)]
    pub struct ShadowGeneric<T>(pub T);
}

pub fn call_shadowed_callee<T>(_x: &T) -> u32 {
    crate::core::shadowed_helper()
}

pub fn use_shadowed_generic_struct<T>(x: T) -> crate::core::ShadowGeneric<T> {
    crate::core::ShadowGeneric(x)
}

// Top-level inherent impl whose Self type references `crate::core::ShadowGeneric`,
// exercising `find_shadowed_impl_header_component`.
impl<T> crate::core::ShadowGeneric<T> {
    pub fn wrap_via_impl(x: T) -> Self {
        Self(x)
    }
}

pub fn id_plain<T>(x: T) -> T {
    x
}

// 5. Raw-identifier (`r#...`) local callee and generic struct.
pub fn r#type() -> u32 {
    77
}

pub fn call_raw_ident_callee<T>(_x: &T) -> u32 {
    r#type()
}

#[repr(C)]
pub struct r#match<T>(pub T);

pub fn wrap_raw_ident_struct<T>(x: T) -> r#match<T> {
    r#match(x)
}

// 6. Drop-generic with NonZero<u32> / Option<NonZero<u32>> / Box<NonZero<u32>>.
pub fn drop_nonzero_generic<T>(_x: T) {}

// 4. Two distinct generic structs with the same printed path in sibling blocks.
pub fn sibling_generic_structs<T: Copy>(flag: bool, x: T) -> T {
    if flag {
        #[repr(C)]
        struct S<U>(U);
        S(x).0
    } else {
        #[repr(C)]
        struct S<U>(U, U);
        S(x, x).0
    }
}
"#;

    run_with_crate_source(src, "callee_collision_and_shadowing", &["-Cpanic=abort"], |tcx| {
        let u32_args = tcx.mk_args(&[tcx.types.u32.into()]);
        let typing_env = TypingEnv::fully_monomorphized();

        // 1. Sibling-block same-named helpers must fail closed in BOTH
        //    `lower_family` and `extract_concrete_body`.
        let sib_fn = find_local_fn(tcx, "sibling_helpers");
        let fam_err = lower_family(tcx, sib_fn)
            .expect_err("sibling-block same-name helpers must fail closed in lower_family");
        assert!(
            fam_err.contains("ambiguous"),
            "unexpected sibling_helpers lower_family error: {fam_err}"
        );
        let sib_inst = ty::Instance::try_resolve(tcx, typing_env, sib_fn.to_def_id(), u32_args)
            .unwrap()
            .unwrap();
        let con_err = extract_concrete_body(tcx, sib_inst, &|_| Some(1)).expect_err(
            "sibling-block same-name helpers must fail closed in extract_concrete_body",
        );
        assert!(
            con_err.contains("ambiguous"),
            "unexpected sibling_helpers extract_concrete_body error: {con_err}"
        );

        // 2a. Calling the SAME local helper twice deduplicates cleanly to
        //     one slot.
        let same_fn = find_local_fn(tcx, "call_same_twice");
        let same_fam = lower_family(tcx, same_fn).expect("call_same_twice lowers cleanly");
        assert_eq!(same_fam.schema.callees.len(), 1);
        let mut callee_map = BTreeMap::new();
        callee_map.insert("rust-path-v1::distinct_a".to_owned(), 1usize);
        let _ = check_instance_parity(tcx, same_fn, &same_fam, u32_args, &callee_map);

        // 2b. Calling two distinct helpers succeeds with distinct body indices
        //     and fails closed if mapped to the same body index.
        let two_fn = find_local_fn(tcx, "call_two_distinct");
        let two_fam = lower_family(tcx, two_fn).expect("call_two_distinct lowers cleanly");
        assert_eq!(two_fam.schema.callees.len(), 2);
        callee_map.insert("rust-path-v1::distinct_b".to_owned(), 2usize);
        let _ = check_instance_parity(tcx, two_fn, &two_fam, u32_args, &callee_map);

        let two_inst = ty::Instance::try_resolve(tcx, typing_env, two_fn.to_def_id(), u32_args)
            .unwrap()
            .unwrap();
        let aliased_ga_err = extract_closed_gen_args(tcx, &two_fam, two_inst, &|_| Some(1))
            .expect_err(
                "mapping distinct callees to same body index must fail in extract_closed_gen_args",
            );
        assert!(
            aliased_ga_err.contains("same body index"),
            "unexpected aliased GenArgs error: {aliased_ga_err}"
        );
        let aliased_con_err = extract_concrete_body(tcx, two_inst, &|_| Some(1)).expect_err(
            "mapping distinct callees to same body index must fail in extract_concrete_body",
        );
        assert!(
            aliased_con_err.contains("same body index"),
            "unexpected aliased concrete error: {aliased_con_err}"
        );

        // 3a. Family root under crate-local `mod core` must fail closed across
        //     `lower_family` and `extract_concrete_body`.
        let shadow_fn = find_local_fn(tcx, "core::shadowed_generic");
        let err = lower_family(tcx, shadow_fn)
            .expect_err("crate-local mod core root must fail closed in lower_family");
        assert!(err.contains("shadows an external crate"), "unexpected error: {err}");
        let shadow_inst =
            ty::Instance::try_resolve(tcx, typing_env, shadow_fn.to_def_id(), u32_args)
                .unwrap()
                .unwrap();
        let err = extract_concrete_body(tcx, shadow_inst, &|_| None)
            .expect_err("crate-local mod core root must fail closed in extract_concrete_body");
        assert!(err.contains("shadows an external crate"), "unexpected error: {err}");

        // 3b. Local callee under crate-local `mod core` must fail closed in
        //     BOTH `lower_family` and `extract_concrete_body`.
        let call_shadow_fn = find_local_fn(tcx, "call_shadowed_callee");
        let err = lower_family(tcx, call_shadow_fn)
            .expect_err("crate-local mod core callee must fail closed in lower_family");
        assert!(err.contains("shadows an external crate"), "unexpected error: {err}");
        let call_shadow_inst =
            ty::Instance::try_resolve(tcx, typing_env, call_shadow_fn.to_def_id(), u32_args)
                .unwrap()
                .unwrap();
        let err = extract_concrete_body(tcx, call_shadow_inst, &|_| Some(1))
            .expect_err("crate-local mod core callee must fail closed in extract_concrete_body");
        assert!(err.contains("shadows an external crate"), "unexpected error: {err}");

        // 3c. Generic struct under crate-local `mod core` and impl header
        //     referencing `crate::core::ShadowGeneric` must fail closed.
        let use_shadow_struct = find_local_fn(tcx, "use_shadowed_generic_struct");
        let err = lower_family(tcx, use_shadow_struct)
            .expect_err("crate-local mod core generic struct must fail closed in lower_family");
        assert!(err.contains("shadows an external crate"), "unexpected error: {err}");

        let impl_shadow_fn = find_local_fn(tcx, "wrap_via_impl");
        let err = lower_family(tcx, impl_shadow_fn).expect_err(
            "impl header referencing crate-local mod core must fail closed in lower_family",
        );
        assert!(err.contains("shadowing an external crate"), "unexpected error: {err}");
        let impl_shadow_inst =
            ty::Instance::try_resolve(tcx, typing_env, impl_shadow_fn.to_def_id(), u32_args)
                .unwrap()
                .unwrap();
        let err = extract_concrete_body(tcx, impl_shadow_inst, &|_| None).expect_err(
            "impl header referencing crate-local mod core must fail closed in extract_concrete_body",
        );
        assert!(err.contains("shadowing an external crate"), "unexpected error: {err}");

        // 3d. Clean generic function instantiated with a type argument from
        //     crate-local `mod core` (`crate::core::ShadowStruct`) must fail
        //     closed in `extract_closed_gen_args` and `extract_concrete_body`.
        let plain_fn = find_local_fn(tcx, "id_plain");
        let plain_fam = lower_family(tcx, plain_fn).expect("id_plain lowers cleanly");
        let shadow_struct_did = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| {
                tcx.def_kind(*d) == DefKind::Struct
                    && tcx.def_path_str(d.to_def_id()) == "core::ShadowStruct"
            })
            .expect("find core::ShadowStruct")
            .to_def_id();
        let shadow_struct_ty =
            ty::Ty::new_adt(tcx, tcx.adt_def(shadow_struct_did), ty::List::empty());
        let shadow_arg = tcx.mk_args(&[shadow_struct_ty.into()]);
        let shadow_arg_inst =
            ty::Instance::try_resolve(tcx, typing_env, plain_fn.to_def_id(), shadow_arg)
                .unwrap()
                .unwrap();
        let err = extract_closed_gen_args(tcx, &plain_fam, shadow_arg_inst, &|_| None)
            .expect_err("type arg from crate-local mod core must fail in extract_closed_gen_args");
        assert!(err.contains("shadowing an external crate"), "unexpected error: {err}");
        let err = extract_concrete_body(tcx, shadow_arg_inst, &|_| None)
            .expect_err("type arg from crate-local mod core must fail in extract_concrete_body");
        assert!(err.contains("shadowing an external crate"), "unexpected error: {err}");

        // 4. Sibling-block same-named generic structs must fail closed in
        //    `lower_family`.
        let sib_struct_fn = find_local_fn(tcx, "sibling_generic_structs");
        let err = lower_family(tcx, sib_struct_fn)
            .expect_err("sibling-block same-name generic structs must fail closed");
        assert!(err.contains("ambiguous"), "unexpected sibling_generic_structs error: {err}");

        // 5. Raw-identifier (`r#...`) local callees and generic structs must
        //    resolve cleanly in `lower_family`, `extract_closed_gen_args`, and
        //    `extract_concrete_body`.
        let raw_callee_fn = find_local_fn(tcx, "call_raw_ident_callee");
        let raw_callee_fam =
            lower_family(tcx, raw_callee_fn).expect("call_raw_ident_callee lowers cleanly");
        assert_eq!(raw_callee_fam.schema.callees.len(), 1);
        let mut raw_map = BTreeMap::new();
        raw_map.insert(raw_callee_fam.schema.callees[0].expected_identity.clone(), 5usize);
        let _ = check_instance_parity(tcx, raw_callee_fn, &raw_callee_fam, u32_args, &raw_map);

        let raw_struct_fn = find_local_fn(tcx, "wrap_raw_ident_struct");
        let raw_struct_fam =
            lower_family(tcx, raw_struct_fn).expect("wrap_raw_ident_struct lowers cleanly");
        let raw_struct_inst =
            ty::Instance::try_resolve(tcx, typing_env, raw_struct_fn.to_def_id(), u32_args)
                .unwrap()
                .unwrap();
        let raw_struct_ga =
            extract_closed_gen_args(tcx, &raw_struct_fam, raw_struct_inst, &|_| None)
                .expect("wrap_raw_ident_struct extracts closed GenArgs");
        assert_eq!(raw_struct_ga.layouts.len(), 1);

        // 6. `NonZero<u32>`, `Option<NonZero<u32>>`, and `Box<NonZero<u32>>`
        //    must pass Drop validation in `extract_closed_gen_args`.
        let drop_nz_fn = find_local_fn(tcx, "drop_nonzero_generic");
        let drop_nz_fam =
            lower_family(tcx, drop_nz_fn).expect("drop_nonzero_generic lowers cleanly");
        let nz_did = tcx
            .get_diagnostic_item(rustc_span::Symbol::intern("NonZero"))
            .expect("NonZero diagnostic item");
        let nz_u32 =
            ty::Ty::new_adt(tcx, tcx.adt_def(nz_did), tcx.mk_args(&[tcx.types.u32.into()]));
        let opt_did = tcx.lang_items().option_type().expect("Option lang item");
        let opt_nz_u32 = ty::Ty::new_adt(tcx, tcx.adt_def(opt_did), tcx.mk_args(&[nz_u32.into()]));
        let box_did = tcx.lang_items().owned_box().expect("Box lang item");
        let box_adt = tcx.adt_def(box_did);
        let box_generics = tcx.generics_of(box_did);
        let mut box_args_vec = vec![nz_u32.into()];
        if box_generics.own_params.len() >= 2 {
            let alloc_ty = tcx
                .try_normalize_erasing_regions(
                    typing_env,
                    tcx.type_of(box_generics.own_params[1].def_id).instantiate_identity(),
                )
                .expect("Box Global allocator");
            box_args_vec.push(alloc_ty.into());
        }
        let box_nz_u32 = ty::Ty::new_adt(tcx, box_adt, tcx.mk_args(&box_args_vec));
        for (label, arg_ty) in [
            ("NonZero<u32>", nz_u32),
            ("Option<NonZero<u32>>", opt_nz_u32),
            ("Box<NonZero<u32>>", box_nz_u32),
        ] {
            let args = tcx.mk_args(&[arg_ty.into()]);
            let inst = ty::Instance::try_resolve(tcx, typing_env, drop_nz_fn.to_def_id(), args)
                .unwrap()
                .unwrap();
            extract_closed_gen_args(tcx, &drop_nz_fam, inst, &|_| None)
                .unwrap_or_else(|e| panic!("drop_nonzero_generic::<{label}> failed: {e}"));
        }
    });
}

#[test]
fn local_callee_and_core_call_admission_fail_closed() {
    let src = r#"
#![allow(dead_code)]

unsafe extern "C" {
    fn foreign_helper() -> u32;
}

extern "C" fn local_c_helper() -> u32 {
    7
}

unsafe extern "C" fn local_unsafe_c_helper() -> u32 {
    8
}

#[unsafe(no_mangle)]
pub fn local_no_mangle_helper() -> u32 {
    9
}

unsafe fn local_unsafe_helper() -> u32 {
    11
}

pub fn call_foreign<T>(_x: &T) -> u32 {
    unsafe { foreign_helper() }
}

pub fn call_local_c<T>(_x: &T) -> u32 {
    local_c_helper()
}

pub unsafe fn call_local_unsafe_c<T>(_x: &T) -> u32 {
    unsafe { local_unsafe_c_helper() }
}

pub fn call_local_no_mangle<T>(_x: &T) -> u32 {
    local_no_mangle_helper()
}

pub fn call_local_unsafe<T>(_x: &T) -> u32 {
    unsafe { local_unsafe_helper() }
}

pub unsafe fn unsafe_family_call_local_unsafe<T>(_p: *mut T) -> u32 {
    unsafe { local_unsafe_helper() }
}

#[repr(C)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

pub fn slice_is_empty_closed_array(s: &[[u8; 4]]) -> bool {
    s.is_empty()
}

pub fn slice_is_empty_generic<T>(s: &[T]) -> bool {
    s.is_empty()
}

pub fn size_of_ptr_generic<T>() -> usize {
    core::mem::size_of::<*const T>()
}

pub fn size_of_arr2_generic<T>() -> usize {
    core::mem::size_of::<[T; 2]>()
}

pub struct BoundedOwner;

impl BoundedOwner
where
    u32: Copy,
{
    pub fn bounded_helper() -> u32 {
        1
    }
}

pub fn call_bounded_inherent<T>(_x: &T) -> u32 {
    BoundedOwner::bounded_helper()
}

#[repr(C)]
pub struct Tagged<T, const N: usize>(pub T);

pub fn use_tagged<T, const N: usize>(x: Tagged<T, N>) -> Tagged<T, N> {
    x
}

#[repr(C)]
pub struct GenPair<A, B> {
    pub first: A,
    pub second: B,
}

pub fn pair_with_option<T>(x: GenPair<T, Option<u32>>) -> GenPair<T, Option<u32>> {
    x
}

pub fn size_of_option_arr<const N: usize>() -> usize {
    core::mem::size_of::<[Option<u32>; N]>()
}

pub fn size_of_option_arr_3() -> usize {
    size_of_option_arr::<3>()
}
"#;
    run_with_crate_source(src, "callee_and_core_neg", &["-Cpanic=abort"], |tcx| {
        let err = lower_family(tcx, find_local_fn(tcx, "call_foreign"))
            .expect_err("ForeignFn decl callee must fail closed");
        assert!(err.contains("foreign"), "unexpected foreign callee error: {err}");

        let err = lower_family(tcx, find_local_fn(tcx, "call_local_c"))
            .expect_err("local extern \"C\" fn callee must fail closed");
        assert!(err.contains("extern \"Rust\""), "unexpected extern C callee error: {err}");

        let err = lower_family(tcx, find_local_fn(tcx, "call_local_unsafe_c"))
            .expect_err("local unsafe extern \"C\" fn callee must fail closed");
        assert!(err.contains("extern \"Rust\""), "unexpected unsafe extern C callee error: {err}");

        let err = lower_family(tcx, find_local_fn(tcx, "call_local_no_mangle"))
            .expect_err("local #[no_mangle] callee must fail closed");
        assert!(err.contains("NO_MANGLE"), "unexpected codegen_attrs callee error: {err}");

        let call_unsafe_fn = find_local_fn(tcx, "call_local_unsafe");
        let call_unsafe_fam = lower_family(tcx, call_unsafe_fn)
            .expect("intra-crate extern \"Rust\" unsafe fn callee is admitted in Profile v2");
        assert!(!call_unsafe_fam.is_unsafe);
        assert_eq!(call_unsafe_fam.schema.callees.len(), 1);
        let mut unsafe_callee_map = BTreeMap::new();
        unsafe_callee_map.insert(
            call_unsafe_fam.schema.callees[0].expected_identity.clone(),
            4usize,
        );
        let _ = check_instance_parity(
            tcx,
            call_unsafe_fn,
            &call_unsafe_fam,
            tcx.mk_args(&[tcx.types.u32.into()]),
            &unsafe_callee_map,
        );

        let unsafe_fam_fn = find_local_fn(tcx, "unsafe_family_call_local_unsafe");
        let unsafe_fam = lower_family(tcx, unsafe_fam_fn)
            .expect("generic unsafe fn calling intra-crate unsafe fn lowers cleanly");
        assert!(unsafe_fam.is_unsafe);
        assert_eq!(unsafe_fam.schema.callees.len(), 1);
        let _ = check_instance_parity(
            tcx,
            unsafe_fam_fn,
            &unsafe_fam,
            tcx.mk_args(&[tcx.types.u32.into()]),
            &unsafe_callee_map,
        );

        let err = lower_family(tcx, find_local_fn(tcx, "slice_is_empty_closed_array"))
            .expect_err("closed SliceIsEmpty on &[[u8; 4]] must fail closed");
        assert!(err.contains("isSizedNoRefV2Ty"), "unexpected closed SliceIsEmpty error: {err}");

        let sie_fn = find_local_fn(tcx, "slice_is_empty_generic");
        let sie_fam = lower_family(tcx, sie_fn).expect("lower slice_is_empty_generic");
        assert_eq!(sie_fam.schema.slice_is_empty_elems.len(), 1);
        let arr4_ty = ty::Ty::new_array(tcx, tcx.types.u8, 4);
        let arr4_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            sie_fn.to_def_id(),
            tcx.mk_args(&[arr4_ty.into()]),
        )
        .unwrap()
        .unwrap();
        let err = extract_closed_gen_args(tcx, &sie_fam, arr4_inst, &|_| None)
            .expect_err("SliceIsEmpty GenArgs at [u8; 4] must fail closed");
        assert!(err.contains("isSizedNoRefV2Ty"), "unexpected SliceIsEmpty [u8; 4] error: {err}");

        let pair_def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "Pair")
            .expect("find Pair");
        let pair_ty = ty::Ty::new_adt(tcx, tcx.adt_def(pair_def.to_def_id()), ty::List::empty());
        let pair_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            sie_fn.to_def_id(),
            tcx.mk_args(&[pair_ty.into()]),
        )
        .unwrap()
        .unwrap();
        let err = extract_closed_gen_args(tcx, &sie_fam, pair_inst, &|_| None)
            .expect_err("SliceIsEmpty GenArgs at struct Pair must fail closed");
        assert!(err.contains("isSizedNoRefV2Ty"), "unexpected SliceIsEmpty Pair error: {err}");

        let sz_arr_fn = find_local_fn(tcx, "size_of_arr2_generic");
        let sz_arr_fam = lower_family(tcx, sz_arr_fn).expect("lower size_of_arr2_generic");
        let ref_u32 = ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, tcx.types.u32);
        let sz_arr_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            sz_arr_fn.to_def_id(),
            tcx.mk_args(&[ref_u32.into()]),
        )
        .unwrap()
        .unwrap();
        assert!(
            extract_closed_gen_args(tcx, &sz_arr_fam, sz_arr_inst, &|_| None).is_err(),
            "size_of::<[T; 2]>() at T = &u32 must fail closed"
        );

        let err = lower_family(tcx, find_local_fn(tcx, "call_bounded_inherent"))
            .expect_err("non-generic method inside bounded inherent impl must fail closed");
        assert!(
            err.contains("generic or bounded"),
            "unexpected bounded inherent callee error: {err}"
        );

        // Generic structs with unused const generic parameters are now admitted
        // because every generic argument is captured in `LayoutSlot` and hashed
        // into `local_adt_instance_key`, yielding distinct nominal layout IDs.
        let tagged_fn = find_local_fn(tcx, "use_tagged");
        let tagged_fam =
            lower_family(tcx, tagged_fn).expect("lower use_tagged with unused const param");
        let empty = BTreeMap::new();
        let one = ty::Const::from_target_usize(tcx, 1);
        let two = ty::Const::from_target_usize(tcx, 2);
        let tagged_1 = check_instance_parity(
            tcx,
            tagged_fn,
            &tagged_fam,
            tcx.mk_args(&[tcx.types.u32.into(), one.into()]),
            &empty,
        );
        let tagged_2 = check_instance_parity(
            tcx,
            tagged_fn,
            &tagged_fam,
            tcx.mk_args(&[tcx.types.u32.into(), two.into()]),
            &empty,
        );
        assert_ne!(
            tagged_1.layouts[0].id, tagged_2.layouts[0].id,
            "Tagged<u32, 1> and Tagged<u32, 2> must carry distinct StructLayout.id values"
        );
        check_unique_inst_names(&[tagged_1, tagged_2]).expect("unique Tagged instNames");

        // Closed `Option<u32>` inside generic struct args and `size_of`
        // templates succeeds symmetrically in both `lower_family` and
        // `extract_closed_gen_args`, and distinct instantiations receive
        // distinct nominal `StructLayout.id`s.
        let pair_opt_fn = find_local_fn(tcx, "pair_with_option");
        let pair_opt_fam = lower_family(tcx, pair_opt_fn).expect("lower pair_with_option");
        let pair_opt_u32_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            pair_opt_fn.to_def_id(),
            tcx.mk_args(&[tcx.types.u32.into()]),
        )
        .unwrap()
        .unwrap();
        let pair_opt_u64_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            pair_opt_fn.to_def_id(),
            tcx.mk_args(&[tcx.types.u64.into()]),
        )
        .unwrap()
        .unwrap();
        let ga_u32 = extract_closed_gen_args(tcx, &pair_opt_fam, pair_opt_u32_inst, &|_| None)
            .expect("extract GenArgs for pair_with_option::<u32>");
        let ga_u64 = extract_closed_gen_args(tcx, &pair_opt_fam, pair_opt_u64_inst, &|_| None)
            .expect("extract GenArgs for pair_with_option::<u64>");
        assert_ne!(
            ga_u32.layouts[0].id, ga_u64.layouts[0].id,
            "distinct generic struct instantiations must carry distinct StructLayout.id values"
        );
        assert!(pair_opt_fam.instantiate_concrete(&ga_u32).is_ok());
        assert!(pair_opt_fam.instantiate_concrete(&ga_u64).is_ok());

        let opt_arr_fn = find_local_fn(tcx, "size_of_option_arr");
        let opt_arr_fam = lower_family(tcx, opt_arr_fn).expect("lower size_of_option_arr");
        let c3 = ty::Const::from_target_usize(tcx, 3);
        let opt_arr_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            opt_arr_fn.to_def_id(),
            tcx.mk_args(&[c3.into()]),
        )
        .unwrap()
        .unwrap();
        let ga_opt_arr = extract_closed_gen_args(tcx, &opt_arr_fam, opt_arr_inst, &|_| None)
            .expect("extract GenArgs for size_of_option_arr::<3>");
        assert!(opt_arr_fam.instantiate_concrete(&ga_opt_arr).is_ok());
    });
}

fn compile_lean_module(
    lean_bin: &Path,
    src_root: &Path,
    lean_path: &str,
    out_lib: &Path,
    rel: &str,
) {
    let src = src_root.join(format!("{rel}.lean"));
    assert!(src.is_file(), "missing Lean source {}", src.display());
    let olean = out_lib.join(format!("{rel}.olean"));
    if let Some(parent) = olean.parent() {
        std::fs::create_dir_all(parent).expect("create Lean module output dir");
    }
    let out = Command::new(lean_bin)
        .current_dir(src_root)
        .env("LEAN_PATH", lean_path)
        .arg("-j1")
        .arg("-o")
        .arg(&olean)
        .arg(&src)
        .output()
        .unwrap_or_else(|e| panic!("invoke lean on {}: {e}", src.display()));
    assert!(
        out.status.success(),
        "failed compiling {}:\nstdout:\n{}\nstderr:\n{}",
        src.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn has_trusted_oleans(dir: &Path) -> bool {
    dir.join("Trusted/MirSemantics.olean").is_file()
        && dir.join("Trusted/MirAst/TargetProfile.olean").is_file()
}

fn has_generics_oleans(dir: &Path, theory_root: &Path) -> bool {
    ["Anneal/Generics/ClaimShape", "Anneal/Generics/SymTy", "Anneal/Generics/ConstSkel"].iter().all(
        |rel| {
            let olean = dir.join(format!("{rel}.olean"));
            let src = theory_root.join(format!("{rel}.lean"));
            match (
                olean.metadata().and_then(|m| m.modified()),
                src.metadata().and_then(|m| m.modified()),
            ) {
                (Ok(olean_mt), Ok(src_mt)) => olean.is_file() && olean_mt >= src_mt,
                _ => false,
            }
        },
    )
}

fn collect_trusted_deps(
    trusted_root: &Path,
    rel: &str,
    visited: &mut BTreeSet<String>,
    order: &mut Vec<String>,
) {
    if !visited.insert(rel.to_owned()) {
        return;
    }
    let src_path = trusted_root.join(format!("{rel}.lean"));
    let content = std::fs::read_to_string(&src_path)
        .unwrap_or_else(|e| panic!("read Lean module {}: {e}", src_path.display()));
    for line in content.lines() {
        let trimmed = line.trim();
        let rest =
            trimmed.strip_prefix("public import ").or_else(|| trimmed.strip_prefix("import "));
        if let Some(mod_name) = rest {
            let mod_name = mod_name.split_whitespace().next().unwrap_or("");
            if mod_name == "Trusted" || mod_name.starts_with("Trusted.") {
                let dep_rel = mod_name.replace('.', "/");
                collect_trusted_deps(trusted_root, &dep_rel, visited, order);
            }
        }
    }
    order.push(rel.to_owned());
}

fn prepare_lean_oleans_paths_with_mode(
    stage_lib: &Path,
    allow_prebuilt: bool,
) -> (PathBuf, String) {
    let lean = default_lean_path().expect("resolve pinned Lean 4.35 executable");
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("resolve Anneal repository root from CARGO_MANIFEST_DIR");

    let mut prebuilt_candidates = Vec::new();
    if allow_prebuilt {
        if let Some(dir) = std::env::var_os("ANNEAL_PREBUILT_DIR").map(PathBuf::from) {
            prebuilt_candidates.push(dir.join("lib"));
            prebuilt_candidates.push(dir);
        }
        if let Some(prebuilt) = default_prebuilt_dir() {
            prebuilt_candidates.push(prebuilt.join("lib"));
            prebuilt_candidates.push(prebuilt);
        }
    }

    let trusted_prebuilt = prebuilt_candidates.into_iter().find(|d| has_trusted_oleans(d));
    let mut lean_paths = vec![stage_lib.to_path_buf()];
    if let Some(ref prebuilt_lib) = trusted_prebuilt {
        lean_paths.push(prebuilt_lib.clone());
    }
    let lean_path_str =
        lean_paths.iter().map(|p| p.to_string_lossy().into_owned()).collect::<Vec<_>>().join(":");

    if trusted_prebuilt.is_none() {
        let trusted_root = repo_root.join("trusted/lean");
        let mut visited = BTreeSet::new();
        let mut order = Vec::new();
        collect_trusted_deps(&trusted_root, "Trusted", &mut visited, &mut order);
        collect_trusted_deps(
            &trusted_root,
            "Trusted/MirAst/TargetProfile",
            &mut visited,
            &mut order,
        );
        collect_trusted_deps(&trusted_root, "Trusted/MirSemantics", &mut visited, &mut order);
        for rel in &order {
            compile_lean_module(&lean, &trusted_root, &lean_path_str, stage_lib, rel);
        }
    }

    let theory_root = repo_root.join("theory");
    if !trusted_prebuilt.as_ref().is_some_and(|d| has_generics_oleans(d, &theory_root)) {
        for rel in
            ["Anneal/Generics/ClaimShape", "Anneal/Generics/SymTy", "Anneal/Generics/ConstSkel"]
        {
            compile_lean_module(&lean, &theory_root, &lean_path_str, stage_lib, rel);
        }
    }

    (lean, lean_path_str)
}

fn prepare_lean_oleans_paths(stage_lib: &Path) -> (PathBuf, String) {
    prepare_lean_oleans_paths_with_mode(stage_lib, true)
}

#[test]
fn lean_elaboration_and_type0_level_params() {
    let src = r#"
#![allow(dead_code)]

#[repr(transparent)]
pub struct ReadOnlyMirror<T: ?Sized> {
    inner: T,
}

impl<T> ReadOnlyMirror<T> {
    pub fn new(t: T) -> Self {
        ReadOnlyMirror { inner: t }
    }
}

pub fn dup<T: Copy>(x: T) -> [T; 2] {
    [x, x]
}

pub fn size_of_generic<T>() -> usize {
    core::mem::size_of::<T>()
}

pub fn ovf_add_generic<T>(x: (u32, bool), _tag: T) -> (u32, bool) {
    x
}

pub fn const_i8_echo<const K: i8, const CH: char>() -> (i8, char) {
    (K, CH)
}

pub fn const_bool_u16_echo<const B: bool, const U: u16>() -> (bool, u16) {
    (B, U)
}

pub fn call_const_echo() -> (i8, char) {
    const_i8_echo::<-3, 'a'>()
}

pub fn call_const_bool_u16_echo() -> (bool, u16) {
    const_bool_u16_echo::<true, 42>()
}

pub fn const_u128_echo<const X: u128>() -> u128 {
    X
}

pub fn call_const_u128_max() -> u128 {
    const_u128_echo::<{ u128::MAX }>()
}

pub fn slice_is_empty_generic<T>(s: &[T]) -> bool {
    s.is_empty()
}

pub fn size_of_ptr_generic<T>() -> usize {
    core::mem::size_of::<*const T>()
}

pub fn size_of_arr2_generic<T>() -> usize {
    core::mem::size_of::<[T; 2]>()
}

pub fn safe_helper() -> u32 {
    42
}

pub fn call_safe_helper<T>(_x: &T) -> u32 {
    safe_helper()
}

pub fn addr_of_generic<T>(x: T) -> *const T {
    &raw const x
}
"#;
    let mut lean_src = String::new();
    run_with_crate_source(src, "lean_elab_test", &["-Cpanic=abort"], |tcx| {
        let empty = BTreeMap::new();
        let u32_args = tcx.mk_args(&[tcx.types.u32.into()]);

        emit_lean_prelude(&mut lean_src, "TestFamilyCapture").expect("emit prelude");

        let ro_new = find_local_fn(tcx, "ReadOnlyMirror::<T>::new");
        let ro_fam = lower_family(tcx, ro_new).expect("lower ReadOnlyMirror::new");
        emit_lean_family(&mut lean_src, "ro_new", &ro_fam);
        let ro_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            ro_new.to_def_id(),
            u32_args,
        )
        .unwrap()
        .unwrap();
        let ro_u32 = extract_closed_gen_args(tcx, &ro_fam, ro_inst, &|_| None).unwrap();
        emit_lean_gen_args(&mut lean_src, "ro_new_u32", &ro_u32);

        let dup_fn = find_local_fn(tcx, "dup");
        let dup_fam = lower_family(tcx, dup_fn).expect("lower dup");
        emit_lean_family(&mut lean_src, "dup", &dup_fam);
        let dup_u32 = check_instance_parity(tcx, dup_fn, &dup_fam, u32_args, &empty);
        emit_lean_gen_args(&mut lean_src, "dup_u32", &dup_u32);

        let sz_fn = find_local_fn(tcx, "size_of_generic");
        let sz_fam = lower_family(tcx, sz_fn).expect("lower size_of_generic");
        emit_lean_family(&mut lean_src, "size_of", &sz_fam);
        let sz_u32 = check_instance_parity(tcx, sz_fn, &sz_fam, u32_args, &empty);
        emit_lean_gen_args(&mut lean_src, "size_of_u32", &sz_u32);

        let ovf_fn = find_local_fn(tcx, "ovf_add_generic");
        let ovf_fam = lower_family(tcx, ovf_fn).expect("lower ovf_add_generic");
        emit_lean_family(&mut lean_src, "ovf_add", &ovf_fam);
        let ovf_u32 = check_instance_parity(tcx, ovf_fn, &ovf_fam, u32_args, &empty);
        emit_lean_gen_args(&mut lean_src, "ovf_add_u32", &ovf_u32);

        let c_fn = find_local_fn(tcx, "const_i8_echo");
        let c_fam = lower_family(tcx, c_fn).expect("lower const_i8_echo");
        emit_lean_family(&mut lean_src, "const_echo", &c_fam);
        let caller_fn = find_local_fn(tcx, "call_const_echo");
        let caller_mir = tcx.mir_drops_elaborated_and_const_checked(caller_fn).borrow();
        let c_args = caller_mir
            .basic_blocks
            .iter()
            .find_map(|bb| {
                let term = bb.terminator.as_ref()?;
                if let rustc_middle::mir::TerminatorKind::Call {
                    func: rustc_middle::mir::Operand::Constant(fc),
                    ..
                } = &term.kind
                    && let ty::FnDef(did, args) = *fc.const_.ty().kind()
                    && did == c_fn.to_def_id()
                {
                    Some(args)
                } else {
                    None
                }
            })
            .expect("recover const_i8_echo args from call_const_echo");
        let c_ga = check_instance_parity(tcx, c_fn, &c_fam, c_args, &empty);
        emit_lean_gen_args(&mut lean_src, "const_echo_val", &c_ga);

        let bu_fn = find_local_fn(tcx, "const_bool_u16_echo");
        let bu_fam = lower_family(tcx, bu_fn).expect("lower const_bool_u16_echo");
        emit_lean_family(&mut lean_src, "const_bu", &bu_fam);
        let bu_caller_fn = find_local_fn(tcx, "call_const_bool_u16_echo");
        let bu_caller_mir = tcx.mir_drops_elaborated_and_const_checked(bu_caller_fn).borrow();
        let bu_args = bu_caller_mir
            .basic_blocks
            .iter()
            .find_map(|bb| {
                let term = bb.terminator.as_ref()?;
                if let rustc_middle::mir::TerminatorKind::Call {
                    func: rustc_middle::mir::Operand::Constant(fc),
                    ..
                } = &term.kind
                    && let ty::FnDef(did, args) = *fc.const_.ty().kind()
                    && did == bu_fn.to_def_id()
                {
                    Some(args)
                } else {
                    None
                }
            })
            .expect("recover const_bool_u16_echo args from call_const_bool_u16_echo");
        let bu_ga = check_instance_parity(tcx, bu_fn, &bu_fam, bu_args, &empty);
        emit_lean_gen_args(&mut lean_src, "const_bu_val", &bu_ga);

        let u128_fn = find_local_fn(tcx, "const_u128_echo");
        let u128_fam = lower_family(tcx, u128_fn).expect("lower const_u128_echo");
        emit_lean_family(&mut lean_src, "const_u128", &u128_fam);
        let u128_caller_fn = find_local_fn(tcx, "call_const_u128_max");
        let u128_caller_mir = tcx.mir_drops_elaborated_and_const_checked(u128_caller_fn).borrow();
        let u128_args = u128_caller_mir
            .basic_blocks
            .iter()
            .find_map(|bb| {
                let term = bb.terminator.as_ref()?;
                if let rustc_middle::mir::TerminatorKind::Call {
                    func: rustc_middle::mir::Operand::Constant(fc),
                    ..
                } = &term.kind
                    && let ty::FnDef(did, args) = *fc.const_.ty().kind()
                    && did == u128_fn.to_def_id()
                {
                    Some(args)
                } else {
                    None
                }
            })
            .expect("recover const_u128_echo args from call_const_u128_max");
        let u128_ga = check_instance_parity(tcx, u128_fn, &u128_fam, u128_args, &empty);
        emit_lean_gen_args(&mut lean_src, "const_u128_max", &u128_ga);

        let sie_fn = find_local_fn(tcx, "slice_is_empty_generic");
        let sie_fam = lower_family(tcx, sie_fn).expect("lower slice_is_empty_generic");
        emit_lean_family(&mut lean_src, "slice_is_empty", &sie_fam);
        let sie_u32 = check_instance_parity(tcx, sie_fn, &sie_fam, u32_args, &empty);
        emit_lean_gen_args(&mut lean_src, "slice_is_empty_u32", &sie_u32);

        let sz_ptr_fn = find_local_fn(tcx, "size_of_ptr_generic");
        let sz_ptr_fam = lower_family(tcx, sz_ptr_fn).expect("lower size_of_ptr_generic");
        emit_lean_family(&mut lean_src, "size_of_ptr", &sz_ptr_fam);
        let sz_ptr_u32 = check_instance_parity(tcx, sz_ptr_fn, &sz_ptr_fam, u32_args, &empty);
        emit_lean_gen_args(&mut lean_src, "size_of_ptr_u32", &sz_ptr_u32);

        let sz_arr2_fn = find_local_fn(tcx, "size_of_arr2_generic");
        let sz_arr2_fam = lower_family(tcx, sz_arr2_fn).expect("lower size_of_arr2_generic");
        emit_lean_family(&mut lean_src, "size_of_arr2", &sz_arr2_fam);
        let sz_arr2_u32 = check_instance_parity(tcx, sz_arr2_fn, &sz_arr2_fam, u32_args, &empty);
        emit_lean_gen_args(&mut lean_src, "size_of_arr2_u32", &sz_arr2_u32);

        let helper_map = BTreeMap::from([("rust-path-v1::safe_helper".to_owned(), 1usize)]);
        let call_helper_fn = find_local_fn(tcx, "call_safe_helper");
        let call_helper_fam = lower_family(tcx, call_helper_fn).expect("lower call_safe_helper");
        emit_lean_family(&mut lean_src, "call_helper", &call_helper_fam);
        let call_helper_inst = ty::Instance::try_resolve(
            tcx,
            TypingEnv::fully_monomorphized(),
            call_helper_fn.to_def_id(),
            u32_args,
        )
        .unwrap()
        .unwrap();
        let call_helper_ga =
            extract_closed_gen_args(tcx, &call_helper_fam, call_helper_inst, &|id| {
                helper_map.get(id).copied()
            })
            .expect("extract call_safe_helper GenArgs");
        emit_lean_gen_args(&mut lean_src, "call_helper_u32", &call_helper_ga);

        let addr_of_fn = find_local_fn(tcx, "addr_of_generic");
        let addr_of_fam = lower_family(tcx, addr_of_fn).expect("lower addr_of_generic");
        emit_lean_family(&mut lean_src, "addr_of", &addr_of_fam);
        let addr_of_u32 = check_instance_parity(tcx, addr_of_fn, &addr_of_fam, u32_args, &empty);
        emit_lean_gen_args(&mut lean_src, "addr_of_u32", &addr_of_u32);

        lean_src.push_str(
            r#"
def testProgFor (b : Trusted.MirAst.Body) : Trusted.MirAst.Program := {
  scope := .unit,
  pointerWidthBits := 64,
  mirProfileVersion := 2,
  bodies := [b],
  entryDefId := 0
}

theorem check_ro_new_type0 :
    Anneal.Generics.UniversalSafeClaim bodyOf_ro_new (fun _ _ => True) hyp_ro_new →
    ∀ (p : Trusted.MirAst.Program) (defId : Trusted.MirAst.DefId),
      Anneal.Generics.ProgramWfV2 p →
      Trusted.MirSemantics.getElem? p.bodies defId = some (bodyOf_ro_new genArgs_ro_new_u32) →
      hyp_ro_new p genArgs_ro_new_u32 →
      Trusted.MirSemantics.BodyVerifiedV2 p defId (bodyOf_ro_new genArgs_ro_new_u32) (fun _ => True) :=
  fun h _p _defId hWf hAt hHyp =>
    Anneal.Generics.universal_instantiate h hWf hAt hHyp

theorem check_ro_new_hyp :
    hyp_ro_new (testProgFor (bodyOf_ro_new genArgs_ro_new_u32)) genArgs_ro_new_u32 := by
  dsimp [hyp_ro_new, bodyOf_ro_new, genArgs_ro_new_u32, testProgFor,
         Anneal.Generics.ProgramWfV2, Anneal.Generics.sizedV2,
         Anneal.Generics.ReprTransparentOk, Anneal.Generics.is1ZstLayout]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, ?_, Or.inr ⟨0, ⟨4, 2⟩, rfl, rfl, ?_, rfl, rfl, rfl⟩⟩
  · intro j off hOff
    cases j with
    | zero => cases hOff; decide
    | succ _ => nomatch hOff
  · intro j f hj hF
    cases j with
    | zero => exact False.elim (hj rfl)
    | succ _ => nomatch hF

-- Non-vacuous Canary #15: proves `¬ hyp_dup` specifically by extracting the
-- emitted `copyOkV2` conjunct from `hyp_dup` at `T = &mut i32`. Deleting
-- `BuiltinHyp::CopyOk` extraction or emission breaks this theorem.
theorem check_dup_canary15_mut_ref_rejected :
    ¬ hyp_dup
        (testProgFor (bodyOf_dup { genArgs_dup_u32 with tys := [.ref .mut (.int .i32 true)] }))
        { genArgs_dup_u32 with tys := [.ref .mut (.int .i32 true)] } := by
  intro h
  have hCopy :
      Anneal.Generics.copyOkV2
        ({ genArgs_dup_u32 with tys := [.ref .mut (.int .i32 true)] }.tys[0]?.getD Trusted.MirAst.MirTy.unsupported) = true :=
    h.2.2.2.2.2.2.2
  change Anneal.Generics.copyOkV2 (.ref .mut (.int .i32 true)) = true at hCopy
  cases hCopy

theorem check_const_u128_max_hyp :
    hyp_const_u128 (testProgFor (bodyOf_const_u128 genArgs_const_u128_max)) genArgs_const_u128_max := by
  dsimp [hyp_const_u128, bodyOf_const_u128, genArgs_const_u128_max, testProgFor,
         Anneal.Generics.ProgramWfV2]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide

theorem check_const_surrogate_rejected :
    ¬ hyp_const_echo (testProgFor (bodyOf_const_echo { genArgs_const_echo_val with consts := [(-3 : Int), 55296] }))
      { genArgs_const_echo_val with consts := [(-3 : Int), 55296] } := by
  intro h
  have hChar := h.2.2.2.2.2.2.2
  dsimp [genArgs_const_echo_val] at hChar
  have hBad : ¬ ((55296 : Int) < (55296 : Int) ∨ (57343 : Int) < (55296 : Int)) := by decide
  exact hBad hChar.2.1

-- Counterexample checks: `SliceIsEmpty` requires `isSizedNoRefV2Ty` on elem,
-- rejecting `[u8; 4]` and structs even though `&[elem]` passes
-- `BodyStaticAdmittedV2`.
theorem check_slice_is_empty_array_rejected :
    let a : Anneal.Generics.GenArgs :=
      { genArgs_slice_is_empty_u32 with tys := [.array (.int .i8 false) 4] }
    ¬ hyp_slice_is_empty (testProgFor (bodyOf_slice_is_empty a)) a := by
  dsimp only
  intro h
  have hElem := h.2.2.2.2.2.2.2
  dsimp [genArgs_slice_is_empty_u32] at hElem
  change Trusted.MirSemantics.isSizedNoRefV2Ty (.array (.int .i8 false) 4) = true at hElem
  cases hElem

theorem check_slice_is_empty_struct_rejected :
    let sty : Trusted.MirAst.MirTy :=
      .struct_ { id := 7, size := 4, alignLog2 := 2, fieldOffsets := [0] } [.int .i32 false]
    let a : Anneal.Generics.GenArgs :=
      { genArgs_slice_is_empty_u32 with tys := [sty] }
    ¬ hyp_slice_is_empty (testProgFor (bodyOf_slice_is_empty a)) a := by
  dsimp only
  intro h
  have hElem := h.2.2.2.2.2.2.2
  dsimp [genArgs_slice_is_empty_u32] at hElem
  change Trusted.MirSemantics.isSizedNoRefV2Ty
    (.struct_ { id := 7, size := 4, alignLog2 := 2, fieldOffsets := [0] } [.int .i32 false]) = true at hElem
  cases hElem

-- Counterexample checks: `schema.size_of_tys` hypotheses reject
-- `size_of::<*const T>()` at `T = Vec<u8>`, `size_of::<[T; 2]>()` at
-- `T = &u32`, and `size_of::<T>()` at `T = [u8; 2^63]`.
theorem check_size_of_ptr_vec_rejected :
    let a : Anneal.Generics.GenArgs :=
      { genArgs_size_of_ptr_u32 with tys := [.vec (.int .i8 false)] }
    ¬ hyp_size_of_ptr (testProgFor (bodyOf_size_of_ptr a)) a := by
  dsimp only
  intro h
  have hLocal := h.2.2.2.2.2.2.2.2.1
  dsimp [genArgs_size_of_ptr_u32] at hLocal
  change Trusted.MirSemantics.isSupportedV2LocalTy (.rawPtr .shared (.vec (.int .i8 false))) = true at hLocal
  cases hLocal

theorem check_size_of_arr2_ref_rejected :
    let a : Anneal.Generics.GenArgs :=
      { genArgs_size_of_arr2_u32 with tys := [.ref .shared (.int .i32 false)] }
    ¬ hyp_size_of_arr2 (testProgFor (bodyOf_size_of_arr2 a)) a := by
  dsimp only
  intro h
  have hLocal := h.2.2.2.2.2.2.2.2.1
  dsimp [genArgs_size_of_arr2_u32] at hLocal
  change Trusted.MirSemantics.isSupportedV2LocalTy (.array (.ref .shared (.int .i32 false)) 2) = true at hLocal
  cases hLocal

theorem check_size_of_oversize_array_rejected :
    let a : Anneal.Generics.GenArgs :=
      { genArgs_size_of_u32 with tys := [.array (.int .i8 false) 9223372036854775808] }
    ¬ hyp_size_of (testProgFor (bodyOf_size_of a)) a := by
  dsimp only
  intro h
  have hSize := h.2.2.2.2.2.2.2.2.2
  dsimp [genArgs_size_of_u32] at hSize
  change (match Trusted.MirSemantics.layoutOfTyV2 (.array (.int .i8 false) 9223372036854775808) with
          | some lay => Nat.blt lay.size Trusted.MirSemantics.isizeMaxBytes
          | none => false) = true at hSize
  cases hSize

-- Counterexample check: callee hypothesis requires
-- `bodyCallAdmittedV2 calleeBody = true`, rejecting `isExternal := true`
-- callees. An intra-crate `isUnsafe := true` callee passes
-- `bodyCallAdmittedV2`, with call-site `SpecsV2.safety` discharge enforced
-- via `CallSiteSafetyV2` at the program/envelope boundary.
theorem check_external_callee_rejected :
    let externalCallee : Trusted.MirAst.Body := {
      argumentCount := 0,
      isUnsafe := false,
      locals := [.int .i32 false],
      basicBlocks := [{ statements := [], terminator := .return_, cleanup := false }],
      identity := "rust-path-v1::safe_helper",
      isExternal := true,
      abi := .rust
    }
    let prog : Trusted.MirAst.Program := {
      scope := .unit,
      pointerWidthBits := 64,
      mirProfileVersion := 2,
      bodies := [bodyOf_call_helper genArgs_call_helper_u32, externalCallee],
      entryDefId := 0
    }
    ¬ hyp_call_helper prog genArgs_call_helper_u32 := by
  dsimp only
  intro h
  have hCallee := h.2.2.2.2.2.2.2
  cases hCallee with
  | intro cb hCb =>
    have hLookup := hCb.1
    dsimp [genArgs_call_helper_u32] at hLookup
    change some _ = some cb at hLookup
    cases hLookup
    have hAdmit := hCb.2.2
    change false = true at hAdmit
    cases hAdmit

-- Positive and negative `AddressOf` base-local admissibility checks:
-- `hyp_addr_of` holds at `T = u32`, and fails closed on pointer-bearing
-- structs (`PtrHolder`), raw pointers, heap handles (`Box<u32>`), and
-- layoutless tuples (`(u32, u32)`).
theorem check_addr_of_u32_hyp :
    hyp_addr_of (testProgFor (bodyOf_addr_of genArgs_addr_of_u32)) genArgs_addr_of_u32 := by
  dsimp [hyp_addr_of, bodyOf_addr_of, genArgs_addr_of_u32, testProgFor,
         Anneal.Generics.ProgramWfV2, Anneal.Generics.sizedV2]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem check_addr_of_ptr_holder_rejected :
    let ptrHolder : Trusted.MirAst.MirTy :=
      .struct_ { id := 91, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
        [.rawPtr .shared (.int .i8 false), .int .i32 false]
    let a : Anneal.Generics.GenArgs :=
      { genArgs_addr_of_u32 with tys := [ptrHolder] }
    ¬ hyp_addr_of (testProgFor (bodyOf_addr_of a)) a := by
  dsimp only
  intro h
  have hPtr := h.2.2.2.2.2.2.2.1
  dsimp [genArgs_addr_of_u32] at hPtr
  change Trusted.MirSemantics.tyHasPtrOrRefLeafV2
    (.struct_ { id := 91, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
      [.rawPtr .shared (.int .i8 false), .int .i32 false]) = false at hPtr
  cases hPtr

theorem check_addr_of_raw_ptr_rejected :
    let a : Anneal.Generics.GenArgs :=
      { genArgs_addr_of_u32 with tys := [.rawPtr .shared (.int .i8 false)] }
    ¬ hyp_addr_of (testProgFor (bodyOf_addr_of a)) a := by
  dsimp only
  intro h
  have hPtr := h.2.2.2.2.2.2.2.1
  dsimp [genArgs_addr_of_u32] at hPtr
  change Trusted.MirSemantics.tyHasPtrOrRefLeafV2 (.rawPtr .shared (.int .i8 false)) = false at hPtr
  cases hPtr

theorem check_addr_of_box_rejected :
    let a : Anneal.Generics.GenArgs :=
      { genArgs_addr_of_u32 with tys := [.box (.int .i32 false)] }
    ¬ hyp_addr_of (testProgFor (bodyOf_addr_of a)) a := by
  dsimp only
  intro h
  have hHeap := h.2.2.2.2.2.2.2.2.1
  dsimp [genArgs_addr_of_u32] at hHeap
  change Trusted.MirSemantics.tyHasHeapHandleV2 (.box (.int .i32 false)) = false at hHeap
  cases hHeap

theorem check_addr_of_tuple_rejected :
    let a : Anneal.Generics.GenArgs :=
      { genArgs_addr_of_u32 with tys := [.tuple [.int .i32 false, .int .i32 false]] }
    ¬ hyp_addr_of (testProgFor (bodyOf_addr_of a)) a := by
  dsimp only
  intro h
  have hLay := h.2.2.2.2.2.2.2.2.2
  dsimp [genArgs_addr_of_u32] at hLay
  change (Trusted.MirSemantics.layoutOfTyV2
    (.tuple [.int .i32 false, .int .i32 false])).isSome = true at hLay
  cases hLay
"#,
        );
        emit_lean_epilogue(&mut lean_src, "TestFamilyCapture").expect("emit epilogue");
    });

    assert!(
        lean_src.contains("NON-TRUSTED THEORY INPUT ONLY"),
        "emitted Lean header must state the non-trusted theory-input boundary"
    );

    let dir = tempfile::tempdir().expect("create lean temp dir");
    let stage_lib = dir.path().join("lib");
    std::fs::create_dir_all(&stage_lib).expect("create lean stage lib dir");
    let (lean, lean_path_str) = prepare_lean_oleans_paths(&stage_lib);
    let lean_file = dir.path().join("FamilyTest.lean");
    let lean_olean = stage_lib.join("FamilyTest.olean");
    std::fs::write(&lean_file, &lean_src).expect("write emitted Lean");
    let out = Command::new(&lean)
        .current_dir(dir.path())
        .arg("-DwarningAsError=true")
        .arg("-o")
        .arg(&lean_olean)
        .arg(&lean_file)
        .env("LEAN_PATH", &lean_path_str)
        .output()
        .expect("run lean on emitted family module");
    assert!(
        out.status.success(),
        "lean failed on emitted family module:\nstdout:\n{}\nstderr:\n{}\nsource:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
        lean_src
    );

    let level_params_file = dir.path().join("FamilyLevelParams.lean");
    let level_params_src = r#"
import Lean
import FamilyTest

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for name in [`TestFamilyCapture.bodyOf_ro_new, `TestFamilyCapture.hyp_ro_new,
               `TestFamilyCapture.bodyOf_dup, `TestFamilyCapture.hyp_dup,
               `TestFamilyCapture.bodyOf_size_of, `TestFamilyCapture.hyp_size_of,
               `TestFamilyCapture.bodyOf_ovf_add, `TestFamilyCapture.hyp_ovf_add,
               `TestFamilyCapture.bodyOf_const_echo, `TestFamilyCapture.hyp_const_echo,
               `TestFamilyCapture.bodyOf_const_bu, `TestFamilyCapture.hyp_const_bu,
               `TestFamilyCapture.bodyOf_const_u128, `TestFamilyCapture.hyp_const_u128,
               `TestFamilyCapture.bodyOf_slice_is_empty, `TestFamilyCapture.hyp_slice_is_empty,
               `TestFamilyCapture.bodyOf_size_of_ptr, `TestFamilyCapture.hyp_size_of_ptr,
               `TestFamilyCapture.bodyOf_size_of_arr2, `TestFamilyCapture.hyp_size_of_arr2,
               `TestFamilyCapture.bodyOf_call_helper, `TestFamilyCapture.hyp_call_helper,
               `TestFamilyCapture.bodyOf_addr_of, `TestFamilyCapture.hyp_addr_of] do
    let some info := env.find? name
      | throwError "missing constant {name}"
    if !info.levelParams.isEmpty then
      throwError "expected empty levelParams for {name}, got {info.levelParams}"
"#;
    std::fs::write(&level_params_file, level_params_src).expect("write levelParams probe");
    let probe_out = Command::new(&lean)
        .current_dir(dir.path())
        .arg("-DwarningAsError=true")
        .arg(&level_params_file)
        .env("LEAN_PATH", &lean_path_str)
        .output()
        .expect("run lean levelParams check on FamilyTest");
    assert!(
        probe_out.status.success(),
        "lean levelParams check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&probe_out.stdout),
        String::from_utf8_lossy(&probe_out.stderr)
    );
}

#[test]
fn lean_non_prebuilt_fallback_builds_and_elaborates() {
    let dir = tempfile::tempdir().expect("create non-prebuilt lean temp dir");
    let stage_lib = dir.path().join("lib");
    std::fs::create_dir_all(&stage_lib).expect("create stage lib dir");
    let (lean, lean_path_str) = prepare_lean_oleans_paths_with_mode(&stage_lib, false);
    assert!(
        stage_lib.join("Trusted/MirSemantics/Step/EvalStep.olean").is_file(),
        "non-prebuilt fallback must compile Trusted/MirSemantics/Step/* submodules"
    );
    assert!(
        stage_lib.join("Trusted/MirSemantics.olean").is_file(),
        "non-prebuilt fallback must compile Trusted/MirSemantics.olean"
    );

    let mut lean_src = String::new();
    run_with_crate_source(
        "pub fn id<T>(x: T) -> T { x }\n",
        "non_prebuilt_id",
        &["-Cpanic=abort"],
        |tcx| {
            emit_lean_prelude(&mut lean_src, "NonPrebuiltCheck").expect("emit prelude");
            let id_fn = find_local_fn(tcx, "id");
            let id_fam = lower_family(tcx, id_fn).expect("lower id");
            emit_lean_family(&mut lean_src, "id", &id_fam);
            emit_lean_epilogue(&mut lean_src, "NonPrebuiltCheck").expect("emit epilogue");
        },
    );
    let lean_file = dir.path().join("NonPrebuilt.lean");
    let lean_olean = stage_lib.join("NonPrebuilt.olean");
    std::fs::write(&lean_file, &lean_src).expect("write NonPrebuilt.lean");
    let out = Command::new(&lean)
        .current_dir(dir.path())
        .arg("-DwarningAsError=true")
        .arg("-o")
        .arg(&lean_olean)
        .arg(&lean_file)
        .env("LEAN_PATH", &lean_path_str)
        .output()
        .expect("run lean on non-prebuilt family module");
    assert!(
        out.status.success(),
        "non-prebuilt fallback elaboration failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn find_zerocopy_root() -> PathBuf {
    if let Some(env_dir) = std::env::var_os("ANNEAL_ZEROCOPY_ROOT").map(PathBuf::from) {
        assert!(
            env_dir.join("src/lib.rs").is_file(),
            "ANNEAL_ZEROCOPY_ROOT={} does not contain src/lib.rs",
            env_dir.display()
        );
        return env_dir;
    }
    let opt = PathBuf::from("/opt/zerocopy-dogfood/zerocopy");
    if opt.join("src/lib.rs").is_file() {
        return opt;
    }
    let sibling = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../zerocopy");
    assert!(
        sibling.join("src/lib.rs").is_file(),
        "unable to locate unmodified zerocopy tree (set ANNEAL_ZEROCOPY_ROOT)"
    );
    sibling
}

#[test]
fn real_zerocopy_wrappers_family_capture_and_parity() {
    let zc_root = find_zerocopy_root();
    let lib_rs = zc_root.join("src/lib.rs");
    run_with_crate_file_env(
        &lib_rs,
        "zerocopy",
        "2021",
        &["-Cpanic=abort", "--cfg", "no_zerocopy_allocator_api_1_100_0"],
        &[("CARGO_PKG_VERSION", "0.8.64")],
        |tcx| {
            let empty = BTreeMap::new();
            let u32_args = tcx.mk_args(&[tcx.types.u32.into()]);
            let bool_args = tcx.mk_args(&[tcx.types.bool.into()]);
            let u64_args = tcx.mk_args(&[tcx.types.u64.into()]);

            // Full concrete parity on `util::macro_util::must_use`.
            let must_use = find_local_fn(tcx, "util::macro_util::must_use");
            let must_use_fam = lower_family(tcx, must_use)
                .unwrap_or_else(|e| panic!("lower `util::macro_util::must_use` failed: {e}"));
            let mu_u32 = check_instance_parity(tcx, must_use, &must_use_fam, u32_args, &empty);
            let mu_bool = check_instance_parity(tcx, must_use, &must_use_fam, bool_args, &empty);
            check_unique_inst_names(&[mu_u32, mu_bool]).expect("unique instNames");

            // `ReadOnly<T>` (`#[repr(transparent)]`): full concrete parity
            // between family lowering and concrete capture (unified
            // `anneal:struct-inst:v1:` layout keys).
            for fn_path in [
                "wrappers::read_only_def::ReadOnly::<T>::new",
                "wrappers::read_only_def::ReadOnly::<T>::into_inner",
                "wrappers::read_only_def::ReadOnly::<T>::as_mut",
                "wrappers::read_only_def::ReadOnly::<T>::as_ref_unchecked",
            ] {
                let local = find_local_fn(tcx, fn_path);
                let family = lower_family(tcx, local)
                    .unwrap_or_else(|e| panic!("lower `{fn_path}` failed: {e}"));
                assert_eq!(family.schema.layouts[0].repr, StructReprKind::ReprTransparent);
                let ga_u32 = check_instance_parity(tcx, local, &family, u32_args, &empty);
                let ga_bool = check_instance_parity(tcx, local, &family, bool_args, &empty);
                assert_ne!(
                    ga_u32.layouts[0].id, ga_bool.layouts[0].id,
                    "ReadOnly<u32> and ReadOnly<bool> must carry distinct StructLayout.id values"
                );
                check_unique_inst_names(&[ga_u32, ga_bool]).expect("unique instNames");
            }

            // `Unalign<T>` (`#[repr(C, packed)]`) fails closed until packed
            // struct field layouts are modeled.
            let unalign_new = find_local_fn(tcx, "wrappers::Unalign::<T>::new");
            let new_err = lower_family(tcx, unalign_new).expect_err(
                "Unalign::<T>::new must fail closed on packed repr until packed-field support lands",
            );
            assert!(new_err.contains("packed"), "unexpected Unalign::new error: {new_err}");
            let _ = u64_args;
        },
    );
}

#[test]
fn projected_drop_and_address_of_admission_fail_closed_and_gate_hyp() {
    let src = r#"
#![allow(dead_code)]

pub struct Pair<T> {
    pub a: T,
    pub b: T,
}

#[repr(transparent)]
pub struct Wrapper<T>(pub T);

pub struct PtrHolder {
    pub p: *const u8,
    pub y: u32,
}

pub fn drop_deref_generic<T>(r: &mut T, v: T) {
    *r = v;
}

pub fn drop_field_generic<T>(p: Pair<T>) -> T {
    p.a
}

pub fn drop_deref_concrete_box<T>(r: &mut Box<u32>, v: Box<u32>, _x: T) {
    *r = v;
}

pub fn addr_of_tuple_field<T>(p: *const T, y: u32) -> *const u32 {
    let t = (p, y);
    &raw const t.1
}

pub fn addr_of_ptr_holder<T>(h: PtrHolder, _x: T) -> *const u32 {
    &raw const h.y
}

pub fn addr_of_raw_ptr_local<T>(p: *const T) -> *const *const T {
    &raw const p
}

pub fn addr_of_ref_local<T>(r: &T) -> *const &T {
    &raw const r
}

pub fn addr_of_deref_ptr_holder<T>(p: *const PtrHolder, _x: T) -> *const u32 {
    unsafe { &raw const (*p).y }
}

pub fn addr_of_generic<T>(x: T) -> *const T {
    &raw const x
}

pub fn addr_of_wrapper_field<T>(w: Wrapper<T>) -> *const T {
    &raw const w.0
}
"#;
    run_with_crate_source(src, "projected_drop_and_addr_of", &["-Cpanic=abort"], |tcx| {
        let empty = BTreeMap::new();
        let mono_env = TypingEnv::fully_monomorphized();

        // 1. Projected Drop terminators fail closed in `lower_family` (both
        //    generic deref/field drops and concrete projected drops).
        for fn_name in ["drop_deref_generic", "drop_field_generic", "drop_deref_concrete_box"] {
            let f = find_local_fn(tcx, fn_name);
            let err = lower_family(tcx, f)
                .expect_err(&format!("{fn_name} projected Drop must fail closed"));
            assert!(
                err.contains("projected Drop"),
                "unexpected projected Drop error for {fn_name}: {err}"
            );
        }

        // 2. Statically inadmissible `AddressOf` base locals fail closed in
        //    `lower_family` (tuple, pointer-bearing struct, raw ptr/ref locals,
        //    and deref-field through pointer-bearing struct).
        for fn_name in [
            "addr_of_tuple_field",
            "addr_of_ptr_holder",
            "addr_of_raw_ptr_local",
            "addr_of_ref_local",
            "addr_of_deref_ptr_holder",
        ] {
            let f = find_local_fn(tcx, fn_name);
            let err = lower_family(tcx, f)
                .expect_err(&format!("{fn_name} inadmissible AddressOf must fail closed"));
            assert!(err.contains("AddressOf"), "unexpected AddressOf error for {fn_name}: {err}");
        }

        // 3. Generic `AddressOf` (`&raw const x` for `x: T`) lowers cleanly,
        //    emits `tyHasPtrOrRefLeafV2` / `tyHasHeapHandleV2` / `layoutOfTyV2`
        //    in `hyp_<slug>`, passes parity at `T = u32`, and fails closed in
        //    `extract_closed_gen_args` at `PtrHolder`, `*const u8`, `Box<u32>`,
        //    and `(*const u8, u32)`.
        let addr_fn = find_local_fn(tcx, "addr_of_generic");
        let addr_fam = lower_family(tcx, addr_fn).expect("lower addr_of_generic");
        assert_eq!(addr_fam.schema.address_of_base_tys.len(), 1);
        let mut emitted = String::new();
        emit_lean_family(&mut emitted, "addr_of_generic", &addr_fam);
        assert!(
            emitted.contains("Trusted.MirSemantics.tyHasPtrOrRefLeafV2")
                && emitted.contains("Trusted.MirSemantics.tyHasHeapHandleV2")
                && emitted.contains("Trusted.MirSemantics.layoutOfTyV2"),
            "hyp_addr_of_generic must emit AddressOf base-local guards:\n{emitted}"
        );

        let u32_args = tcx.mk_args(&[tcx.types.u32.into()]);
        let _ = check_instance_parity(tcx, addr_fn, &addr_fam, u32_args, &empty);

        let ptr_holder_did = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "PtrHolder")
            .expect("find PtrHolder")
            .to_def_id();
        let ptr_holder_ty = ty::Ty::new_adt(tcx, tcx.adt_def(ptr_holder_did), ty::List::empty());
        let raw_u8_ty = ty::Ty::new_imm_ptr(tcx, tcx.types.u8);
        let tup_ptr_u32_ty = ty::Ty::new_tup(tcx, &[raw_u8_ty, tcx.types.u32]);
        let box_did = tcx.lang_items().owned_box().expect("Box lang item");
        let box_adt = tcx.adt_def(box_did);
        let box_generics = tcx.generics_of(box_did);
        let mut box_args_vec = vec![tcx.types.u32.into()];
        if box_generics.own_params.len() >= 2 {
            let alloc_ty = tcx
                .try_normalize_erasing_regions(
                    mono_env,
                    tcx.type_of(box_generics.own_params[1].def_id).instantiate_identity(),
                )
                .expect("Box Global allocator");
            box_args_vec.push(alloc_ty.into());
        }
        let box_u32_ty = ty::Ty::new_adt(tcx, box_adt, tcx.mk_args(&box_args_vec));

        for (label, bad_ty) in [
            ("PtrHolder", ptr_holder_ty),
            ("*const u8", raw_u8_ty),
            ("Box<u32>", box_u32_ty),
            ("(*const u8, u32)", tup_ptr_u32_ty),
        ] {
            let inst = ty::Instance::try_resolve(
                tcx,
                mono_env,
                addr_fn.to_def_id(),
                tcx.mk_args(&[bad_ty.into()]),
            )
            .unwrap()
            .unwrap();
            let err = extract_closed_gen_args(tcx, &addr_fam, inst, &|_| None)
                .expect_err(&format!("addr_of_generic::<{label}> must fail closed"));
            assert!(
                err.contains("AddressOf") || err.contains("layout") || err.contains("mixes"),
                "unexpected addr_of_generic::<{label}> error: {err}"
            );
        }

        // 4. Generic struct field `AddressOf` (`&raw const w.0` on
        //    `Wrapper<T>`) succeeds at `T = u32` and fails closed at
        //    `T = Box<u32>`.
        let wrap_addr_fn = find_local_fn(tcx, "addr_of_wrapper_field");
        let wrap_addr_fam = lower_family(tcx, wrap_addr_fn).expect("lower addr_of_wrapper_field");
        assert_eq!(wrap_addr_fam.schema.address_of_base_tys.len(), 1);
        let wrap_u32_inst =
            ty::Instance::try_resolve(tcx, mono_env, wrap_addr_fn.to_def_id(), u32_args)
                .unwrap()
                .unwrap();
        let wrap_u32_ga = extract_closed_gen_args(tcx, &wrap_addr_fam, wrap_u32_inst, &|_| None)
            .expect("addr_of_wrapper_field::<u32> extracts closed GenArgs");
        assert!(wrap_addr_fam.instantiate_concrete(&wrap_u32_ga).is_ok());

        let wrap_box_inst = ty::Instance::try_resolve(
            tcx,
            mono_env,
            wrap_addr_fn.to_def_id(),
            tcx.mk_args(&[box_u32_ty.into()]),
        )
        .unwrap()
        .unwrap();
        assert!(
            extract_closed_gen_args(tcx, &wrap_addr_fam, wrap_box_inst, &|_| None).is_err(),
            "addr_of_wrapper_field::<Box<u32>> must fail closed in extract_closed_gen_args"
        );
    });
}

#[test]
fn nominal_collisions_struct_fields_and_open_core_calls_fail_closed() {
    let src = r#"
#![allow(dead_code)]

pub struct PtrHolder {
    pub p: *const u8,
    pub y: u32,
}

#[repr(transparent)]
pub struct Wrapper<T>(pub T);

pub struct WithOverflowPair<T> {
    pub ov: (u32, bool),
    pub val: T,
}

pub struct WithRange<T> {
    pub r: core::ops::Range<usize>,
    pub val: T,
}

pub struct WithPtrHolder<T> {
    pub h: PtrHolder,
    pub val: T,
}

pub struct WithPtrHolderArr<T> {
    pub hs: [PtrHolder; 2],
    pub val: T,
}

pub fn use_overflow_pair_struct<T>(s: WithOverflowPair<T>) -> T {
    s.val
}

pub fn use_range_struct<T>(s: WithRange<T>) -> T {
    s.val
}

pub fn use_ptr_holder_struct<T>(s: WithPtrHolder<T>) -> T {
    s.val
}

pub fn use_ptr_holder_arr_struct<T>(s: WithPtrHolderArr<T>) -> T {
    s.val
}

pub fn size_of_ref_tuple<T>() -> usize {
    core::mem::size_of::<(&T, &T)>()
}

pub fn slice_is_empty_box<T>(s: &[Box<T>]) -> bool {
    s.is_empty()
}

pub fn slice_is_empty_arr<T>(s: &[[T; 4]]) -> bool {
    s.is_empty()
}

pub fn slice_is_empty_wrapper<T>(s: &[Wrapper<T>]) -> bool {
    s.is_empty()
}

pub fn mem_replace_ref<'a, T>(dst: &mut &'a T, src: &'a T) -> &'a T {
    core::mem::replace(dst, src)
}

pub fn id_generic<T>(x: T) -> T {
    x
}

pub fn sibling_block_colliding_structs<T>(x: T) -> T {
    let _a = {
        struct S(u32);
        let s = S(1);
        s.0
    };
    let _b = {
        struct S(u64);
        let s = S(2);
        s.0
    };
    x
}

pub fn sibling_block_colliding_enums_scope() {
    {
        #[repr(u8)]
        pub enum E {
            A = 0,
            B = 1,
        }
        pub fn take_colliding_enum<T>(e: E, x: T) -> T {
            let _ = e;
            x
        }
        let _ = take_colliding_enum(E::A, 0u32);
    }
    {
        #[repr(u8)]
        pub enum E {
            A = 0,
            B = 1,
            C = 2,
        }
        let _ = E::B;
    }
}
"#;
    run_with_crate_source(src, "nominal_and_open_core_call_gates", &["-Cpanic=abort"], |tcx| {
        let mono_env = TypingEnv::fully_monomorphized();

        // 1. Generic structs with concrete non-owned-data fields fail closed.
        for fn_name in [
            "use_overflow_pair_struct",
            "use_range_struct",
            "use_ptr_holder_struct",
            "use_ptr_holder_arr_struct",
        ] {
            let f = find_local_fn(tcx, fn_name);
            let err = lower_family(tcx, f)
                .expect_err(&format!("{fn_name} non-owned-data struct field must fail closed"));
            assert!(
                err.contains("not owned data"),
                "unexpected non-owned-data struct error for {fn_name}: {err}"
            );
        }

        // 2. Impossible open `size_of`, `slice::is_empty`, and `mem::replace`
        //    calls fail closed in `lower_family`.
        for fn_name in [
            "size_of_ref_tuple",
            "slice_is_empty_box",
            "slice_is_empty_arr",
            "slice_is_empty_wrapper",
            "mem_replace_ref",
        ] {
            let f = find_local_fn(tcx, fn_name);
            let err = lower_family(tcx, f)
                .expect_err(&format!("{fn_name} impossible open core call must fail closed"));
            assert!(
                err.contains("unsupported") || err.contains("not owned data"),
                "unexpected open core call error for {fn_name}: {err}"
            );
        }

        // 3. Sibling-block local struct and enum nominal ID collisions fail
        //    closed in `lower_family`, `extract_closed_gen_args`, and
        //    `extract_concrete_body`.
        let sib_struct_fn = find_local_fn(tcx, "sibling_block_colliding_structs");
        let sib_struct_err = lower_family(tcx, sib_struct_fn)
            .expect_err("sibling-block colliding structs must fail closed in lower_family");
        assert!(
            sib_struct_err.contains("struct identity collision"),
            "unexpected sibling struct error: {sib_struct_err}"
        );

        let sib_enum_fn = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| {
                matches!(
                    tcx.def_kind(*d),
                    rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn
                ) && tcx.def_path_str(d.to_def_id()).ends_with("::take_colliding_enum")
            })
            .expect("find take_colliding_enum");
        let sib_enum_err = lower_family(tcx, sib_enum_fn)
            .expect_err("sibling-block colliding enums must fail closed in lower_family");
        assert!(
            sib_enum_err.contains("enum identity collision"),
            "unexpected sibling enum error: {sib_enum_err}"
        );

        let id_fn = find_local_fn(tcx, "id_generic");
        let id_fam = lower_family(tcx, id_fn).expect("lower id_generic");

        // Pass one of the colliding sibling-block structs as `T` into
        // `id_generic<T>`: both `extract_closed_gen_args` and
        // `extract_concrete_body` must reject the nominal ID collision.
        let colliding_struct_did = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| {
                tcx.def_kind(*d) == rustc_hir::def::DefKind::Struct
                    && tcx.def_path_str(d.to_def_id()).ends_with("::S")
            })
            .expect("find sibling-block S")
            .to_def_id();
        let colliding_struct_ty =
            ty::Ty::new_adt(tcx, tcx.adt_def(colliding_struct_did), ty::List::empty());
        let id_inst = ty::Instance::try_resolve(
            tcx,
            mono_env,
            id_fn.to_def_id(),
            tcx.mk_args(&[colliding_struct_ty.into()]),
        )
        .unwrap()
        .unwrap();
        let ga_err = extract_closed_gen_args(tcx, &id_fam, id_inst, &|_| None)
            .expect_err("extract_closed_gen_args must reject colliding local struct T");
        assert!(
            ga_err.contains("struct identity collision"),
            "unexpected extract_closed_gen_args collision error: {ga_err}"
        );
        let conc_err = extract_concrete_body(tcx, id_inst, &|_| None)
            .expect_err("extract_concrete_body must reject colliding local struct T");
        assert!(
            conc_err.contains("struct identity collision"),
            "unexpected extract_concrete_body collision error: {conc_err}"
        );
    });
}

#[test]
fn family_non_null_matches_concrete_refusals_and_top_level_parity() {
    let src = r#"
use core::ptr::NonNull;

pub struct Wrap<T>(pub T);

pub fn tup_nn<T>(x: NonNull<u8>, y: *const T) -> *const T {
    let _p = (x, y);
    y
}

pub fn unsize_nn_generic<T>(x: NonNull<[u8; 2]>, _y: *const T) -> NonNull<[u8]> {
    x
}

pub fn arr_nn_const<const N: usize>(x: [NonNull<u8>; N]) -> [NonNull<u8>; N] {
    x
}

pub fn repeat_nn_const<const N: usize>(x: NonNull<u8>) -> [NonNull<u8>; N] {
    [x; N]
}

pub fn arr_nn_concrete<T>(x: [NonNull<u8>; 2], _y: *const T) -> *const T {
    let _ = x;
    _y
}

pub fn unwrap_wrap<T>(w: Wrap<T>) -> T {
    w.0
}

pub fn pass_nn_top_level<T>(x: NonNull<u8>, _y: *const T) -> NonNull<u8> {
    x
}

pub fn id_generic<T>(x: T) -> T {
    x
}
"#;
    run_with_crate_source(src, "family_non_null_parity", &["-Cpanic=abort"], |tcx| {
        let mono_env = TypingEnv::fully_monomorphized();

        // 1. Nested `NonNull<u8>` in a generic tuple `(NonNull<u8>, *const T)`
        //    must fail closed in both family and concrete extraction.
        let tup_fn = find_local_fn(tcx, "tup_nn");
        let tup_fam_err = lower_family(tcx, tup_fn)
            .expect_err("tup_nn nested NonNull tuple must fail closed in lower_family");
        assert!(
            tup_fam_err.contains("NonNull"),
            "unexpected tup_nn lower_family error: {tup_fam_err}"
        );
        let tup_inst = ty::Instance::try_resolve(
            tcx,
            mono_env,
            tup_fn.to_def_id(),
            tcx.mk_args(&[tcx.types.u8.into()]),
        )
        .unwrap()
        .unwrap();
        let tup_conc_err = extract_concrete_body(tcx, tup_inst, &|_| None)
            .expect_err("tup_nn::<u8> must fail closed in extract_concrete_body");
        assert!(
            tup_conc_err.contains("NonNull"),
            "unexpected tup_nn concrete error: {tup_conc_err}"
        );

        // 2. Unsizing cast targeting `NonNull<[u8]>` in a generic body must
        //    fail closed in both family and concrete extraction.
        let unsize_fn = find_local_fn(tcx, "unsize_nn_generic");
        let unsize_fam_err = lower_family(tcx, unsize_fn)
            .expect_err("unsize_nn_generic cast to NonNull must fail closed in lower_family");
        assert!(
            unsize_fam_err.contains(
                "only `NonNull::new_unchecked` and `NonNull::cast` may produce a NonNull"
            ),
            "unexpected unsize_nn_generic lower_family error: {unsize_fam_err}"
        );
        let unsize_inst = ty::Instance::try_resolve(
            tcx,
            mono_env,
            unsize_fn.to_def_id(),
            tcx.mk_args(&[tcx.types.u8.into()]),
        )
        .unwrap()
        .unwrap();
        let unsize_conc_err = extract_concrete_body(tcx, unsize_inst, &|_| None)
            .expect_err("unsize_nn_generic::<u8> must fail closed in extract_concrete_body");
        assert!(
            unsize_conc_err.contains(
                "only `NonNull::new_unchecked` and `NonNull::cast` may produce a NonNull"
            ),
            "unexpected unsize_nn_generic concrete error: {unsize_conc_err}"
        );

        // 3. Nested `NonNull<u8>` inside const-generic and concrete arrays
        //    must fail closed in both family and concrete extraction.
        for fn_name in ["arr_nn_const", "repeat_nn_const"] {
            let arr_fn = find_local_fn(tcx, fn_name);
            let arr_fam_err = lower_family(tcx, arr_fn)
                .expect_err(&format!("{fn_name} nested NonNull array must fail closed"));
            assert!(
                arr_fam_err.contains("NonNull"),
                "unexpected {fn_name} lower_family error: {arr_fam_err}"
            );
            let two = ty::Const::from_target_usize(tcx, 2);
            let arr_inst = ty::Instance::try_resolve(
                tcx,
                mono_env,
                arr_fn.to_def_id(),
                tcx.mk_args(&[two.into()]),
            )
            .unwrap()
            .unwrap();
            let arr_conc_err = extract_concrete_body(tcx, arr_inst, &|_| None)
                .expect_err(&format!("{fn_name}::<2> must fail closed in extract_concrete_body"));
            assert!(
                arr_conc_err.contains("NonNull"),
                "unexpected {fn_name} concrete error: {arr_conc_err}"
            );
        }

        let arr_conc_fn = find_local_fn(tcx, "arr_nn_concrete");
        let arr_conc_fam_err = lower_family(tcx, arr_conc_fn)
            .expect_err("arr_nn_concrete nested NonNull array must fail closed in lower_family");
        assert!(
            arr_conc_fam_err.contains("NonNull"),
            "unexpected arr_nn_concrete lower_family error: {arr_conc_fam_err}"
        );

        // 4. Instantiating a generic struct's nested type parameter with
        //    `NonNull<u8>` must fail closed in both `extract_closed_gen_args`
        //    and `extract_concrete_body`.
        let pass_fn = find_local_fn(tcx, "pass_nn_top_level");
        let non_null_u8 = tcx
            .instantiate_bound_regions_with_erased(
                tcx.try_normalize_erasing_regions(
                    TypingEnv::non_body_analysis(tcx, pass_fn.to_def_id()),
                    tcx.fn_sig(pass_fn.to_def_id()).instantiate_identity(),
                )
                .expect("normalize pass_nn_top_level signature"),
            )
            .output();
        let wrap_fn = find_local_fn(tcx, "unwrap_wrap");
        let wrap_fam = lower_family(tcx, wrap_fn).expect("lower unwrap_wrap family");
        let wrap_inst = ty::Instance::try_resolve(
            tcx,
            mono_env,
            wrap_fn.to_def_id(),
            tcx.mk_args(&[non_null_u8.into()]),
        )
        .unwrap()
        .unwrap();
        let wrap_ga_err = extract_closed_gen_args(tcx, &wrap_fam, wrap_inst, &|_| None)
            .expect_err("unwrap_wrap::<NonNull<u8>> must fail closed in extract_closed_gen_args");
        assert!(
            wrap_ga_err.contains("NonNull"),
            "unexpected unwrap_wrap::<NonNull<u8>> gen_args error: {wrap_ga_err}"
        );
        let wrap_conc_err = extract_concrete_body(tcx, wrap_inst, &|_| None)
            .expect_err("unwrap_wrap::<NonNull<u8>> must fail closed in extract_concrete_body");
        assert!(
            wrap_conc_err.contains("NonNull"),
            "unexpected unwrap_wrap::<NonNull<u8>> concrete error: {wrap_conc_err}"
        );

        // 5. Positive controls: top-level `NonNull<u8>` locals/args/returns
        //    remain admitted and match concrete extraction exactly.
        let pass_fam = lower_family(tcx, pass_fn).expect("lower pass_nn_top_level family");
        let pass_inst = ty::Instance::try_resolve(
            tcx,
            mono_env,
            pass_fn.to_def_id(),
            tcx.mk_args(&[tcx.types.u8.into()]),
        )
        .unwrap()
        .unwrap();
        let pass_ga = extract_closed_gen_args(tcx, &pass_fam, pass_inst, &|_| None)
            .expect("extract_closed_gen_args pass_nn_top_level::<u8>");
        let pass_conc = extract_concrete_body(tcx, pass_inst, &|_| None)
            .expect("extract_concrete_body pass_nn_top_level::<u8>");
        check_parity(&pass_fam, &pass_ga, &pass_conc)
            .expect("pass_nn_top_level::<u8> family/concrete parity");

        let id_fn = find_local_fn(tcx, "id_generic");
        let id_fam = lower_family(tcx, id_fn).expect("lower id_generic family");
        let id_inst = ty::Instance::try_resolve(
            tcx,
            mono_env,
            id_fn.to_def_id(),
            tcx.mk_args(&[non_null_u8.into()]),
        )
        .unwrap()
        .unwrap();
        let id_ga = extract_closed_gen_args(tcx, &id_fam, id_inst, &|_| None)
            .expect("extract_closed_gen_args id_generic::<NonNull<u8>>");
        let id_conc = extract_concrete_body(tcx, id_inst, &|_| None)
            .expect("extract_concrete_body id_generic::<NonNull<u8>>");
        check_parity(&id_fam, &id_ga, &id_conc)
            .expect("id_generic::<NonNull<u8>> family/concrete parity");
    });
}

#[test]
fn t2_17b_const_args_unused_params_open_non_null_and_cleanup_parity() {
    let src = r#"
#![allow(dead_code)]
extern crate alloc;
use alloc::boxed::Box;
use core::ptr::NonNull;

#[repr(C)]
pub struct Tagged<T, const N: usize>(pub T);

#[repr(C)]
pub struct Flagged<T, const B: bool>(pub T);

#[repr(C)]
pub struct SignedTag<T, const K: i8>(pub T);

#[repr(C)]
pub struct CharTag<T, const C: char>(pub T);

#[repr(C)]
pub struct ConstU64<T, const N: u64>(pub T);

pub struct Wrap<T>(pub T);

pub fn id_tagged<T, const N: usize>(x: Tagged<T, N>) -> Tagged<T, N> {
    x
}

pub fn id_flagged<T, const B: bool>(x: Flagged<T, B>) -> Flagged<T, B> {
    x
}

pub fn pick_flag<T>(a: Flagged<T, true>, _b: Flagged<T, false>) -> Flagged<T, true> {
    a
}

pub fn with_signed_tag<T>(x: SignedTag<T, -1>) -> SignedTag<T, -1> {
    x
}

pub fn with_char_tag<T>(x: CharTag<T, 'Z'>) -> CharTag<T, 'Z'> {
    x
}

pub fn with_u64_tag<T>(x: ConstU64<T, 4>) -> ConstU64<T, 4> {
    x
}

pub fn repeat_n<T: Copy, const N: usize>(x: T) -> [T; N] {
    [x; N]
}

pub fn id_open_nn<T>(x: NonNull<T>) -> NonNull<T> {
    x
}

pub fn id_open_nn_unsized<T: ?Sized>(x: NonNull<T>) -> NonNull<T> {
    x
}

pub fn id_open_nn_arr<const N: usize>(x: NonNull<[u8; N]>) -> NonNull<[u8; N]> {
    x
}

pub fn size_of_open_nn<T>() -> usize {
    core::mem::size_of::<NonNull<T>>()
}

pub fn bad_nested_open_nn_tuple<T>(x: NonNull<T>, y: *const T) -> *const T {
    let _p = (x, y);
    y
}

pub fn bad_nested_open_nn_nn<T>(x: NonNull<NonNull<T>>) -> NonNull<NonNull<T>> {
    x
}

pub fn bad_nested_open_nn_arr<T, const N: usize>(x: [NonNull<T>; N]) -> [NonNull<T>; N] {
    x
}

pub fn bad_nested_open_nn_struct<T>(x: Wrap<NonNull<T>>) -> Wrap<NonNull<T>> {
    x
}

pub fn bad_nested_open_nn_ref<T>(x: &NonNull<T>) -> &NonNull<T> {
    x
}

pub fn bad_unsize_open_nn<T>(x: NonNull<[T; 2]>) -> NonNull<[T]> {
    x
}

unsafe extern "C-unwind" {
    fn foreign_may_unwind() -> !;
}

pub fn noop_helper() -> u32 {
    1
}

pub fn drop_second_box<T>(x: Box<T>, y: Box<T>) -> Box<T> {
    let _ = y;
    x
}

pub fn box_with_cleanup_abort<T>(x: Box<T>, flag: bool) -> Box<T> {
    if flag {
        unsafe { foreign_may_unwind() }
    }
    x
}

pub fn box_with_call<T>(x: Box<T>) -> Box<T> {
    let _ = noop_helper();
    x
}

pub fn box_with_assert<T>(x: Box<T>, s: &[u8], i: usize) -> (Box<T>, u8) {
    let v = s[i];
    (x, v)
}

pub fn box_with_literal_panic<T>(x: Box<T>, fail: bool) -> Box<T> {
    if fail {
        panic!("boom");
    }
    x
}

pub fn box_with_fmt_panic<T>(x: Box<T>, n: u32) -> Box<T> {
    if n == 0 {
        panic!("bad: {n}");
    }
    x
}
"#;
    let mut lean_src = String::new();
    run_with_crate_source(src, "t2_17b_parity", &["-Cpanic=abort"], |tcx| {
        let mono_env = TypingEnv::fully_monomorphized();
        let empty = BTreeMap::new();
        emit_lean_prelude(&mut lean_src, "TestT217b").expect("emit prelude");

        // 1. Unused const generic param `Tagged<T, N>` (usize).
        let tagged_fn = find_local_fn(tcx, "id_tagged");
        let tagged_fam = lower_family(tcx, tagged_fn).expect("lower id_tagged");
        let ga_tag1 = check_instance_parity(
            tcx,
            tagged_fn,
            &tagged_fam,
            tcx.mk_args(&[tcx.types.u32.into(), ty::Const::from_target_usize(tcx, 1).into()]),
            &empty,
        );
        let ga_tag2 = check_instance_parity(
            tcx,
            tagged_fn,
            &tagged_fam,
            tcx.mk_args(&[tcx.types.u32.into(), ty::Const::from_target_usize(tcx, 2).into()]),
            &empty,
        );
        assert_ne!(ga_tag1.layouts[0].id, ga_tag2.layouts[0].id);
        emit_lean_family(&mut lean_src, "id_tagged", &tagged_fam);
        emit_lean_gen_args(&mut lean_src, "id_tagged_u32_1", &ga_tag1);

        // 2. Parameterized and concrete non-usize const args (`bool`, `i8`,
        //    `char`, `u64`).
        let flagged_fn = find_local_fn(tcx, "id_flagged");
        let flagged_fam = lower_family(tcx, flagged_fn).expect("lower id_flagged");
        let ct_true = ty::Const::from_bits(tcx, 1, mono_env, tcx.types.bool);
        let ct_false = ty::Const::from_bits(tcx, 0, mono_env, tcx.types.bool);
        let ga_ft = check_instance_parity(
            tcx,
            flagged_fn,
            &flagged_fam,
            tcx.mk_args(&[tcx.types.u32.into(), ct_true.into()]),
            &empty,
        );
        let ga_ff = check_instance_parity(
            tcx,
            flagged_fn,
            &flagged_fam,
            tcx.mk_args(&[tcx.types.u32.into(), ct_false.into()]),
            &empty,
        );
        assert_ne!(
            ga_ft.layouts[0].id, ga_ff.layouts[0].id,
            "Flagged<u32, true> and Flagged<u32, false> must have distinct StructLayout.id values"
        );
        emit_lean_family(&mut lean_src, "id_flagged", &flagged_fam);
        emit_lean_gen_args(&mut lean_src, "id_flagged_u32_true", &ga_ft);

        let pick_fn = find_local_fn(tcx, "pick_flag");
        let pick_fam = lower_family(tcx, pick_fn).expect("lower pick_flag");
        assert_eq!(
            pick_fam.schema.layouts.len(),
            2,
            "Flagged<T, true> and Flagged<T, false> must occupy distinct layout slots"
        );
        let ga_pick = check_instance_parity(
            tcx,
            pick_fn,
            &pick_fam,
            tcx.mk_args(&[tcx.types.u32.into()]),
            &empty,
        );
        assert_ne!(ga_pick.layouts[0].id, ga_pick.layouts[1].id);
        emit_lean_family(&mut lean_src, "pick_flag", &pick_fam);
        emit_lean_gen_args(&mut lean_src, "pick_flag_u32", &ga_pick);

        for (name, slug) in [
            ("with_signed_tag", "signed_tag"),
            ("with_char_tag", "char_tag"),
            ("with_u64_tag", "u64_tag"),
        ] {
            let f = find_local_fn(tcx, name);
            let fam = lower_family(tcx, f).unwrap_or_else(|e| panic!("lower {name}: {e}"));
            let ga =
                check_instance_parity(tcx, f, &fam, tcx.mk_args(&[tcx.types.u32.into()]), &empty);
            emit_lean_family(&mut lean_src, slug, &fam);
            emit_lean_gen_args(&mut lean_src, &format!("{slug}_u32"), &ga);
        }

        // 3. `repeat_n<T: Copy, const N: usize>(x: T) -> [T; N]`.
        let rep_fn = find_local_fn(tcx, "repeat_n");
        let rep_fam = lower_family(tcx, rep_fn).expect("lower repeat_n");
        let ga_rep4 = check_instance_parity(
            tcx,
            rep_fn,
            &rep_fam,
            tcx.mk_args(&[tcx.types.u8.into(), ty::Const::from_target_usize(tcx, 4).into()]),
            &empty,
        );
        let ga_rep0 = check_instance_parity(
            tcx,
            rep_fn,
            &rep_fam,
            tcx.mk_args(&[tcx.types.u32.into(), ty::Const::from_target_usize(tcx, 0).into()]),
            &empty,
        );
        check_unique_inst_names(&[ga_rep4.clone(), ga_rep0]).expect("unique repeat_n instNames");
        emit_lean_family(&mut lean_src, "repeat_n", &rep_fam);
        emit_lean_gen_args(&mut lean_src, "repeat_n_u8_4", &ga_rep4);

        // 4. Top-level open `NonNull<T>` parity + nested open `NonNull<T>`
        //    refusals.
        let open_nn_fn = find_local_fn(tcx, "id_open_nn");
        let open_nn_fam = lower_family(tcx, open_nn_fn).expect("lower id_open_nn");
        let ga_nn_u8 = check_instance_parity(
            tcx,
            open_nn_fn,
            &open_nn_fam,
            tcx.mk_args(&[tcx.types.u8.into()]),
            &empty,
        );
        emit_lean_family(&mut lean_src, "id_open_nn", &open_nn_fam);
        emit_lean_gen_args(&mut lean_src, "id_open_nn_u8", &ga_nn_u8);

        let open_nn_unsized_fn = find_local_fn(tcx, "id_open_nn_unsized");
        let open_nn_unsized_fam =
            lower_family(tcx, open_nn_unsized_fn).expect("lower id_open_nn_unsized");
        let slice_u8 = ty::Ty::new_slice(tcx, tcx.types.u8);
        let _ = check_instance_parity(
            tcx,
            open_nn_unsized_fn,
            &open_nn_unsized_fam,
            tcx.mk_args(&[tcx.types.u8.into()]),
            &empty,
        );
        let _ = check_instance_parity(
            tcx,
            open_nn_unsized_fn,
            &open_nn_unsized_fam,
            tcx.mk_args(&[slice_u8.into()]),
            &empty,
        );

        let open_nn_arr_fn = find_local_fn(tcx, "id_open_nn_arr");
        let open_nn_arr_fam = lower_family(tcx, open_nn_arr_fn).expect("lower id_open_nn_arr");
        let _ = check_instance_parity(
            tcx,
            open_nn_arr_fn,
            &open_nn_arr_fam,
            tcx.mk_args(&[ty::Const::from_target_usize(tcx, 4).into()]),
            &empty,
        );

        let size_nn_fn = find_local_fn(tcx, "size_of_open_nn");
        let size_nn_fam = lower_family(tcx, size_nn_fn).expect("lower size_of_open_nn");
        let _ = check_instance_parity(
            tcx,
            size_nn_fn,
            &size_nn_fam,
            tcx.mk_args(&[tcx.types.u32.into()]),
            &empty,
        );

        // Instantiating `id_open_nn::<NonNull<u8>>` must fail closed (nested
        // NonNull).
        let non_null_u8 = tcx
            .instantiate_bound_regions_with_erased(
                tcx.try_normalize_erasing_regions(
                    mono_env,
                    tcx.fn_sig(open_nn_fn.to_def_id())
                        .instantiate(tcx, tcx.mk_args(&[tcx.types.u8.into()])),
                )
                .expect("normalize id_open_nn::<u8> sig"),
            )
            .output();
        let nested_inst = ty::Instance::try_resolve(
            tcx,
            mono_env,
            open_nn_fn.to_def_id(),
            tcx.mk_args(&[non_null_u8.into()]),
        )
        .unwrap()
        .unwrap();
        let nested_ga_err = extract_closed_gen_args(tcx, &open_nn_fam, nested_inst, &|_| None)
            .expect_err("id_open_nn::<NonNull<u8>> must fail closed");
        assert!(nested_ga_err.contains("NonNull"), "unexpected error: {nested_ga_err}");
        let nested_conc_err = extract_concrete_body(tcx, nested_inst, &|_| None)
            .expect_err("concrete id_open_nn::<NonNull<u8>> must fail closed");
        assert!(nested_conc_err.contains("NonNull"), "unexpected error: {nested_conc_err}");

        for (bad_name, needle) in [
            ("bad_nested_open_nn_tuple", "NonNull"),
            ("bad_nested_open_nn_nn", "NonNull"),
            ("bad_nested_open_nn_arr", "NonNull"),
            ("bad_nested_open_nn_struct", "NonNull"),
            ("bad_nested_open_nn_ref", "NonNull"),
            (
                "bad_unsize_open_nn",
                "only `NonNull::new_unchecked` and `NonNull::cast` may produce a NonNull",
            ),
        ] {
            let err = lower_family(tcx, find_local_fn(tcx, bad_name))
                .expect_err(&format!("{bad_name} must fail closed in lower_family"));
            assert!(err.contains(needle), "{bad_name} error `{err}` missing `{needle}`");
        }

        // 5. `-Cpanic=abort` dead cleanup-block & panic-formatting erasure
        //    parity.
        let box_u32 = {
            let drop_box_fn = find_local_fn(tcx, "drop_second_box");
            tcx.instantiate_bound_regions_with_erased(
                tcx.try_normalize_erasing_regions(
                    mono_env,
                    tcx.fn_sig(drop_box_fn.to_def_id())
                        .instantiate(tcx, tcx.mk_args(&[tcx.types.u32.into()])),
                )
                .expect("normalize drop_second_box::<u32> sig"),
            )
            .output()
        };
        let mut saw_cleanup_under_abort = false;
        let mut with_noop = BTreeMap::new();
        with_noop.insert("rust-path-v1::noop_helper".to_owned(), 1usize);
        for (name, slug, callees) in [
            ("drop_second_box", "drop_second_box", &empty),
            ("box_with_cleanup_abort", "box_cleanup_abort", &empty),
            ("box_with_call", "box_with_call", &with_noop),
            ("box_with_literal_panic", "box_lit_panic", &empty),
            ("box_with_fmt_panic", "box_fmt_panic", &empty),
        ] {
            let f = find_local_fn(tcx, name);
            {
                let mir_body = tcx.mir_drops_elaborated_and_const_checked(f).borrow();
                if mir_body.basic_blocks.iter().any(|bb| bb.is_cleanup) {
                    saw_cleanup_under_abort = true;
                } else if name == "box_with_cleanup_abort" {
                    panic!("expected `box_with_cleanup_abort` MIR to contain an is_cleanup block");
                }
            }
            let fam = lower_family(tcx, f).unwrap_or_else(|e| panic!("lower {name}: {e}"));
            let ga_u32 =
                check_instance_parity(tcx, f, &fam, tcx.mk_args(&[tcx.types.u32.into()]), callees);
            let _ga_box =
                check_instance_parity(tcx, f, &fam, tcx.mk_args(&[box_u32.into()]), callees);
            emit_lean_family(&mut lean_src, slug, &fam);
            emit_lean_gen_args(&mut lean_src, &format!("{slug}_u32"), &ga_u32);
        }
        assert!(
            saw_cleanup_under_abort,
            "expected at least one -Cpanic=abort generic Box<T> body to contain an is_cleanup block"
        );

        emit_lean_epilogue(&mut lean_src, "TestT217b").expect("emit epilogue");
    });

    // 6. `-Cpanic=unwind` negative refusal on the exact same cleanup-block
    //    body.
    run_with_crate_source(src, "t2_17b_unwind_neg", &["-Cpanic=unwind"], |tcx| {
        for name in ["drop_second_box", "box_with_literal_panic"] {
            let f = find_local_fn(tcx, name);
            let err = lower_family(tcx, f)
                .expect_err(&format!("{name} under -Cpanic=unwind must fail closed"));
            assert!(err.contains("cleanup block"), "unexpected unwind error for {name}: {err}");
        }
    });

    // 7. Lean 4.35 Type-0 (`levelParams = []`) elaboration of emitted T2-17b
    //    families.
    let dir = tempfile::tempdir().expect("create t2-17b lean temp dir");
    let stage_lib = dir.path().join("lib");
    std::fs::create_dir_all(&stage_lib).expect("create lean stage lib dir");
    let (lean, lean_path_str) = prepare_lean_oleans_paths(&stage_lib);
    let lean_file = dir.path().join("T217bFamilyTest.lean");
    let lean_olean = stage_lib.join("T217bFamilyTest.olean");
    std::fs::write(&lean_file, &lean_src).expect("write T217b emitted Lean");
    let out = Command::new(&lean)
        .current_dir(dir.path())
        .arg("-DwarningAsError=true")
        .arg("-o")
        .arg(&lean_olean)
        .arg(&lean_file)
        .env("LEAN_PATH", &lean_path_str)
        .output()
        .expect("run lean on T217b family module");
    assert!(
        out.status.success(),
        "lean failed on T217b emitted family module:\nstdout:\n{}\nstderr:\n{}\nsource:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
        lean_src
    );

    let level_params_file = dir.path().join("T217bLevelParams.lean");
    let level_params_src = r#"
import Lean
import T217bFamilyTest

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for name in [`TestT217b.bodyOf_id_tagged, `TestT217b.hyp_id_tagged,
               `TestT217b.bodyOf_id_flagged, `TestT217b.hyp_id_flagged,
               `TestT217b.bodyOf_pick_flag, `TestT217b.hyp_pick_flag,
               `TestT217b.bodyOf_signed_tag, `TestT217b.hyp_signed_tag,
               `TestT217b.bodyOf_char_tag, `TestT217b.hyp_char_tag,
               `TestT217b.bodyOf_u64_tag, `TestT217b.hyp_u64_tag,
               `TestT217b.bodyOf_repeat_n, `TestT217b.hyp_repeat_n,
               `TestT217b.bodyOf_id_open_nn, `TestT217b.hyp_id_open_nn,
               `TestT217b.bodyOf_drop_second_box, `TestT217b.hyp_drop_second_box,
               `TestT217b.bodyOf_box_cleanup_abort, `TestT217b.hyp_box_cleanup_abort,
               `TestT217b.bodyOf_box_with_call, `TestT217b.hyp_box_with_call,
               `TestT217b.bodyOf_box_lit_panic, `TestT217b.hyp_box_lit_panic,
               `TestT217b.bodyOf_box_fmt_panic, `TestT217b.hyp_box_fmt_panic] do
    let some info := env.find? name
      | throwError "missing constant {name}"
    if !info.levelParams.isEmpty then
      throwError "expected empty levelParams for {name}, got {info.levelParams}"
"#;
    std::fs::write(&level_params_file, level_params_src).expect("write T217b levelParams probe");
    let probe_out = Command::new(&lean)
        .current_dir(dir.path())
        .arg("-DwarningAsError=true")
        .arg(&level_params_file)
        .env("LEAN_PATH", &lean_path_str)
        .output()
        .expect("run lean levelParams check on T217bFamilyTest");
    assert!(
        probe_out.status.success(),
        "lean levelParams check failed on T217b:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&probe_out.stdout),
        String::from_utf8_lossy(&probe_out.stderr)
    );
}

#[test]
fn t2_17c_core_calls_and_generic_required_consts_parity() {
    let src = r#"
#![allow(dead_code, invalid_value)]
extern crate alloc;
use alloc::boxed::Box;
use core::marker::PhantomData;
use core::ptr::NonNull;

#[repr(C)]
pub struct Wrap<T>(pub T);

pub struct Assert<T>(PhantomData<T>);
impl<T> Assert<T> {
    pub const SIZE_POS: () = {
        assert!(core::mem::size_of::<T>() > 0);
    };
}

const fn layout_multiple_ok(sz: usize, al: usize) -> bool {
    sz >= al && sz.is_multiple_of(al)
}

// 1. Widened CoreCallOp surface in open generic families.
pub fn ptr_cast_const<T: ?Sized, U>(p: *const T) -> *const U {
    p.cast::<U>()
}

pub fn ptr_cast_mut<T, U>(p: *mut T) -> *mut U {
    p.cast::<U>()
}

pub fn nn_cast<T, U>(p: NonNull<T>) -> NonNull<U> {
    p.cast::<U>()
}

pub fn nn_as_ptr<T>(p: NonNull<T>) -> *mut T {
    p.as_ptr()
}

pub fn nn_as_ptr_slice<T>(p: NonNull<[T]>) -> *mut [T] {
    p.as_ptr()
}

pub fn ptr_is_null_const<T>(p: *const T) -> bool {
    p.is_null()
}

pub fn ptr_is_null_mut<T>(p: *mut T) -> bool {
    p.is_null()
}

pub fn ptr_is_aligned_const<T>(p: *const T) -> bool {
    p.is_aligned()
}

pub fn ptr_read_unaligned_fn<T>(p: *const T) -> T {
    unsafe { core::ptr::read_unaligned(p) }
}

pub fn ptr_write_unaligned_fn<T>(p: *mut T, v: T) {
    unsafe { core::ptr::write_unaligned(p, v) }
}

pub fn ptr_copy_nonoverlapping_fn<T>(src: *const T, dst: *mut T, n: usize) {
    unsafe { core::ptr::copy_nonoverlapping(src, dst, n) }
}

pub fn ptr_copy_from_nonoverlapping_fn<T>(dst: *mut T, src: *const T, n: usize) {
    unsafe { dst.copy_from_nonoverlapping(src, n) }
}

pub fn mem_zeroed_fn<T>() -> T {
    unsafe { core::mem::zeroed() }
}

pub fn mem_size_of_val_fn<T: ?Sized>(x: &T) -> usize {
    core::mem::size_of_val(x)
}

pub fn nn_new_unchecked_fn<T>(p: *mut T) -> NonNull<T> {
    unsafe { NonNull::new_unchecked(p) }
}

pub fn slice_split_at_fn<T>(s: &[T], mid: usize) -> (&[T], &[T]) {
    s.split_at(mid)
}

pub fn slice_split_at_mut_fn<T>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T]) {
    s.split_at_mut(mid)
}

// 2. Negative CoreCallOp cases (must fail closed).
pub fn bad_zeroed_open_nn<T>() -> NonNull<T> {
    unsafe { core::mem::zeroed() }
}

pub fn bad_zeroed_box<T>() -> Box<T> {
    unsafe { core::mem::zeroed() }
}

pub struct DstWrap<T> {
    pub head: u8,
    pub tail: [T],
}

pub fn bad_nn_as_ptr_dst<T>(p: NonNull<DstWrap<T>>) -> *mut DstWrap<T> {
    p.as_ptr()
}

pub fn bad_split_at_struct<T>(s: &[Wrap<T>], mid: usize) -> (&[Wrap<T>], &[Wrap<T>]) {
    s.split_at(mid)
}

// 3. Pure generic required_consts lowered via 0-TCB ConstSkel.
pub fn req_const_size_pos<T>() -> usize {
    const {
        assert!(core::mem::size_of::<T>() > 0);
    }
    core::mem::size_of::<T>()
}

pub fn req_const_size_align_n<T, U, const N: usize>() -> usize {
    const {
        assert!(core::mem::size_of::<T>() >= core::mem::align_of::<U>());
        assert!(core::mem::size_of::<T>() + N >= 4);
        assert!(N > 0);
    }
    N
}

pub fn req_const_assoc<T>() -> usize {
    let () = Assert::<T>::SIZE_POS;
    core::mem::size_of::<T>()
}

pub fn req_const_helper<T, U>() -> usize {
    const {
        assert!(layout_multiple_ok(
            core::mem::size_of::<T>(),
            core::mem::align_of::<U>(),
        ));
    }
    core::mem::size_of::<T>()
}

pub fn req_const_panic_fmt<T>() -> usize {
    const {
        if core::mem::size_of::<T>() == 0 {
            panic!("ZST forbidden");
        }
    }
    core::mem::size_of::<T>()
}

// 4. Negative unmodeled generic required_consts (must fail closed).
pub fn bad_req_const_needs_drop<T>() {
    const {
        assert!(!core::mem::needs_drop::<T>());
    }
}

pub fn bad_req_const_non_unit<T>() -> usize {
    const { core::mem::size_of::<T>() }
}

pub fn bad_req_const_loop<const N: usize>() {
    const {
        let mut i = 0;
        while i < N {
            i += 1;
        }
        assert!(i == N);
    }
}
"#;

    let mut lean_src = String::new();
    run_with_crate_source(src, "t2_17c_family_parity", &["-Cpanic=abort"], |tcx| {
        let empty: BTreeMap<String, usize> = BTreeMap::new();
        let mono_env = TypingEnv::fully_monomorphized();
        emit_lean_prelude(&mut lean_src, "TestT217c").expect("emit prelude");

        // 1. Widened CoreCallOp parity + Lean emission.
        let slice_u16 = ty::Ty::new_slice(tcx, tcx.types.u16);
        for (name, slug, inst_args) in [
            (
                "ptr_cast_const",
                "ptr_cast_const",
                tcx.mk_args(&[tcx.types.u32.into(), tcx.types.u8.into()]),
            ),
            (
                "ptr_cast_const",
                "ptr_cast_slice",
                tcx.mk_args(&[slice_u16.into(), tcx.types.u8.into()]),
            ),
            (
                "ptr_cast_mut",
                "ptr_cast_mut",
                tcx.mk_args(&[tcx.types.u32.into(), tcx.types.u8.into()]),
            ),
            ("nn_cast", "nn_cast", tcx.mk_args(&[tcx.types.u32.into(), tcx.types.u8.into()])),
            ("nn_as_ptr", "nn_as_ptr", tcx.mk_args(&[tcx.types.u32.into()])),
            ("nn_as_ptr_slice", "nn_as_ptr_slice", tcx.mk_args(&[tcx.types.u16.into()])),
            ("ptr_is_null_const", "ptr_is_null_const", tcx.mk_args(&[tcx.types.u32.into()])),
            ("ptr_is_null_mut", "ptr_is_null_mut", tcx.mk_args(&[tcx.types.u16.into()])),
            ("ptr_is_aligned_const", "ptr_is_aligned_const", tcx.mk_args(&[tcx.types.u32.into()])),
            ("ptr_read_unaligned_fn", "ptr_read_unaligned", tcx.mk_args(&[tcx.types.u32.into()])),
            ("ptr_write_unaligned_fn", "ptr_write_unaligned", tcx.mk_args(&[tcx.types.u32.into()])),
            (
                "ptr_copy_nonoverlapping_fn",
                "ptr_copy_nonoverlapping",
                tcx.mk_args(&[tcx.types.u32.into()]),
            ),
            (
                "ptr_copy_from_nonoverlapping_fn",
                "ptr_copy_from_nonoverlapping",
                tcx.mk_args(&[tcx.types.u32.into()]),
            ),
            ("mem_zeroed_fn", "mem_zeroed", tcx.mk_args(&[tcx.types.u32.into()])),
            ("mem_size_of_val_fn", "mem_size_of_val_u32", tcx.mk_args(&[tcx.types.u32.into()])),
            ("mem_size_of_val_fn", "mem_size_of_val_slice", tcx.mk_args(&[slice_u16.into()])),
            ("mem_size_of_val_fn", "mem_size_of_val_str", tcx.mk_args(&[tcx.types.str_.into()])),
            ("nn_new_unchecked_fn", "nn_new_unchecked", tcx.mk_args(&[tcx.types.u32.into()])),
            ("slice_split_at_fn", "slice_split_at", tcx.mk_args(&[tcx.types.u32.into()])),
            ("slice_split_at_mut_fn", "slice_split_at_mut", tcx.mk_args(&[tcx.types.u32.into()])),
        ] {
            let f = find_local_fn(tcx, name);
            let fam = lower_family(tcx, f).unwrap_or_else(|e| panic!("lower {name}: {e}"));
            let ga = check_instance_parity(tcx, f, &fam, inst_args, &empty);
            if slug != "ptr_cast_slice"
                && slug != "mem_size_of_val_slice"
                && slug != "mem_size_of_val_str"
            {
                emit_lean_family(&mut lean_src, slug, &fam);
            }
            emit_lean_gen_args(&mut lean_src, &format!("{slug}_args"), &ga);
        }

        // 2. Negative CoreCallOp checks.
        for (bad_name, needle) in [
            ("bad_zeroed_open_nn", "null NonNull"),
            ("bad_zeroed_box", "unsupported open core::mem::zeroed"),
            ("bad_nn_as_ptr_dst", "not owned data"),
            ("bad_split_at_struct", "isSizedNoRefV2Ty"),
        ] {
            let err = lower_family(tcx, find_local_fn(tcx, bad_name))
                .expect_err(&format!("{bad_name} must fail closed"));
            assert!(err.contains(needle), "{bad_name} error `{err}` missing `{needle}`");
        }

        // `mem_zeroed_fn::<NonNull<u8>>` must fail closed in GenArgs
        // extraction.
        let nn_as_ptr_fn = find_local_fn(tcx, "nn_as_ptr");
        let non_null_u8 = tcx
            .instantiate_bound_regions_with_erased(
                tcx.try_normalize_erasing_regions(
                    mono_env,
                    tcx.fn_sig(nn_as_ptr_fn.to_def_id())
                        .instantiate(tcx, tcx.mk_args(&[tcx.types.u8.into()])),
                )
                .expect("normalize nn_as_ptr::<u8> sig"),
            )
            .inputs()[0];
        let mem_zeroed_fn = find_local_fn(tcx, "mem_zeroed_fn");
        let mem_zeroed_fam = lower_family(tcx, mem_zeroed_fn).expect("lower mem_zeroed_fn");
        let zeroed_nn_inst = ty::Instance::try_resolve(
            tcx,
            mono_env,
            mem_zeroed_fn.to_def_id(),
            tcx.mk_args(&[non_null_u8.into()]),
        )
        .unwrap()
        .unwrap();
        let err = extract_closed_gen_args(tcx, &mem_zeroed_fam, zeroed_nn_inst, &|_| None)
            .expect_err("mem_zeroed_fn::<NonNull<u8>> must fail closed");
        assert!(err.contains("NonNull"), "unexpected zeroed NonNull error: {err}");

        // 3. Pure generic required_consts parity + HypClass::ConstAssertion.
        let size_pos_fn = find_local_fn(tcx, "req_const_size_pos");
        let size_pos_fam = lower_family(tcx, size_pos_fn).expect("lower req_const_size_pos");
        assert_eq!(size_pos_fam.hypotheses.const_assertions.len(), 1);
        assert!(size_pos_fam.hypotheses.predicates.iter().any(|p| {
            p.disposition == PredicateDisposition::Mapped(HypClass::ConstAssertion)
                && p.raw_text.starts_with("required_const(")
        }));
        let size_pos_u32 = check_instance_parity(
            tcx,
            size_pos_fn,
            &size_pos_fam,
            tcx.mk_args(&[tcx.types.u32.into()]),
            &empty,
        );
        emit_lean_family(&mut lean_src, "req_const_size_pos", &size_pos_fam);
        emit_lean_gen_args(&mut lean_src, "req_const_size_pos_u32", &size_pos_u32);

        let sa_fn = find_local_fn(tcx, "req_const_size_align_n");
        let sa_fam = lower_family(tcx, sa_fn).expect("lower req_const_size_align_n");
        let c2 = ty::Const::from_target_usize(tcx, 2);
        let sa_ga = check_instance_parity(
            tcx,
            sa_fn,
            &sa_fam,
            tcx.mk_args(&[tcx.types.u64.into(), tcx.types.u32.into(), c2.into()]),
            &empty,
        );
        emit_lean_family(&mut lean_src, "req_const_size_align_n", &sa_fam);
        emit_lean_gen_args(&mut lean_src, "req_const_size_align_n_args", &sa_ga);

        let assoc_fn = find_local_fn(tcx, "req_const_assoc");
        let assoc_fam = lower_family(tcx, assoc_fn).expect("lower req_const_assoc");
        let assoc_ga = check_instance_parity(
            tcx,
            assoc_fn,
            &assoc_fam,
            tcx.mk_args(&[tcx.types.u32.into()]),
            &empty,
        );
        emit_lean_family(&mut lean_src, "req_const_assoc", &assoc_fam);
        emit_lean_gen_args(&mut lean_src, "req_const_assoc_u32", &assoc_ga);

        let helper_fn = find_local_fn(tcx, "req_const_helper");
        let helper_fam = lower_family(tcx, helper_fn).expect("lower req_const_helper");
        assert_eq!(helper_fam.hypotheses.const_assertions[0].program.fns.len(), 2);
        let helper_ga = check_instance_parity(
            tcx,
            helper_fn,
            &helper_fam,
            tcx.mk_args(&[tcx.types.u64.into(), tcx.types.u32.into()]),
            &empty,
        );
        emit_lean_family(&mut lean_src, "req_const_helper", &helper_fam);
        emit_lean_gen_args(&mut lean_src, "req_const_helper_args", &helper_ga);

        let pf_fn = find_local_fn(tcx, "req_const_panic_fmt");
        let pf_fam = lower_family(tcx, pf_fn).expect("lower req_const_panic_fmt");
        let pf_ga = check_instance_parity(
            tcx,
            pf_fn,
            &pf_fam,
            tcx.mk_args(&[tcx.types.u32.into()]),
            &empty,
        );
        emit_lean_family(&mut lean_src, "req_const_panic_fmt", &pf_fam);
        emit_lean_gen_args(&mut lean_src, "req_const_panic_fmt_u32", &pf_ga);

        // 4. Negative unmodeled generic required_consts must fail closed.
        for bad_name in ["bad_req_const_needs_drop", "bad_req_const_non_unit", "bad_req_const_loop"]
        {
            let err = lower_family(tcx, find_local_fn(tcx, bad_name))
                .expect_err(&format!("{bad_name} must fail closed"));
            assert!(
                err.contains("generic const"),
                "{bad_name} error `{err}` missing `generic const`"
            );
        }

        // Kernel-checked Lean proofs of emitted `ConstOk` hypotheses:
        // `req_const_size_pos` holds at `u32` and fails closed at `()`.
        lean_src.push_str(
            r#"
def testProgFor (b : Trusted.MirAst.Body) : Trusted.MirAst.Program := {
  scope := .unit,
  pointerWidthBits := 64,
  mirProfileVersion := 2,
  bodies := [b],
  entryDefId := 0
}

theorem check_req_const_size_pos_u32_hyp :
    hyp_req_const_size_pos
      (testProgFor (bodyOf_req_const_size_pos genArgs_req_const_size_pos_u32))
      genArgs_req_const_size_pos_u32 := by
  dsimp [hyp_req_const_size_pos, bodyOf_req_const_size_pos,
         genArgs_req_const_size_pos_u32, testProgFor,
         Anneal.Generics.ProgramWfV2, Anneal.Generics.sizedV2,
         Anneal.Generics.ConstSkel.ConstOk]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem check_req_const_size_pos_unit_rejected :
    let a : Anneal.Generics.GenArgs :=
      { genArgs_req_const_size_pos_u32 with tys := [.unit] }
    ¬ hyp_req_const_size_pos (testProgFor (bodyOf_req_const_size_pos a)) a := by
  dsimp only
  intro h
  have hConst := h.2.2.2.2.2.2.2.2.2.2
  dsimp [genArgs_req_const_size_pos_u32, Anneal.Generics.ConstSkel.ConstOk] at hConst
  change Anneal.Generics.ConstSkel.ConstOutcome.fail =
    Anneal.Generics.ConstSkel.ConstOutcome.ok () at hConst
  cases hConst
"#,
        );
        emit_lean_epilogue(&mut lean_src, "TestT217c").expect("emit epilogue");
    });

    // 4b. Failing CTFE instances (`req_const_size_pos::<()>` and
    //     `req_const_size_align_n::<u8, u32, 2>`) emit rustc E0080 diagnostics,
    //     so verify them in isolated sessions so `dcx.has_errors()` does not
    //     poison subsequent `lower_family` calls.
    let mut checked_unit_fail = false;
    let _ = rustc_driver::catch_fatal_errors(|| {
        run_with_crate_source(src, "t2_17c_family_parity_fail_unit", &["-Cpanic=abort"], |tcx| {
            let mono_env = TypingEnv::fully_monomorphized();
            let size_pos_fn = find_local_fn(tcx, "req_const_size_pos");
            let size_pos_fam = lower_family(tcx, size_pos_fn).expect("lower req_const_size_pos");
            let unit_inst = ty::Instance::try_resolve(
                tcx,
                mono_env,
                size_pos_fn.to_def_id(),
                tcx.mk_args(&[tcx.types.unit.into()]),
            )
            .unwrap()
            .unwrap();
            assert!(
                extract_closed_gen_args(tcx, &size_pos_fam, unit_inst, &|_| None).is_err(),
                "req_const_size_pos::<()> must fail closed in GenArgs extraction"
            );
            assert!(
                extract_concrete_body(tcx, unit_inst, &|_| None).is_err(),
                "req_const_size_pos::<()> must fail closed in concrete capture"
            );
            checked_unit_fail = true;
        });
    });
    assert!(checked_unit_fail, "req_const_size_pos::<()> fail-closed check must run");

    let mut checked_sa_fail = false;
    let _ = rustc_driver::catch_fatal_errors(|| {
        run_with_crate_source(src, "t2_17c_family_parity_fail_sa", &["-Cpanic=abort"], |tcx| {
            let mono_env = TypingEnv::fully_monomorphized();
            let sa_fn = find_local_fn(tcx, "req_const_size_align_n");
            let sa_fam = lower_family(tcx, sa_fn).expect("lower req_const_size_align_n");
            let c2 = ty::Const::from_target_usize(tcx, 2);
            let sa_bad_inst = ty::Instance::try_resolve(
                tcx,
                mono_env,
                sa_fn.to_def_id(),
                tcx.mk_args(&[tcx.types.u8.into(), tcx.types.u32.into(), c2.into()]),
            )
            .unwrap()
            .unwrap();
            assert!(
                extract_closed_gen_args(tcx, &sa_fam, sa_bad_inst, &|_| None).is_err(),
                "req_const_size_align_n::<u8, u32, 2> must fail closed"
            );
            checked_sa_fail = true;
        });
    });
    assert!(checked_sa_fail, "req_const_size_align_n::<u8, u32, 2> fail-closed check must run");

    // 5. Lean 4.35 Type-0 (`levelParams = []`) elaboration of emitted T2-17c
    //    families and kernel-checked `ConstOk` proofs.
    let dir = tempfile::tempdir().expect("create t2-17c lean temp dir");
    let stage_lib = dir.path().join("lib");
    std::fs::create_dir_all(&stage_lib).expect("create lean stage lib dir");
    let (lean, lean_path_str) = prepare_lean_oleans_paths(&stage_lib);
    let lean_file = dir.path().join("T217cFamilyTest.lean");
    let lean_olean = stage_lib.join("T217cFamilyTest.olean");
    std::fs::write(&lean_file, &lean_src).expect("write T217c emitted Lean");
    let out = Command::new(&lean)
        .current_dir(dir.path())
        .arg("-DwarningAsError=true")
        .arg("-o")
        .arg(&lean_olean)
        .arg(&lean_file)
        .env("LEAN_PATH", &lean_path_str)
        .output()
        .expect("run lean on T217c family module");
    assert!(
        out.status.success(),
        "lean failed on T217c emitted family module:\nstdout:\n{}\nstderr:\n{}\nsource:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
        lean_src
    );

    let level_params_file = dir.path().join("T217cLevelParams.lean");
    let level_params_src = r#"
import Lean
import T217cFamilyTest

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  for name in [`TestT217c.bodyOf_ptr_cast_const, `TestT217c.hyp_ptr_cast_const,
               `TestT217c.bodyOf_ptr_cast_mut, `TestT217c.hyp_ptr_cast_mut,
               `TestT217c.bodyOf_nn_cast, `TestT217c.hyp_nn_cast,
               `TestT217c.bodyOf_nn_as_ptr, `TestT217c.hyp_nn_as_ptr,
               `TestT217c.bodyOf_ptr_is_null_const, `TestT217c.hyp_ptr_is_null_const,
               `TestT217c.bodyOf_ptr_is_null_mut, `TestT217c.hyp_ptr_is_null_mut,
               `TestT217c.bodyOf_ptr_is_aligned_const, `TestT217c.hyp_ptr_is_aligned_const,
               `TestT217c.bodyOf_ptr_read_unaligned, `TestT217c.hyp_ptr_read_unaligned,
               `TestT217c.bodyOf_ptr_write_unaligned, `TestT217c.hyp_ptr_write_unaligned,
               `TestT217c.bodyOf_ptr_copy_nonoverlapping, `TestT217c.hyp_ptr_copy_nonoverlapping,
               `TestT217c.bodyOf_ptr_copy_from_nonoverlapping,
               `TestT217c.hyp_ptr_copy_from_nonoverlapping,
               `TestT217c.bodyOf_mem_zeroed, `TestT217c.hyp_mem_zeroed,
               `TestT217c.bodyOf_mem_size_of_val_u32, `TestT217c.hyp_mem_size_of_val_u32,
               `TestT217c.bodyOf_nn_new_unchecked, `TestT217c.hyp_nn_new_unchecked,
               `TestT217c.bodyOf_slice_split_at, `TestT217c.hyp_slice_split_at,
               `TestT217c.bodyOf_slice_split_at_mut, `TestT217c.hyp_slice_split_at_mut,
               `TestT217c.bodyOf_req_const_size_pos, `TestT217c.hyp_req_const_size_pos,
               `TestT217c.bodyOf_req_const_size_align_n, `TestT217c.hyp_req_const_size_align_n,
               `TestT217c.bodyOf_req_const_assoc, `TestT217c.hyp_req_const_assoc,
               `TestT217c.bodyOf_req_const_helper, `TestT217c.hyp_req_const_helper,
               `TestT217c.bodyOf_req_const_panic_fmt, `TestT217c.hyp_req_const_panic_fmt] do
    let some info := env.find? name
      | throwError "missing constant {name}"
    if !info.levelParams.isEmpty then
      throwError "expected empty levelParams for {name}, got {info.levelParams}"
"#;
    std::fs::write(&level_params_file, level_params_src).expect("write T217c levelParams probe");
    let probe_out = Command::new(&lean)
        .current_dir(dir.path())
        .arg("-DwarningAsError=true")
        .arg(&level_params_file)
        .env("LEAN_PATH", &lean_path_str)
        .output()
        .expect("run lean levelParams check on T217cFamilyTest");
    assert!(
        probe_out.status.success(),
        "lean levelParams check failed on T217c:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&probe_out.stdout),
        String::from_utf8_lossy(&probe_out.stderr)
    );
}
