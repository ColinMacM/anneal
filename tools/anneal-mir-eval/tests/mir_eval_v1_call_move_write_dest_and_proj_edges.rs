// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_mir_eval::eval`: step accounting, Profile v1
//! call admission, move-deinit byte spans and local tracking, Profile v2 index
//! and projected type stepping, projected deref writes, and copy-span checks.
//!
//! Several Profile v2 tests seed `MachineState` with an admitted stub body and
//! step a second body to unit-test `step_v2` directly on compound pointee types
//! outside Profile v2 entry admission; this does not imply entry support.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, CastKind, ConstLit, EvalConfig,
    FaultDetail, FaultKind, IntTy, IntWidth, LocalSlot, MachineState, Mutability, Operand, Outcome,
    PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue, ScalarVal, Scope, Statement,
    StepOutcome, StepTrace, StructLayout, StructTy, SysrootNumKind, SysrootNumOp, TargetEndian,
    TerminalOut, Terminator, Ty, UbClass, UnwindAction, Val, eval_body, eval_body_with_config,
};

type Flt = (FaultKind, Option<UbClass>);
const U16_I: IntTy = IntTy { width: IntWidth::I16, signed: false };
const U32_I: IntTy = IntTy { width: IntWidth::I32, signed: false };
const T_U8: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const T_U16: Ty = Ty::Int(U16_I);
const T_U32: Ty = Ty::Int(U32_I);
const T_USIZE: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const T_OP16: Ty = Ty::OverflowPair(U16_I);
const T_OP32: Ty = Ty::OverflowPair(U32_I);
const MUT: Mutability = Mutability::Mut;
const DRF: ProjectionElem = ProjectionElem::Deref;
const UNSUP: Flt = (FaultKind::Unsupported, None);
const CFG2: EvalConfig = EvalConfig::profile_v2(TargetEndian::Little);

const fn ub(c: UbClass) -> Flt {
    (FaultKind::Undefined, Some(c))
}
fn ptr_t(p: Ty) -> Ty {
    Ty::RawPtr { mutability: MUT, pointee: Box::new(p) }
}
fn ref_t(p: Ty) -> Ty {
    Ty::Ref { mutability: MUT, pointee: Box::new(p) }
}
fn arr_t(e: Ty, len: u64) -> Ty {
    Ty::Array { elem: Box::new(e), len }
}
fn cu(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn cp(local: u32, p: Vec<ProjectionElem>) -> Operand {
    Operand::Copy { local, projection: p }
}
fn asg(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn asgp(local: u32, projection: Vec<ProjectionElem>, value: Rvalue) -> Statement {
    Statement::Assign { local, projection, value }
}
fn uo(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn rf(l: u32) -> Rvalue {
    Rvalue::Ref { mutability: MUT, place: Place::local(l) }
}
fn ao(l: u32) -> Rvalue {
    Rvalue::AddressOf { mutability: MUT, place: Place::local(l) }
}
fn cidx(offset: u64) -> ProjectionElem {
    ProjectionElem::ConstantIndex { offset, min_length: offset + 1, from_end: false }
}
fn fld(field_idx: u32, ty: Ty) -> ProjectionElem {
    ProjectionElem::Field { field_idx, ty }
}
fn pv(alloc_id: Option<u64>, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}
fn b1(id: &str, args: usize, tys: &[Ty], stmts: Vec<Statement>) -> Body {
    let blocks = vec![Block { statements: stmts, terminator: Terminator::Ret, cleanup: false }];
    Body { arg_count: args, is_unsafe: false, local_tys: tys.to_vec(), blocks, identity: id.into() }
}
fn prog(version: u32, bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::SelectedUnit { roots: BTreeSet::new(), instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: version,
    }
}
fn p2(args: usize, tys: &[Ty], stmts: Vec<Statement>) -> Program {
    prog(2, vec![b1("entry", args, tys, stmts)])
}
fn chk(lbl: &str, f: &FaultDetail, flt: Flt, needle: &str) {
    assert_eq!((f.kind, f.ub_class), flt, "{lbl}: {f:?}");
    assert!(f.reason.contains(needle), "{lbl}: want `{needle}`, got `{}`", f.reason);
}
fn cm_alloc(alloc_id: u64, align_log2: u32, len: usize) -> CallerMemory {
    let bytes = vec![AllocByte::Init { byte: 0, prov: None }; len];
    CallerMemory {
        allocations: vec![Allocation { alloc_id, align_log2, mutability: MUT, bytes, live: true }],
    }
}
/// Seed `MachineState` with an admitted stub body to unit-test `step_v2`
/// directly on compound pointee types outside Profile v2 entry admission.
fn init_v2(args: &[Val], seed_tys: &[Ty], cm: &CallerMemory) -> MachineState {
    init_v2_with_stmts(args, seed_tys, Vec::new(), cm)
}
fn init_v2_with_stmts(
    args: &[Val],
    seed_tys: &[Ty],
    stmts: Vec<Statement>,
    cm: &CallerMemory,
) -> MachineState {
    let sp = p2(args.len(), seed_tys, stmts);
    MachineState::init_with_caller_mem(&sp, 0, args, cm.clone(), &CFG2).expect("seed init")
}
fn run_v2(lbl: &str, st: &mut MachineState, p: &Program, want: Result<Val, (Flt, &str)>) {
    for i in 0..16 {
        match (st.step(p, &CFG2), &want) {
            (StepOutcome::Stepped { .. }, _) => {}
            (StepOutcome::Done(TerminalOut::Returned { ret, .. }), Ok(w)) => {
                return assert_eq!(&ret, w, "{lbl}");
            }
            (StepOutcome::Fault(f), Err((flt, msg))) => return chk(lbl, &f, *flt, msg),
            (got, _) => panic!("{lbl}: step {i} got {got:?}, want {want:?}"),
        }
    }
    panic!("{lbl}: did not finish");
}
fn add_ovf(ty: IntTy, a: u128, b: u128) -> Rvalue {
    let t = Ty::Int(ty);
    Rvalue::Binary { op: BinOp::AddWithOverflow, left: cu(t.clone(), a), right: cu(t, b) }
}
fn step_n(st: &mut MachineState, p: &Program, n: usize) {
    (0..n).for_each(|_| assert!(matches!(st.step(p, &CFG2), StepOutcome::Stepped { .. })));
}
fn term_body(id: &str, term: Terminator) -> Body {
    let b = vec![
        Block { statements: vec![], terminator: term, cleanup: false },
        Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
    ];
    Body { arg_count: 0, is_unsafe: false, local_tys: vec![T_U32], blocks: b, identity: id.into() }
}
fn assert_ret_sc(tr: &StepTrace, want: Val, sc: usize) {
    assert!(
        matches!(&tr.outcome, Outcome::Returned(TerminalOut::Returned { ret, .. }) if *ret == want)
    );
    assert_eq!(tr.final_state.as_ref().expect("state").step_count, sc);
}

#[test]
fn step_count_and_v1_admission_edges() {
    let s1 = vec![Statement::Nop, asg(0, uo(cu(T_U32, 7)))];
    assert_ret_sc(&eval_body(&prog(1, vec![b1("e1", 0, &[T_U32], s1)]), 0, &[], 8), Val::u32(7), 3);
    let p2_st = p2(0, &[T_U32], vec![Statement::Nop, asg(0, uo(cu(T_U32, 9)))]);
    assert_ret_sc(&eval_body_with_config(&p2_st, 0, &[], 8, &CFG2), Val::u32(9), 3);

    let sys_t = Terminator::SysrootCall {
        op: SysrootNumOp { kind: SysrootNumKind::UncheckedAdd, ty: U32_I },
        args: vec![cu(T_U32, 1), cu(T_U32, 2)],
        dst_local: 0,
        dst_projection: vec![],
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    let sys_b = term_body("sc", sys_t);
    let ok_h = b1("h", 0, &[T_U32], vec![asg(0, uo(cu(T_U32, 1)))]);
    assert_ret_sc(&eval_body(&prog(1, vec![sys_b.clone(), ok_h]), 0, &[], 16), Val::u32(3), 4);
    let Outcome::Fault(f_eq) =
        eval_body(&prog(1, vec![sys_b, b1("h", 0, &[], vec![])]), 0, &[], 16).outcome
    else {
        panic!("no fault");
    };
    chk("single_body_arg_eq_len", &f_eq, UNSUP, "transitive Profile v1 body static admission");

    let call_t = Terminator::Call {
        callee: 1,
        args: vec![],
        dst_local: 0,
        dst_projection: vec![],
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    let caller = term_body("caller", call_t);
    let valid_p =
        prog(1, vec![caller.clone(), b1("callee", 0, &[T_U32], vec![asg(0, uo(cu(T_U32, 11)))])]);
    assert_ret_sc(&eval_body(&valid_p, 0, &[], 16), Val::u32(11), 4);

    let bad_c = Rvalue::Cast { cast_kind: CastKind::IntToInt, operand: cu(T_U8, 1), ty: T_U8 };
    let bads = [
        ("oob_stor", b1("callee", 0, &[T_U32], vec![Statement::StorageLive { local: 99 }])),
        (
            "bad_discr",
            b1(
                "callee",
                0,
                &[T_U32, Ty::Ordering],
                vec![asg(0, Rvalue::Discriminant { place: Place::local(1) })],
            ),
        ),
        ("bad_cast", b1("callee", 0, &[T_U32], vec![asg(0, bad_c)])),
        ("bad_assign", b1("callee", 0, &[T_U32, T_U8], vec![asg(0, uo(cp(1, vec![])))])),
        ("unsup_loc", b1("callee", 0, &[T_U32, Ty::Unsupported], vec![])),
    ];
    let v1 = EvalConfig::profile_v1();
    for (lbl, bad) in bads {
        let mut st = MachineState::init(&valid_p, 0, &[], &v1).expect("init");
        let StepOutcome::Fault(f) = st.step(&prog(1, vec![caller.clone(), bad]), &v1) else {
            panic!("{lbl}: no fault")
        };
        chk(lbl, &f, UNSUP, "rejected by Profile v1 static admission");
    }
}

#[test]
fn move_deinit_span_and_clear_local_edges() {
    let em = CallerMemory::default();
    let pair_s = Ty::Struct(StructTy {
        layout: StructLayout { id: 1, size: 8, align_log2: 2, field_offsets: vec![0, 4] },
        fields: vec![T_U32, Ty::Bool],
    });
    let seed = [Ty::Bool, pair_s.clone(), ptr_t(T_U8), pair_s.clone(), T_U32];
    let exec = [Ty::Bool, pair_s.clone(), ref_t(pair_s.clone()), pair_s, T_U32];
    let init_pair = || Val::Tuple(vec![Val::u32(3), Val::Bool(false)]);
    let mk_p = |tail: Vec<Statement>| {
        let mut s = vec![
            Statement::Nop,
            asg(2, rf(1)),
            asg(3, uo(Operand::Move { local: 1, projection: vec![] })),
            asgp(2, vec![DRF, fld(0, T_U32)], uo(cu(T_U32, 10))),
        ];
        s.extend(tail);
        p2(1, &exec, s)
    };
    let p_ok = mk_p(vec![
        asgp(2, vec![DRF, fld(1, Ty::Bool)], uo(cu(Ty::Bool, 1))),
        asg(0, uo(cp(2, vec![DRF, fld(1, Ty::Bool)]))),
    ]);
    run_v2("reinit_f1_ok", &mut init_v2(&[init_pair()], &seed, &em), &p_ok, Ok(Val::Bool(true)));

    let p_mv = mk_p(vec![asg(0, uo(cp(2, vec![DRF, fld(1, Ty::Bool)])))]);
    run_v2(
        "clear_span_f1",
        &mut init_v2(&[init_pair()], &seed, &em),
        &p_mv,
        Err((ub(UbClass::MoveDeinitLocalRead), "uninit")),
    );

    let chk_uninit = |lbl: &str, p: &Program, n: usize, c: UbClass| {
        let mut st = init_v2(&[init_pair()], &seed, &em);
        step_n(&mut st, p, n);
        let LocalSlot::Indirect { place } = st.frames[0].locals[1] else { panic!("indirect") };
        st.mem.write_uninit(place, 4, 2).expect("write_uninit");
        run_v2(lbl, &mut st, p, Err((ub(c), "uninit")));
    };
    let p_has = mk_p(vec![asg(4, uo(cp(2, vec![DRF, fld(0, T_U32)])))]);
    chk_uninit("has_deinit", &p_has, 4, UbClass::UninitMemoryRead);
    let p_ind = mk_p(vec![
        asgp(2, vec![DRF, fld(1, Ty::Bool)], uo(cu(Ty::Bool, 1))),
        asg(3, uo(cp(1, vec![]))),
    ]);
    chk_uninit("uninit_ind", &p_ind, 5, UbClass::MoveDeinitLocalRead);

    let mv1 = Operand::Move { local: 1, projection: vec![] };
    let s_clr = vec![
        asg(1, uo(cu(T_U32, 1))),
        asg(2, uo(mv1)),
        asg(1, uo(cu(T_U32, 2))),
        asg(0, uo(cp(1, vec![]))),
    ];
    let p_clr = p2(0, &[T_U32, T_U32, T_U32], s_clr);
    let mut st = MachineState::init(&p_clr, 0, &[], &CFG2).expect("init");
    step_n(&mut st, &p_clr, 3);
    st.frames[0].locals[1] = LocalSlot::Immediate { val: None };
    run_v2("clear_local", &mut st, &p_clr, Err((ub(UbClass::UninitLocalRead), "uninitialized")));
}

#[test]
fn v2_index_local_and_step_projected_ty_edges() {
    let (a4, cm) = (arr_t(T_U8, 4), cm_alloc(1, 0, 4));
    let seed = [T_U8, ptr_t(T_U8), T_USIZE];
    let idx_s = vec![
        asgp(1, vec![DRF, ProjectionElem::Index { local: 2 }], uo(cu(T_U8, 55))),
        asg(0, uo(cp(1, vec![DRF, ProjectionElem::Index { local: 2 }]))),
    ];
    let idx_p = p2(2, &[T_U8, ref_t(a4.clone()), T_USIZE], idx_s);
    let v_us = |v| Val::Scalar(ScalarVal::new(IntWidth::Isize, false, v));
    let mut st = init_v2(&[pv(Some(1), 0), v_us(2)], &seed, &cm);
    run_v2("idx_imm_ok", &mut st, &idx_p, Ok(Val::u8(55)));

    let mut st = init_v2(&[pv(Some(1), 0), v_us(0)], &seed, &cm);
    st.frames[0].locals[2] = LocalSlot::PartialTuple { fields: vec![None] };
    run_v2("idx_pt", &mut st, &idx_p, Err((ub(UbClass::MoveDeinitLocalRead), "partially moved")));

    for (lbl, w, s) in [("idx_u32", IntWidth::I32, false), ("idx_isize", IntWidth::Isize, true)] {
        let mut st = init_v2(&[pv(Some(1), 0), v_us(0)], &seed, &cm);
        st.frames[0].locals[2] =
            LocalSlot::Immediate { val: Some(Val::Scalar(ScalarVal::new(w, s, 0))) };
        run_v2(lbl, &mut st, &idx_p, Err((UNSUP, "does not hold usize")));
    }

    let c_s =
        vec![asgp(1, vec![DRF, cidx(1)], uo(cu(T_U8, 77))), asg(0, uo(cp(1, vec![DRF, cidx(1)])))];
    let cidx_p = p2(1, &[T_U8, ref_t(a4)], c_s);
    let mut st = init_v2(&[pv(Some(1), 0)], &[T_U8, ptr_t(T_U8)], &cm);
    run_v2("cidx_ok", &mut st, &cidx_p, Ok(Val::u8(77)));

    let pair16_s = Ty::Struct(StructTy {
        layout: StructLayout { id: 2, size: 4, align_log2: 1, field_offsets: vec![0, 2] },
        fields: vec![T_U16, Ty::Bool],
    });
    let mk_f = |ft: Ty| {
        let s = vec![
            asg(2, rf(1)),
            asgp(2, vec![DRF, fld(0, ft)], uo(cu(T_U16, 42))),
            asg(0, uo(cp(2, vec![DRF, fld(0, T_U16)]))),
        ];
        p2(1, &[T_U16, pair16_s.clone(), ref_t(pair16_s.clone())], s)
    };
    let sd_f = [T_U16, pair16_s.clone(), ptr_t(T_U8)];
    let init_p16 = || Val::Tuple(vec![Val::u16(3), Val::Bool(false)]);
    run_v2(
        "step_proj_f_ok",
        &mut init_v2(&[init_p16()], &sd_f, &CallerMemory::default()),
        &mk_f(T_U16),
        Ok(Val::u16(42)),
    );
    let mut st = init_v2(&[init_p16()], &sd_f, &CallerMemory::default());
    run_v2("step_proj_f_bad", &mut st, &mk_f(T_U8), Err((UNSUP, "no Profile v2 static type")));
}

#[test]
fn write_place_dest_v2_deref_projected_edges() {
    let em = CallerMemory::default();
    let uc = Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized };
    let p_zst =
        p2(1, &[Ty::Unit, ptr_t(arr_t(Ty::Unit, 2))], vec![asgp(1, vec![DRF, cidx(0)], uo(uc))]);
    let sd_z = [Ty::Unit, ptr_t(Ty::Unit)];
    let mut st = init_v2(&[pv(None, 0)], &sd_z, &em);
    run_v2("zst_null", &mut st, &p_zst, Err((ub(UbClass::ZstNullRawPtrDeref), "null")));
    run_v2("zst_np_ok", &mut init_v2(&[pv(None, 2)], &sd_z, &em), &p_zst, Ok(Val::Unit));

    let s_arr = vec![asgp(1, vec![DRF, cidx(0)], uo(cu(T_U8, 5))), asg(0, uo(cu(T_U8, 5)))];
    let p_arr = p2(1, &[T_U8, ptr_t(arr_t(T_U8, 2))], s_arr);
    let (sd_a, cm_2b) = ([T_U8, ptr_t(T_U8)], cm_alloc(1, 0, 2));
    for (lbl, ptr, cm, want) in [
        ("nz_null", pv(None, 0), &em, Err((ub(UbClass::NullOrNoProvPtrAccess), "null"))),
        ("nz_np", pv(None, 0x1000), &em, Err((ub(UbClass::NullOrNoProvPtrAccess), "provenance"))),
        ("alloc_ib", pv(Some(1), 0), &cm_2b, Ok(Val::u8(5))),
        ("oob", pv(Some(1), 1), &cm_2b, Err((ub(UbClass::OutOfBoundsMemoryAccess), "bounds"))),
    ] {
        run_v2(lbl, &mut init_v2(&[ptr], &sd_a, cm), &p_arr, want);
    }

    let mk_ld = |dead: bool| {
        let mut s =
            vec![Statement::StorageLive { local: 1 }, asg(1, add_ovf(U16_I, 1, 2)), asg(2, ao(1))];
        if dead {
            s.push(Statement::StorageDead { local: 1 });
        }
        s.extend([asgp(2, vec![DRF, fld(0, T_U16)], uo(cu(T_U16, 9))), asg(0, uo(cu(T_U16, 9)))]);
        p2(0, &[T_U16, T_OP16, ptr_t(T_OP16)], s)
    };
    let (sd_ld, st_ld) = (
        [T_U16, T_OP16, ptr_t(T_U8)],
        vec![Statement::StorageLive { local: 1 }, Statement::StorageDead { local: 1 }],
    );
    let mut st = init_v2_with_stmts(&[], &sd_ld, st_ld.clone(), &em);
    run_v2("alloc_live", &mut st, &mk_ld(false), Ok(Val::u16(9)));
    let mut st = init_v2_with_stmts(&[], &sd_ld, st_ld, &em);
    run_v2(
        "dead",
        &mut st,
        &mk_ld(true),
        Err((ub(UbClass::DanglingOrUnknownAllocAccess), "dangl")),
    );

    let cm_al = cm_alloc(1, 1, 8);
    let s_al =
        vec![asgp(1, vec![DRF, fld(0, T_U16)], uo(cu(T_U16, 12))), asg(0, uo(cu(T_U16, 12)))];
    let (p_al, sd_al) = (p2(1, &[T_U16, ptr_t(T_OP16)], s_al), [T_U16, ptr_t(T_U8)]);
    run_v2("alloc_al", &mut init_v2(&[pv(Some(1), 0)], &sd_al, &cm_al), &p_al, Ok(Val::u16(12)));
    let mut st = init_v2(&[pv(Some(1), 1)], &sd_al, &cm_al);
    run_v2("misal", &mut st, &p_al, Err((ub(UbClass::MisalignedMemoryAccess), "misaligned")));
}

#[test]
fn copy_span_and_proj_path_v2_edges() {
    let (em, op8) =
        (CallerMemory::default(), Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false }));
    let setup_fa = |sec: Operand| {
        let seed_fa = [Ty::Unit, T_OP32, ptr_t(T_U8)];
        let mut st = init_v2(&[Val::Tuple(vec![Val::u32(1), Val::Bool(false)])], &seed_fa, &em);
        let pl = st.force_allocation(&p2(1, &seed_fa, vec![]), 1, &CFG2).expect("fa");
        st.frames[0].locals[2] =
            LocalSlot::Immediate { val: Some(pv(Some(pl.alloc_id), pl.offset + 4)) };
        let s = vec![asgp(2, vec![DRF], Rvalue::AggregateTuple { fields: vec![cu(T_U8, 1), sec] })];
        (st, p2(0, &[Ty::Unit, T_OP32, ptr_t(op8.clone())], s))
    };
    let (mut st_ok, p_ok) = setup_fa(cu(Ty::Bool, 1));
    run_v2("agg_no_alias", &mut st_ok, &p_ok, Ok(Val::Unit));
    let (mut st_bad, p_bad) = setup_fa(cp(1, vec![fld(1, Ty::Bool)]));
    run_v2("agg_alias", &mut st_bad, &p_bad, Err((UNSUP, "aliases a subsequent")));

    let arr2 = arr_t(T_U32, 2);
    let sd = [T_U32, T_U32, ptr_t(T_U8)];
    let init_arr = Val::Array(vec![Val::u32(7), Val::u32(8)]);
    let s_ro = vec![asg(2, rf(1)), asg(1, uo(cp(2, vec![DRF]))), asg(0, uo(cp(1, vec![])))];
    let p_ro = p2(0, &[arr2.clone(), arr2.clone(), ref_t(arr2.clone())], s_ro);
    let mut st_ro = init_v2(&[], &sd, &em);
    st_ro.frames[0].locals[1] = LocalSlot::Immediate { val: Some(init_arr.clone()) };
    run_v2("ref_ovlp", &mut st_ro, &p_ro, Err((ub(UbClass::OverlappingMemoryCopy), "overlap")));

    let s_po = vec![asg(2, ao(1)), asg(0, uo(cp(2, vec![DRF])))];
    let p_po = p2(0, &[arr2.clone(), arr2.clone(), ptr_t(arr2)], s_po);
    let mut st_po = init_v2(&[], &sd, &em);
    st_po.frames[0].locals[1] = LocalSlot::Immediate { val: Some(init_arr.clone()) };
    run_v2("ptr_non_overlap", &mut st_po, &p_po, Ok(init_arr));
}
