// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Profile v2 `CoreCallOp` evaluation semantics
//! (`Trusted.MirSemantics.CoreContracts` and `Trusted.MirSemantics.Step`).

use anneal_mir_eval::{
    AdtEnumLayout, AdtEnumTy, AdtTagEncoding, AllocByte, Allocation, Block, Body, CallerMemory,
    CoreCallOp, CoreCallOutcome, EvalConfig, FaultKind, IntTy, IntWidth, MAX_HOST_ZST_ARRAY_ELEMS,
    MemoryState, Mutability, Operand, OrderingVal, Outcome, PanicStrategy, Place, Program, PtrVal,
    ScalarVal, Scope, Statement, StructLayout, StructTy, TargetEndian, TerminalOut, Terminator, Ty,
    UbClass, UnwindAction, Val, encode_val, eval_body_with_caller_mem, exec_core_call_op,
    exec_core_call_with_mem_outcome,
};

const LE: TargetEndian = TargetEndian::Little;
const U8: IntTy = IntTy { width: IntWidth::I8, signed: false };
const I8: IntTy = IntTy { width: IntWidth::I8, signed: true };
const U16: IntTy = IntTy { width: IntWidth::I16, signed: false };
const U32: IntTy = IntTy { width: IntWidth::I32, signed: false };
const I32: IntTy = IntTy { width: IntWidth::I32, signed: true };
const USIZE: IntTy = IntTy { width: IntWidth::Isize, signed: false };
const U128: IntTy = IntTy { width: IntWidth::I128, signed: false };
const I128: IntTy = IntTy { width: IntWidth::I128, signed: true };
const INVALID_SIG: &str = "invalid CoreCallOp arguments or signature";

fn opt(ty: Ty) -> Ty {
    Ty::Option { elem: Box::new(ty) }
}

fn eval_call(op: CoreCallOp, dst: Ty, args: &[(Ty, Val)]) -> Outcome {
    let ops = (1..=args.len() as u32)
        .map(|local| Operand::Copy { local, projection: Vec::new() })
        .collect();
    let mut local_tys = vec![dst];
    let mut vals = Vec::with_capacity(args.len());
    for (t, v) in args {
        local_tys.push(t.clone());
        vals.push(v.clone());
    }
    let blocks = vec![
        Block {
            statements: Vec::new(),
            terminator: Terminator::CoreCall {
                op,
                args: ops,
                dst: Place::local(0),
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            cleanup: false,
        },
        Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
    ];
    let body = Body {
        arg_count: args.len(),
        is_unsafe: false,
        local_tys,
        blocks,
        identity: "test::core_op".into(),
    };
    let prog = Program {
        scope: Scope::Crate,
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: false,
        overflow_checks: false,
    };
    let cfg = EvalConfig::profile_v2(LE);
    eval_body_with_caller_mem(&prog, 0, &vals, CallerMemory::default(), 32, &cfg).outcome
}

fn ok(op: CoreCallOp, dst: Ty, args: &[(Ty, Val)], want: Val) {
    match eval_call(op, dst, args) {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => assert_eq!(ret, want),
        other => panic!("expected Returned({want:?}), got {other:?}"),
    }
}

fn unsup(op: CoreCallOp, dst: Ty, args: &[(Ty, Val)]) {
    assert!(matches!(
        eval_call(op, dst, args),
        Outcome::Fault(f) if f.kind == FaultKind::Unsupported
    ));
}

#[test]
fn pure_num_multiple_div_ceil_next_pow2_and_traps() {
    let (tu8, ti8, tu128) = (Ty::Int(U8), Ty::Int(I8), Ty::Int(U128));
    let u8p = |a, b| [(tu8.clone(), Val::u8(a)), (tu8.clone(), Val::u8(b))];
    let u128p = |a, b| [(tu128.clone(), Val::u128(a)), (tu128.clone(), Val::u128(b))];

    for (l, r, w) in [(0, 0, true), (5, 0, false), (12, 4, true), (13, 4, false)] {
        ok(CoreCallOp::NumIsMultipleOf(U8), Ty::Bool, &u8p(l, r), Val::Bool(w));
    }
    unsup(
        CoreCallOp::NumIsMultipleOf(I8),
        Ty::Bool,
        &[(ti8.clone(), Val::i8(4)), (ti8, Val::i8(2))],
    );

    for (l, r, w) in [(0, 8, 0), (9, 8, 16), (255, 1, 255), (248, 8, 248)] {
        ok(CoreCallOp::NumNextMultipleOf(U8), tu8.clone(), &u8p(l, r), Val::u8(w));
    }
    for (l, r) in [(5, 0), (0, 0), (255, 2)] {
        unsup(CoreCallOp::NumNextMultipleOf(U8), tu8.clone(), &u8p(l, r));
    }
    unsup(CoreCallOp::NumNextMultipleOf(U128), tu128.clone(), &u128p(u128::MAX, 2));

    for (l, r, w) in [(0, 5, 0), (1, 5, 1), (10, 5, 2), (11, 5, 3)] {
        ok(CoreCallOp::NumDivCeil(U8), tu8.clone(), &u8p(l, r), Val::u8(w));
    }
    ok(CoreCallOp::NumDivCeil(U128), tu128.clone(), &u128p(u128::MAX, 2), Val::u128(1 << 127));
    unsup(CoreCallOp::NumDivCeil(U8), tu8.clone(), &u8p(5, 0));

    for (x, w) in [(0, 1), (1, 1), (2, 2), (3, 4), (128, 128)] {
        ok(
            CoreCallOp::NumNextPowerOfTwo(U8),
            tu8.clone(),
            &[(tu8.clone(), Val::u8(x))],
            Val::u8(w),
        );
    }
    unsup(CoreCallOp::NumNextPowerOfTwo(U8), tu8.clone(), &[(tu8, Val::u8(129))]);
    ok(
        CoreCallOp::NumNextPowerOfTwo(U128),
        tu128.clone(),
        &[(tu128.clone(), Val::u128(1 << 127))],
        Val::u128(1 << 127),
    );
    unsup(
        CoreCallOp::NumNextPowerOfTwo(U128),
        tu128.clone(),
        &[(tu128, Val::u128((1 << 127) + 1))],
    );
}

#[test]
fn pure_num_shifts_bit_counts_saturating_overflowing_and_cmp() {
    let (tu8, ti8, tu32, tu128, ti128) =
        (Ty::Int(U8), Ty::Int(I8), Ty::Int(U32), Ty::Int(U128), Ty::Int(I128));
    let some = |v| Val::OptionVal(Some(Box::new(v)));
    let pair = |v, b| Val::Tuple(vec![v, Val::Bool(b)]);

    for (ity, ty, l, amt, w) in [
        (I8, ti8.clone(), Val::i8(-1), 1, some(Val::i8(-2))),
        (I8, ti8.clone(), Val::i8(1), 8, Val::OptionVal(None)),
        (U128, tu128.clone(), Val::u128(1), 127, some(Val::u128(1 << 127))),
        (U128, tu128.clone(), Val::u128(1), 128, Val::OptionVal(None)),
    ] {
        let a = [(ty.clone(), l), (tu32.clone(), Val::u32(amt))];
        ok(CoreCallOp::NumCheckedShl(ity), opt(ty), &a, w);
    }
    unsup(
        CoreCallOp::NumCheckedShl(U8),
        opt(tu8.clone()),
        &[(tu8.clone(), Val::u8(1)), (Ty::Int(I32), Val::i32(1))],
    );

    for (op, ty, l, amt, w) in [
        (CoreCallOp::NumWrappingShl(U8), tu8.clone(), Val::u8(1), 9, Val::u8(2)),
        (CoreCallOp::NumWrappingShr(I8), ti8.clone(), Val::i8(-8), 9, Val::i8(-4)),
        (CoreCallOp::NumWrappingShr(U8), tu8.clone(), Val::u8(0x80), 7, Val::u8(1)),
    ] {
        let a = [(ty.clone(), l), (tu32.clone(), Val::u32(amt))];
        ok(op, ty, &a, w);
    }

    for (ity, ty, l, r, w) in [
        (U8, tu8.clone(), Val::u8(250), Val::u8(20), Val::u8(255)),
        (I8, ti8.clone(), Val::i8(120), Val::i8(20), Val::i8(127)),
        (I8, ti8.clone(), Val::i8(-120), Val::i8(-20), Val::i8(-128)),
        (U128, tu128.clone(), Val::u128(u128::MAX), Val::u128(1), Val::u128(u128::MAX)),
        (I128, ti128.clone(), Val::i128(i128::MAX), Val::i128(1), Val::i128(i128::MAX)),
        (I128, ti128.clone(), Val::i128(i128::MIN), Val::i128(-1), Val::i128(i128::MIN)),
    ] {
        let a = [(ty.clone(), l), (ty.clone(), r)];
        ok(CoreCallOp::NumSaturatingAdd(ity), ty, &a, w);
    }

    for (ity, ty, v, lz, ones, tz) in [
        (U8, tu8.clone(), Val::u8(0), 8, 0, 8),
        (U8, tu8.clone(), Val::u8(0x80), 0, 1, 7),
        (I8, ti8.clone(), Val::i8(-1), 0, 8, 0),
        (U128, tu128.clone(), Val::u128(0), 128, 0, 128),
        (U128, tu128.clone(), Val::u128(1 << 127), 0, 1, 127),
    ] {
        let a = [(ty, v)];
        ok(CoreCallOp::NumLeadingZeros(ity), tu32.clone(), &a, Val::u32(lz));
        ok(CoreCallOp::NumCountOnes(ity), tu32.clone(), &a, Val::u32(ones));
        ok(CoreCallOp::NumTrailingZeros(ity), tu32.clone(), &a, Val::u32(tz));
    }

    // overflowing_{add,sub,mul} with OverflowPair and Tuple([Int, Bool]) dst
    let tup_u8 = Ty::Tuple { fields: vec![tu8.clone(), Ty::Bool] };
    for (op, dst, ty, l, r, w) in [
        (
            CoreCallOp::NumOverflowingAdd(U8),
            Ty::OverflowPair(U8),
            tu8.clone(),
            Val::u8(255),
            Val::u8(1),
            pair(Val::u8(0), true),
        ),
        (
            CoreCallOp::NumOverflowingSub(U8),
            tup_u8,
            tu8.clone(),
            Val::u8(0),
            Val::u8(1),
            pair(Val::u8(255), true),
        ),
        (
            CoreCallOp::NumOverflowingMul(I8),
            Ty::OverflowPair(I8),
            ti8.clone(),
            Val::i8(i8::MIN),
            Val::i8(-1),
            pair(Val::i8(i8::MIN), true),
        ),
        (
            CoreCallOp::NumOverflowingMul(I128),
            Ty::OverflowPair(I128),
            ti128,
            Val::i128(i128::MAX),
            Val::i128(2),
            pair(Val::i128(-2), true),
        ),
    ] {
        ok(op, dst, &[(ty.clone(), l), (ty, r)], w);
    }

    let cmp_a = [(ti8.clone(), Val::i8(-5)), (ti8.clone(), Val::i8(3))];
    ok(CoreCallOp::CmpMin(I8), ti8.clone(), &cmp_a, Val::i8(-5));
    ok(CoreCallOp::CmpMax(I8), ti8, &cmp_a, Val::i8(3));
    // Distinct untruncated bits verify min returns arg 0 and max returns arg 1
    // when both operands decode to the same value.
    let mem = MemoryState::empty();
    let a = Val::Scalar(ScalarVal::from_raw_untruncated(IntWidth::I8, false, 0x0007));
    let b = Val::Scalar(ScalarVal::from_raw_untruncated(IntWidth::I8, false, 0x0107));
    let tie = [(tu8.clone(), a.clone()), (tu8.clone(), b.clone())];
    assert_eq!(exec_core_call_op(&mem, &CoreCallOp::CmpMin(U8), &tie, &tu8, LE).unwrap(), a);
    assert_eq!(exec_core_call_op(&mem, &CoreCallOp::CmpMax(U8), &tie, &tu8, LE).unwrap(), b);
}

#[test]
fn mem_size_of_default_val_and_le_byte_conversions() {
    let tusize = Ty::Int(USIZE);
    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Int(U8)) };
    let ref_sl = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(Ty::Int(U8)) }),
    };

    for (ty, w) in [
        (Ty::Unit, 0u64),
        (Ty::Bool, 1),
        (Ty::Int(I32), 4),
        (Ty::Int(USIZE), 8),
        (Ty::Int(U128), 16),
        (ref_u8, 8),
        (ref_sl, 16),
    ] {
        ok(CoreCallOp::MemSizeOf { ty }, tusize.clone(), &[], Val::usize_val(w));
    }
    for bad in [
        Ty::Str,
        Ty::Slice { elem: Box::new(Ty::Int(U8)) },
        Ty::Tuple { fields: vec![Ty::Int(U8), Ty::Int(U8)] },
    ] {
        unsup(CoreCallOp::MemSizeOf { ty: bad }, tusize.clone(), &[]);
    }
    unsup(CoreCallOp::MemSizeOf { ty: Ty::Int(U8) }, Ty::Bool, &[]);

    ok(CoreCallOp::DefaultVal { ty: Ty::Bool }, Ty::Bool, &[], Val::Bool(false));
    ok(CoreCallOp::DefaultVal { ty: Ty::Int(I32) }, Ty::Int(I32), &[], Val::i32(0));
    unsup(CoreCallOp::DefaultVal { ty: Ty::Char }, Ty::Char, &[]);

    let mem = MemoryState::empty();
    let arr_ty = |n: u64| Ty::Array { elem: Box::new(Ty::Int(U8)), len: n };
    for (ity, val, bytes) in [
        (U8, Val::u8(0xAB), vec![0xAB]),
        (I8, Val::i8(-1), vec![0xFF]),
        (U16, Val::u16(0x1234), vec![0x34, 0x12]),
        (I32, Val::i32(-2), vec![0xFE, 0xFF, 0xFF, 0xFF]),
        (
            U128,
            Val::u128(0x0102_0304_0506_0708_090A_0B0C_0D0E_0F10),
            vec![
                0x10, 0x0F, 0x0E, 0x0D, 0x0C, 0x0B, 0x0A, 0x09, 0x08, 0x07, 0x06, 0x05, 0x04, 0x03,
                0x02, 0x01,
            ],
        ),
    ] {
        let a_ty = arr_ty(bytes.len() as u64);
        let want = Val::Array(bytes.into_iter().map(Val::u8).collect());
        let to_op = CoreCallOp::IntToLeBytes { int_ty: ity };
        let enc =
            exec_core_call_op(&mem, &to_op, &[(Ty::Int(ity), val.clone())], &a_ty, LE).unwrap();
        assert_eq!(enc, want);
        let from_op = CoreCallOp::IntFromLeBytes { int_ty: ity };
        let dec = exec_core_call_op(&mem, &from_op, &[(a_ty, enc)], &Ty::Int(ity), LE).unwrap();
        assert_eq!(dec, val);
    }

    // Mismatched signatures and non-wf inputs preserve the canonical reason.
    let bad_wf = Val::Scalar(ScalarVal::from_raw_untruncated(IntWidth::I8, false, 0x100));
    for (op, arg, dst) in [
        (CoreCallOp::IntToLeBytes { int_ty: U8 }, (Ty::Int(U8), Val::u8(7)), Ty::Bool),
        (CoreCallOp::IntToLeBytes { int_ty: U8 }, (Ty::Int(U8), bad_wf), arr_ty(1)),
        (
            CoreCallOp::IntFromLeBytes { int_ty: U16 },
            (arr_ty(1), Val::Array(vec![Val::u8(1)])),
            Ty::Int(U16),
        ),
        (
            CoreCallOp::IntFromLeBytes { int_ty: U8 },
            (arr_ty(1), Val::Array(vec![Val::i8(-1)])),
            Ty::Int(U8),
        ),
    ] {
        let err = exec_core_call_op(&mem, &op, &[arg], &dst, LE).unwrap_err();
        assert_eq!(err.kind, FaultKind::Unsupported);
        assert_eq!(err.reason, INVALID_SIG);
    }

    // Mutating and panicking ops must fail closed as Unsupported in pure
    // `exec_core_call_op`.
    let raw_mut_u8 = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Int(U8)) };
    let p0 = Val::Ptr(anneal_mir_eval::PtrVal {
        alloc_id: None,
        offset_bytes: 0,
        width: IntWidth::Isize,
    });
    for (op, args, dst) in [
        (
            CoreCallOp::PtrWriteUnaligned { ty: Ty::Int(U8) },
            vec![(raw_mut_u8, p0), (Ty::Int(U8), Val::u8(1))],
            Ty::Unit,
        ),
        (
            CoreCallOp::OptionUnwrap { inner: Ty::Int(U8) },
            vec![(opt(Ty::Int(U8)), Val::OptionVal(None))],
            Ty::Int(U8),
        ),
    ] {
        assert_eq!(
            exec_core_call_op(&mem, &op, &args, &dst, LE).unwrap_err().kind,
            FaultKind::Unsupported
        );
    }
}

fn rty(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}
fn sl_ty(e: Ty) -> Ty {
    Ty::Slice { elem: Box::new(e) }
}
fn pv(id: Option<u64>, off: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id: id, offset_bytes: off, width: IntWidth::Isize })
}
fn spv(id: u64, off: u64, len: u64) -> Val {
    Val::slice_ptr(PtrVal { alloc_id: Some(id), offset_bytes: off, width: IntWidth::Isize }, len)
}
fn alloc(id: u64, al: u32, m: Mutability, bytes: Vec<AllocByte>) -> Allocation {
    Allocation { alloc_id: id, align_log2: al, mutability: m, bytes, live: true }
}
fn init_b(bs: &[u8]) -> Vec<AllocByte> {
    bs.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect()
}
fn adt2(id: u32, size: usize, v0: Vec<Ty>, v1: Vec<Ty>) -> Ty {
    let mk = |vid, offs: &[usize], fields| {
        let layout = StructLayout { id: vid, size, align_log2: 0, field_offsets: offs.to_vec() };
        Ty::Struct(StructTy { layout, fields })
    };
    let o0: &[usize] = if v0.is_empty() { &[] } else { &[0] };
    let o1: &[usize] = if size > 0 { &[1] } else { &[0] };
    let layout = AdtEnumLayout {
        id,
        size,
        align_log2: 0,
        tag_offset: 0,
        tag: U8,
        discr: U8,
        encoding: AdtTagEncoding::Direct,
        tag_valid_start: 0,
        tag_valid_end: 1,
        discriminants: vec![0, 1],
    };
    let variants = vec![mk(id + 1, o0, v0), mk(id + 2, o1, v1)];
    Ty::AdtEnum(Box::new(AdtEnumTy { layout, local: true, variants }))
}
fn av(variant: usize, fs: Vec<Val>) -> Val {
    Val::AdtVal { variant, payload: Box::new(Val::Tuple(fs)) }
}
fn call(m: &MemoryState, op: CoreCallOp, args: &[(Ty, Val)], dst: &Ty) -> CoreCallOutcome {
    exec_core_call_with_mem_outcome(m, &op, args, dst, LE)
}
fn ck_ok(m: &MemoryState, op: CoreCallOp, args: &[(Ty, Val)], dst: &Ty, want: Val) {
    assert_eq!(call(m, op, args, dst), CoreCallOutcome::Ok(want, m.clone()));
}
fn ck_err(m: &MemoryState, op: CoreCallOp, args: &[(Ty, Val)], dst: &Ty, kind: FaultKind) {
    assert!(matches!(call(m, op, args, dst), CoreCallOutcome::Fault(f) if f.kind == kind));
}
fn run_body(body: Body, vals: &[Val], cm: CallerMemory, panic: PanicStrategy, h: bool) -> Outcome {
    let prog = Program {
        scope: Scope::Crate,
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        panic,
        has_local_panic_handler: h,
        overflow_checks: false,
    };
    eval_body_with_caller_mem(&prog, 0, vals, cm, 32, &EvalConfig::profile_v2(LE)).outcome
}
fn eval_m3b(
    op: CoreCallOp,
    dst: Ty,
    args: &[(Ty, Val)],
    cm: CallerMemory,
    (panic, h, unwind): (PanicStrategy, bool, UnwindAction),
) -> Outcome {
    let ops = (1..=args.len() as u32)
        .map(|local| Operand::Copy { local, projection: Vec::new() })
        .collect();
    let mut local_tys = vec![dst];
    let vals: Vec<Val> = args
        .iter()
        .map(|(t, v)| {
            local_tys.push(t.clone());
            v.clone()
        })
        .collect();
    let term =
        Terminator::CoreCall { op, args: ops, dst: Place::local(0), target: Some(1), unwind };
    let blocks = vec![
        Block { statements: Vec::new(), terminator: term, cleanup: false },
        Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
    ];
    let body =
        Body { arg_count: args.len(), is_unsafe: false, local_tys, blocks, identity: "t".into() };
    run_body(body, &vals, cm, panic, h)
}

#[test]
fn core_call_panic_outcome_abort_vs_unwind_and_dead_dst() {
    use CoreCallOp as Op;
    let (sh, tu8, tu) = (Mutability::Shared, Ty::Int(U8), Ty::Int(USIZE));
    let cm = CallerMemory { allocations: vec![alloc(2, 0, sh, init_b(&[10, 20]))] };
    let (sr, sv) = (rty(sh, sl_ty(tu8.clone())), spv(2, 0, 2));
    let sp_dst = Ty::Tuple { fields: vec![sr.clone(), sr.clone()] };
    let rf = Ty::RangeFrom { elem: Box::new(tu.clone()) };
    let a_opt = [(opt(tu8.clone()), Val::OptionVal(None))];
    let a_rf = [(sr.clone(), sv.clone()), (rf, Val::range_from(3))];
    let a_sp = [(sr.clone(), sv), (tu, Val::usize_val(5))];
    let cases = [
        (Op::OptionUnwrap { inner: tu8.clone() }, tu8.clone(), a_opt.as_slice()),
        (Op::SliceIndexRangeFrom { mutability: sh, elem: tu8.clone() }, sr, a_rf.as_slice()),
        (Op::SliceSplitAt { mutability: sh, elem: tu8.clone() }, sp_dst, a_sp.as_slice()),
    ];
    for (op, dst, args) in cases {
        for cfg in [
            (PanicStrategy::Abort, false, UnwindAction::Continue),
            (PanicStrategy::Unwind, false, UnwindAction::Terminate),
        ] {
            let res = eval_m3b(op.clone(), dst.clone(), args, cm.clone(), cfg);
            assert!(matches!(res, Outcome::Aborted { .. }));
        }
        let unw = (PanicStrategy::Unwind, false, UnwindAction::Continue);
        let unw_res = eval_m3b(op.clone(), dst.clone(), args, cm.clone(), unw);
        assert!(matches!(unw_res, Outcome::Returned(TerminalOut::Unwound { .. })));
        let unreach = (PanicStrategy::Unwind, false, UnwindAction::Unreachable);
        let unreach_res = eval_m3b(op.clone(), dst.clone(), args, cm.clone(), unreach);
        assert!(matches!(unreach_res, Outcome::Fault(f) if f.kind == FaultKind::Undefined));
        for cfg in [
            (PanicStrategy::Abort, true, UnwindAction::Continue),
            (PanicStrategy::Unwind, true, UnwindAction::Continue),
            (PanicStrategy::Abort, false, UnwindAction::Cleanup { block: 1 }),
            (PanicStrategy::Unwind, false, UnwindAction::Cleanup { block: 1 }),
        ] {
            let o = eval_m3b(op.clone(), dst.clone(), args, cm.clone(), cfg);
            assert!(matches!(o, Outcome::Fault(f) if f.kind == FaultKind::Unsupported));
        }
    }
    // Storage-dead destination local _2 faults Undefined before panicking.
    let term = Terminator::CoreCall {
        op: Op::OptionUnwrap { inner: tu8.clone() },
        args: vec![Operand::Copy { local: 1, projection: Vec::new() }],
        dst: Place::local(2),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    let st = vec![Statement::StorageDead { local: 2 }];
    let b0 = Block { statements: st, terminator: term, cleanup: false };
    let b1 = Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false };
    let tys = vec![Ty::Unit, opt(tu8.clone()), tu8];
    let body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: tys,
        blocks: vec![b0, b1],
        identity: "d".into(),
    };
    let none = [Val::OptionVal(None)];
    let o = run_body(body, &none, CallerMemory::default(), PanicStrategy::Abort, false);
    let cls = Some(UbClass::DeadLocalAccess);
    assert!(matches!(o, Outcome::Fault(f) if f.kind == FaultKind::Undefined && f.ub_class == cls));
}

#[test]
fn mem_replace_scalar_clone_option_and_try_ops() {
    use CoreCallOp as Op;
    let (sh, mt, tu8, tu32) = (Mutability::Shared, Mutability::Mut, Ty::Int(U8), Ty::Int(U32));
    let (ud, un, tb, tu) = (FaultKind::Undefined, FaultKind::Unsupported, Ty::Bool, Ty::Unit);
    let mut dead = alloc(5, 2, mt, init_b(&[1, 0, 0, 0]));
    dead.live = false;
    let some7 = Val::OptionVal(Some(Box::new(Val::u8(7))));
    let opt_b = encode_val(LE, &opt(tu8.clone()), &some7, true).unwrap();
    let adt_o = adt2(9, 2, vec![], vec![tu8.clone()]);
    let adt_b = encode_val(LE, &adt_o, &av(1, vec![Val::u8(9)]), true).unwrap();
    let cm = CallerMemory {
        allocations: vec![
            alloc(2, 2, mt, init_b(&42u32.to_le_bytes())),
            alloc(3, 2, sh, init_b(&[1, 0, 0, 0])),
            alloc(4, 2, sh, init_b(&('Z' as u32).to_le_bytes())),
            dead,
            alloc(6, 0, mt, opt_b),
            alloc(7, 0, sh, adt_b),
        ],
    };
    let m = MemoryState::entry_memory_with_caller(&cm).unwrap();
    let unw = (PanicStrategy::Unwind, false, UnwindAction::Continue);

    // End-to-end ScalarClone and MemReplace (including write-back).
    let a_cl = [(rty(sh, tu32.clone()), pv(Some(2), 0))];
    let cl = eval_m3b(Op::ScalarClone { ty: tu32.clone() }, tu32.clone(), &a_cl, cm.clone(), unw);
    assert!(
        matches!(cl, Outcome::Returned(TerminalOut::Returned { ret, .. }) if ret == Val::u32(42))
    );
    let mr_a = [(rty(mt, tu32.clone()), pv(Some(2), 0)), (tu32.clone(), Val::u32(99))];
    let mr = eval_m3b(Op::MemReplace { ty: tu32.clone() }, tu32.clone(), &mr_a, cm, unw);
    let Outcome::Returned(TerminalOut::Returned { ret, caller_mem }) = mr else { panic!("mr") };
    assert_eq!(ret, Val::u32(42));
    assert_eq!(caller_mem.allocations[0].bytes, init_b(&99u32.to_le_bytes()));

    let c4 = [(rty(sh, Ty::Char), pv(Some(4), 0))];
    ck_ok(&m, Op::ScalarClone { ty: Ty::Char }, &c4, &Ty::Char, Val::Char('Z'));
    let (mr_u, mu) = (Op::MemReplace { ty: tu.clone() }, rty(mt, tu.clone()));
    for p in [pv(Some(3), 0), pv(None, 1)] {
        ck_ok(&m, mr_u.clone(), &[(mu.clone(), p), (tu.clone(), Val::Unit)], &tu, Val::Unit);
    }
    for p in [pv(None, 0), pv(Some(3), 100)] {
        ck_err(&m, mr_u.clone(), &[(mu.clone(), p), (tu.clone(), Val::Unit)], &tu, ud);
    }

    // Option::{is_some, is_none, take, unwrap} (Option + AdtEnum).
    let o6 = [(rty(mt, opt(tu8.clone())), pv(Some(6), 0))];
    let a7 = [(rty(sh, adt_o.clone()), pv(Some(7), 0))];
    ck_ok(&m, Op::OptionIsSome { inner: tu8.clone() }, &o6, &tb, Val::Bool(true));
    ck_ok(&m, Op::OptionIsNone { inner: tu8.clone() }, &a7, &tb, Val::Bool(false));
    let tk = call(&m, Op::OptionTake { inner: tu8.clone() }, &o6, &opt(tu8.clone()));
    let CoreCallOutcome::Ok(tk_v, m2) = tk else { panic!("take") };
    assert_eq!(tk_v, some7);
    ck_ok(&m2, Op::OptionIsNone { inner: tu8.clone() }, &o6, &tb, Val::Bool(true));

    // Try::branch & FromResidual on Result and Option (both layouts).
    let res_t = adt2(20, 0, vec![tu8.clone()], vec![tb.clone()]);
    let res_r = adt2(23, 0, vec![Ty::Never], vec![tb.clone()]);
    let cf_r = adt2(26, 0, vec![tu8.clone()], vec![res_r.clone()]);
    let opt_r = adt2(30, 0, vec![], vec![Ty::Never]);
    let cf_o = adt2(33, 0, vec![tu8.clone()], vec![opt_r.clone()]);
    let tb_r = Op::TryBranchResult { ok: tu8.clone(), err: tb.clone() };
    let fr_r = Op::FromResidualResult { ok: tu8.clone(), err: tb.clone() };
    let tb_o = Op::TryBranchOption { inner: tu8.clone() };
    let fr_o = Op::FromResidualOption { inner: tu8.clone() };
    let (ok5, et, ef) =
        (av(0, vec![Val::u8(5)]), av(1, vec![Val::Bool(true)]), av(1, vec![Val::Bool(false)]));
    let na = av(0, vec![]);
    let o_none = [(opt(tu8.clone()), Val::OptionVal(None))];
    let a_some9 = [(adt_o.clone(), av(1, vec![Val::u8(9)]))];
    ck_ok(&m, tb_r.clone(), &[(res_t.clone(), ok5.clone())], &cf_r, ok5);
    ck_ok(&m, tb_r, &[(res_t.clone(), et.clone())], &cf_r, av(1, vec![et]));
    ck_ok(&m, fr_r, &[(res_r.clone(), ef.clone())], &res_t, ef);
    ck_ok(&m, tb_o.clone(), &o_none, &cf_o, av(1, vec![na.clone()]));
    ck_ok(&m, tb_o, &a_some9, &cf_o, av(0, vec![Val::u8(9)]));
    ck_ok(
        &m,
        fr_o.clone(),
        &[(opt_r.clone(), na.clone())],
        &opt(tu8.clone()),
        Val::OptionVal(None),
    );
    ck_ok(&m, fr_o, &[(opt_r, na.clone())], &adt_o, na);

    // Negative controls: mutability, null/RO/dead, Vec Option, Try aliasing.
    let (ru8, vt) = (rty(sh, tu8.clone()), Ty::Vec { elem: Box::new(tu8.clone()) });
    let al_t = Ty::Tuple { fields: vec![rty(mt, tu8.clone()), rty(mt, tu8)] };
    let al_res = adt2(40, 0, vec![al_t.clone()], vec![tb.clone()]);
    let al_cf = adt2(43, 0, vec![al_t.clone()], vec![res_r]);
    let al_v = av(0, vec![Val::Tuple(vec![pv(Some(2), 0), pv(Some(2), 0)])]);
    let bad_cm = [(rty(mt, tu32.clone()), pv(Some(2), 0))];
    let bad_cn = [(rty(sh, tu32.clone()), pv(None, 4))];
    ck_err(&m, Op::ScalarClone { ty: tu32.clone() }, &bad_cm, &tu32, un);
    ck_err(&m, Op::ScalarClone { ty: tu32.clone() }, &bad_cn, &tu32, ud);
    for id in [3, 5] {
        let a = [(rty(mt, tu32.clone()), pv(Some(id), 0)), (tu32.clone(), Val::u32(1))];
        ck_err(&m, Op::MemReplace { ty: tu32.clone() }, &a, &tu32, ud);
    }
    let ov_a = [(rty(sh, opt(vt.clone())), pv(Some(6), 0))];
    ck_err(&m, Op::OptionIsSome { inner: vt }, &ov_a, &tb, un);
    let dang = [(opt(ru8.clone()), Val::OptionVal(Some(Box::new(pv(Some(5), 0)))))];
    ck_err(&m, Op::OptionUnwrap { inner: ru8.clone() }, &dang, &ru8, ud);
    ck_err(&m, Op::TryBranchResult { ok: al_t, err: tb }, &[(al_res, al_v)], &al_cf, ud);

    // `check_try` preserves host decode-limit `Unsupported` instead of
    // downgrading it to `Undefined`.
    let big_box = Ty::Box {
        pointee: Box::new(Ty::Array {
            elem: Box::new(Ty::Unit),
            len: MAX_HOST_ZST_ARRAY_ELEMS + 1,
        }),
    };
    let big_cf = adt2(46, 0, vec![big_box.clone()], vec![adt2(49, 0, vec![], vec![Ty::Never])]);
    let big_v = Val::OptionVal(Some(Box::new(Val::BoxPtr {
        ptr: PtrVal { alloc_id: None, offset_bytes: 1, width: IntWidth::Isize },
        len: None,
    })));
    ck_err(
        &m,
        Op::TryBranchOption { inner: big_box.clone() },
        &[(opt(big_box), big_v)],
        &big_cf,
        un,
    );
}

#[test]
fn slice_ops_array_eq_partial_eq_ne_ref_int_and_unit_eq() {
    use CoreCallOp as Op;
    let (sh, mt, tu8, tu16) = (Mutability::Shared, Mutability::Mut, Ty::Int(U8), Ty::Int(U16));
    let (tu32, tb, ud, un) = (Ty::Int(U32), Ty::Bool, FaultKind::Undefined, FaultKind::Unsupported);
    let mut dead = alloc(9, 2, sh, init_b(&[1, 0, 0, 0]));
    dead.live = false;
    let ep = |id| encode_val(LE, &rty(sh, tu32.clone()), &pv(Some(id), 0), true).unwrap();
    let m = MemoryState::new(
        20,
        vec![
            alloc(1, 1, sh, init_b(&[1, 0, 2, 0, 3, 0, 4, 0])),
            alloc(2, 2, sh, init_b(&7u32.to_le_bytes())),
            alloc(3, 2, sh, init_b(&8u32.to_le_bytes())),
            alloc(4, 3, sh, ep(2)),
            alloc(5, 3, sh, ep(3)),
            alloc(6, 3, sh, ep(9)),
            alloc(7, 0, sh, init_b(&[10, 20])),
            alloc(8, 0, sh, init_b(&[10, 21])),
            alloc(10, 0, sh, init_b(&[OrderingVal::Less.tag_bits() as u8])),
            alloc(11, 0, sh, init_b(&[0, 1])),
            alloc(12, 0, sh, init_b(&[0, 2])),
            dead,
        ],
    );
    let (s8_s, s16_s) = (rty(sh, sl_ty(tu8.clone())), rty(sh, sl_ty(tu16.clone())));
    let (s16_m, r16) = (rty(mt, sl_ty(tu16.clone())), rty(sh, tu16.clone()));
    let sb_s = rty(sh, sl_ty(tb.clone()));
    let r_ty = Ty::Range { elem: Box::new(Ty::Int(USIZE)) };
    let rt_ty = Ty::RangeTo { elem: Box::new(Ty::Int(USIZE)) };
    let rf_ty = Ty::RangeFrom { elem: Box::new(Ty::Int(USIZE)) };
    let (sl, r13) = ((s16_s.clone(), spv(1, 0, 4)), (r_ty.clone(), Val::range(1, 3)));
    let (r12, rt2) = ((r_ty.clone(), Val::range(1, 2)), (rt_ty, Val::range_to(2)));
    let rf1 = (rf_ty, Val::range_from(1));
    let u_arg = |n| (Ty::Int(USIZE), Val::usize_val(n));
    let sp_s = Ty::Tuple { fields: vec![s16_s.clone(), s16_s.clone()] };
    let sp_m = Ty::Tuple { fields: vec![s16_m.clone(), s16_m.clone()] };
    let arr2 = Ty::Array { elem: Box::new(tu8.clone()), len: 2 };
    let a7 = (rty(sh, arr2.clone()), pv(Some(7), 0));
    let a8 = (rty(sh, arr2.clone()), pv(Some(8), 0));
    let ra0 = (rty(sh, Ty::Array { elem: Box::new(tu8.clone()), len: 0 }), pv(None, 1));
    let arr_u3 = Ty::Array { elem: Box::new(Ty::Unit), len: 3 };
    let (rau3, rau3_null) =
        ((rty(sh, arr_u3.clone()), pv(None, 1)), (rty(sh, arr_u3), pv(None, 0)));
    let arr_u16_0 = Ty::Array { elem: Box::new(tu16.clone()), len: 0 };
    let (ra16_ok, ra16_bad) =
        ((rty(sh, arr_u16_0.clone()), pv(None, 2)), (rty(sh, arr_u16_0), pv(None, 1)));
    let ro = (rty(sh, Ty::Ordering), pv(Some(10), 0));
    let rr = rty(sh, rty(sh, tu32.clone()));
    let (r4, r5, r6) =
        ((rr.clone(), pv(Some(4), 0)), (rr.clone(), pv(Some(5), 0)), (rr, pv(Some(6), 0)));
    let ru = rty(sh, Ty::Unit);
    let (u1, u2, u0) = ((ru.clone(), pv(None, 1)), (ru.clone(), pv(Some(2), 0)), (ru, pv(None, 0)));

    // Slice len on non-integer `<[bool]>::len` plus unchecked RangeTo/RangeFrom
    // on `&[u16]` (verifying 2-byte stride), Range/RangeFrom indexing, and
    // split_at (including boundary `mid == len` and `mid > len`).
    let usz = Ty::Int(USIZE);
    ck_ok(&m, Op::SliceLen, &[(sb_s.clone(), spv(11, 0, 2))], &usz, Val::usize_val(2));
    ck_err(&m, Op::SliceLen, &[(sb_s, spv(12, 0, 2))], &usz, ud);
    ck_err(&m, Op::SliceLen, &[(rty(sh, sl_ty(Ty::Unsupported)), spv(11, 0, 0))], &usz, un);
    ck_ok(&m, Op::SliceGetUncheckedRangeTo, &[sl.clone(), rt2.clone()], &s16_s, spv(1, 0, 2));
    ck_err(&m, Op::SliceGetUncheckedRangeTo, &[sl.clone(), rt2], &s16_m, ud);
    ck_ok(&m, Op::SliceGetUncheckedRangeFrom, &[sl.clone(), rf1.clone()], &s16_s, spv(1, 2, 3));
    ck_err(&m, Op::SliceGetUncheckedRangeFrom, &[sl.clone(), rf1.clone()], &s16_m, ud);
    ck_ok(&m, Op::SliceGetUncheckedRange, &[sl.clone(), r13.clone()], &s16_s, spv(1, 2, 2));
    ck_err(&m, Op::SliceGetUncheckedRange, &[sl.clone(), r13.clone()], &s16_m, ud);
    ck_ok(&m, Op::SliceGetUncheckedIndex, &[sl.clone(), u_arg(2)], &r16, pv(Some(1), 4));
    let oob = call(&m, Op::SliceGetUncheckedIndex, &[sl.clone(), u_arg(4)], &r16);
    let oob_cls = Some(UbClass::SliceGetUncheckedOutOfBounds);
    assert!(matches!(oob, CoreCallOutcome::Fault(f) if f.kind == ud && f.ub_class == oob_cls));
    let e_sl = [(s16_s.clone(), spv(1, 0, 0))];
    ck_ok(&m, Op::SliceIsEmpty { elem: tu16.clone() }, &e_sl, &tb, Val::Bool(true));
    let sir16 = Op::SliceIndexRange { mutability: sh, elem: tu16.clone() };
    ck_ok(&m, sir16.clone(), &[sl.clone(), r13], &s16_s, spv(1, 2, 2));
    let r31 = [(s16_s, spv(1, 0, 4)), (r_ty, Val::range(3, 1))];
    assert_eq!(call(&m, sir16, &r31, &rty(sh, sl_ty(tu16.clone()))), CoreCallOutcome::Panicked);
    let sir8 = Op::SliceIndexRange { mutability: sh, elem: tu8.clone() };
    let sirf8 = Op::SliceIndexRangeFrom { mutability: sh, elem: tu8.clone() };
    ck_ok(&m, sir8, &[a7.clone(), r12], &s8_s, spv(7, 1, 1));
    ck_ok(&m, sirf8, &[a7.clone(), rf1], &s8_s, spv(7, 1, 1));
    let sp_ok = Op::SliceSplitAt { mutability: sh, elem: tu16.clone() };
    let sp_w = Val::Tuple(vec![spv(1, 0, 1), spv(1, 2, 3)]);
    ck_ok(&m, sp_ok.clone(), &[sl.clone(), u_arg(1)], &sp_s, sp_w);
    let sp_end = Val::Tuple(vec![spv(1, 0, 4), spv(1, 8, 0)]);
    ck_ok(&m, sp_ok.clone(), &[sl.clone(), u_arg(4)], &sp_s, sp_end);
    assert_eq!(call(&m, sp_ok, &[sl.clone(), u_arg(5)], &sp_s), CoreCallOutcome::Panicked);
    ck_err(&m, Op::SliceSplitAt { mutability: mt, elem: tu16.clone() }, &[sl, u_arg(1)], &sp_m, ud);

    // ArrayEq, PartialEqNe (including provenance-free ZST paths),
    // RefIntPartialEq, UnitPartialEq, and deferred Vec signature check.
    let aeq2 = Op::ArrayEq { elem: tu8.clone(), len: 2 };
    ck_ok(&m, aeq2.clone(), &[a7.clone(), a7.clone()], &tb, Val::Bool(true));
    ck_ok(&m, aeq2, &[a7.clone(), a8.clone()], &tb, Val::Bool(false));
    ck_ok(&m, Op::ArrayEq { elem: tu8.clone(), len: 0 }, &[ra0.clone(), ra0], &tb, Val::Bool(true));
    let aeq_u3 = Op::ArrayEq { elem: Ty::Unit, len: 3 };
    ck_ok(&m, aeq_u3.clone(), &[rau3.clone(), rau3.clone()], &tb, Val::Bool(true));
    ck_err(&m, aeq_u3, &[rau3_null.clone(), rau3.clone()], &tb, ud);
    let aeq_u16_0 = Op::ArrayEq { elem: tu16, len: 0 };
    ck_ok(&m, aeq_u16_0.clone(), &[ra16_ok.clone(), ra16_ok.clone()], &tb, Val::Bool(true));
    ck_err(&m, aeq_u16_0, &[ra16_bad, ra16_ok], &tb, ud);
    let bad_arr =
        call(&m, Op::ArrayEq { elem: tu8.clone(), len: 3 }, &[a7.clone(), a7.clone()], &tb);
    assert!(
        matches!(bad_arr, CoreCallOutcome::Fault(f) if f.kind == un && f.reason == INVALID_SIG)
    );
    ck_ok(&m, Op::PartialEqNe { ty: arr2 }, &[a7, a8], &tb, Val::Bool(true));
    ck_ok(&m, Op::PartialEqNe { ty: Ty::Ordering }, &[ro.clone(), ro], &tb, Val::Bool(false));
    ck_ok(&m, Op::PartialEqNe { ty: Ty::Unit }, &[u1.clone(), u1.clone()], &tb, Val::Bool(false));
    ck_err(&m, Op::PartialEqNe { ty: Ty::Unit }, &[u0.clone(), u1.clone()], &tb, ud);
    let ne_u3 = Op::PartialEqNe { ty: Ty::Array { elem: Box::new(Ty::Unit), len: 3 } };
    ck_ok(&m, ne_u3.clone(), &[rau3.clone(), rau3], &tb, Val::Bool(false));
    ck_err(
        &m,
        ne_u3,
        &[rau3_null, (rty(sh, Ty::Array { elem: Box::new(Ty::Unit), len: 3 }), pv(None, 1))],
        &tb,
        ud,
    );
    let eq32 = Op::RefIntPartialEq { int_ty: U32, is_ne: false };
    let ne32 = Op::RefIntPartialEq { int_ty: U32, is_ne: true };
    ck_ok(&m, eq32.clone(), &[r4.clone(), r4.clone()], &tb, Val::Bool(true));
    ck_ok(&m, ne32, &[r4.clone(), r5], &tb, Val::Bool(true));
    ck_err(&m, eq32.clone(), &[r4.clone(), r6], &tb, ud);
    ck_err(&m, eq32, &[(rty(mt, rty(sh, tu32)), pv(Some(4), 0)), r4], &tb, un);
    ck_ok(&m, Op::UnitPartialEq { is_ne: false }, &[u1.clone(), u2], &tb, Val::Bool(true));
    ck_ok(&m, Op::UnitPartialEq { is_ne: true }, &[u1.clone(), u1.clone()], &tb, Val::Bool(false));
    ck_err(&m, Op::UnitPartialEq { is_ne: false }, &[u0, u1], &tb, ud);
    ck_err(&m, Op::VecNew { elem: tu8.clone() }, &[], &Ty::Vec { elem: Box::new(tu8) }, un);
}
