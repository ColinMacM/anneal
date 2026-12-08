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
    Block, Body, CallerMemory, CoreCallOp, EvalConfig, FaultKind, IntTy, IntWidth, MemoryState,
    Mutability, Operand, Outcome, PanicStrategy, Place, Program, ScalarVal, Scope, TargetEndian,
    TerminalOut, Terminator, Ty, UnwindAction, Val, eval_body_with_caller_mem, exec_core_call_op,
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
