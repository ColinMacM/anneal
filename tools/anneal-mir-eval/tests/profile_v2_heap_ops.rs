// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Profile v2 heap `Box` contracts and
//! `CastKind::BoxAsRef` (`AllocContracts.lean` & `Step.lean`).

use anneal_mir_eval::{
    AllocByte, Allocation, Block, Body, CallerMemory, CastKind, ConstLit, CoreCallOp,
    CoreCallOutcome, EvalConfig, FaultKind, IntTy, IntWidth, MAX_HOST_ALLOC_BYTES,
    MAX_HOST_ZST_ARRAY_ELEMS, MemoryState, Mutability, Operand, Outcome, PanicStrategy, Place,
    ProbeConfig, Program, PtrVal, Rvalue, Scope, Statement, StructLayout, StructTy, TargetEndian,
    TerminalOut, Terminator, Ty, UnwindAction, Val, dangling_aligned, encode_val,
    eval_body_with_caller_mem, exec_core_call_with_mem_outcome, probe_body,
};

const LE: TargetEndian = TargetEndian::Little;
const U8: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U16: IntTy = IntTy { width: IntWidth::I16, signed: false };
const U32: IntTy = IntTy { width: IntWidth::I32, signed: false };
const SH: Mutability = Mutability::Shared;
const MT: Mutability = Mutability::Mut;

fn bx(t: Ty) -> Ty {
    Ty::Box { pointee: Box::new(t) }
}
fn sl(t: Ty) -> Ty {
    Ty::Slice { elem: Box::new(t) }
}
fn rty(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}
fn ptr(id: Option<u64>, off: u64) -> PtrVal {
    PtrVal { alloc_id: id, offset_bytes: off, width: IntWidth::Isize }
}
fn bxv(id: Option<u64>, len: Option<u64>) -> Val {
    Val::BoxPtr { ptr: ptr(id, 0), len }
}
fn init_b(bs: &[u8]) -> Vec<AllocByte> {
    bs.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect()
}
fn alloc(id: u64, al: u32, m: Mutability, bytes: Vec<AllocByte>) -> Allocation {
    Allocation { alloc_id: id, align_log2: al, mutability: m, bytes, live: true }
}
fn run_v2(ac: usize, tys: Vec<Ty>, blks: Vec<Block>, args: &[Val], cm: CallerMemory) -> Outcome {
    let body = Body {
        arg_count: ac,
        is_unsafe: false,
        local_tys: tys,
        blocks: blks,
        identity: "h".into(),
    };
    let prog = Program {
        scope: Scope::Crate,
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        overflow_checks: false,
    };
    eval_body_with_caller_mem(&prog, 0, args, cm, 64, &EvalConfig::profile_v2(LE)).outcome
}
fn ret_blk(statements: Vec<Statement>) -> Block {
    Block { statements, terminator: Terminator::Ret, cleanup: false }
}
fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn call(m: &MemoryState, op: CoreCallOp, args: &[(Ty, Val)], dst: &Ty) -> CoreCallOutcome {
    exec_core_call_with_mem_outcome(m, &op, args, dst, LE)
}
fn is_fault(o: &Outcome, k: FaultKind) -> bool {
    matches!(o, Outcome::Fault(f) if f.kind == k)
}
fn is_cc_fault(o: &CoreCallOutcome, k: FaultKind) -> bool {
    matches!(o, CoreCallOutcome::Fault(f) if f.kind == k)
}

#[test]
fn box_new_deref_clone_and_box_as_ref_vs_raw_ptr() {
    let (tu8, tu16, tu32) = (Ty::Int(U8), Ty::Int(U16), Ty::Int(U32));
    let (bu32, bunit, bsl) = (bx(tu32.clone()), bx(Ty::Unit), bx(sl(tu16.clone())));

    // Box::new(42u32) exposes its live heap buffer on return; ZST does not
    // allocate; oversized host allocations fail closed as Unsupported.
    let cc = Terminator::CoreCall {
        op: CoreCallOp::BoxNew { pointee: tu32.clone() },
        args: vec![Operand::Constant { ty: tu32.clone(), lit: ConstLit::Scalar { bits: 42 } }],
        dst: Place::local(0),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    let b0 = Block { statements: Vec::new(), terminator: cc, cleanup: false };
    let out =
        run_v2(0, vec![bu32.clone()], vec![b0, ret_blk(vec![])], &[], CallerMemory::default());
    let Outcome::Returned(TerminalOut::Returned {
        ret: Val::BoxPtr { ptr: bp, len: None },
        caller_mem,
    }) = out
    else {
        panic!("{out:?}")
    };
    assert_eq!(caller_mem.allocations.len(), 1);
    assert_eq!(caller_mem.allocations[0].alloc_id, bp.alloc_id.unwrap());
    assert_eq!(caller_mem.allocations[0].bytes, init_b(&42u32.to_le_bytes()));

    // Exactly `MAX_HOST_ALLOC_BYTES` succeeds; one byte above fails closed.
    let mut m_cap = MemoryState::entry_memory();
    assert!(m_cap.try_alloc_heap_buffer(MAX_HOST_ALLOC_BYTES, 0).is_ok());
    let cap_err = m_cap.try_alloc_heap_buffer(MAX_HOST_ALLOC_BYTES + 1, 0).unwrap_err();
    assert_eq!(cap_err.kind, FaultKind::Unsupported);

    let m0 = MemoryState::entry_memory();
    let CoreCallOutcome::Ok(zv, m1) =
        call(&m0, CoreCallOp::BoxNew { pointee: Ty::Unit }, &[(Ty::Unit, Val::Unit)], &bunit)
    else {
        panic!("zst box_new")
    };
    assert_eq!((zv, m1), (Val::BoxPtr { ptr: dangling_aligned(0), len: None }, m0));

    // BoxDeref / BoxDerefMut / BoxClone on thin Box<u32> and wide Box<[u16]>.
    let (bv, wv) = (bxv(Some(3), None), bxv(Some(4), Some(2)));
    let m = MemoryState::new(
        10,
        vec![
            alloc(2, 3, MT, encode_val(LE, &bu32, &bv, true).unwrap()),
            alloc(3, 2, MT, init_b(&99u32.to_le_bytes())),
            alloc(4, 1, MT, init_b(&[1, 0, 2, 0])),
            alloc(5, 3, MT, encode_val(LE, &bsl, &wv, true).unwrap()),
            alloc(6, 3, SH, encode_val(LE, &bu32, &bxv(Some(6), None), true).unwrap()),
            alloc(7, 3, SH, encode_val(LE, &bu32, &bxv(Some(3), None), true).unwrap()),
        ],
    );
    let rb = (rty(MT, bu32.clone()), Val::Ptr(ptr(Some(2), 0)));
    let rw = (rty(SH, bsl.clone()), Val::Ptr(ptr(Some(5), 0)));
    assert_eq!(
        call(&m, CoreCallOp::BoxDeref, std::slice::from_ref(&rb), &rty(SH, tu32.clone())),
        CoreCallOutcome::Ok(Val::Ptr(ptr(Some(3), 0)), m.clone())
    );
    assert_eq!(
        call(&m, CoreCallOp::BoxDerefMut, std::slice::from_ref(&rb), &rty(MT, tu32.clone())),
        CoreCallOutcome::Ok(Val::Ptr(ptr(Some(3), 0)), m.clone())
    );
    assert_eq!(
        call(&m, CoreCallOp::BoxDeref, std::slice::from_ref(&rw), &rty(SH, sl(tu16.clone()))),
        CoreCallOutcome::Ok(Val::slice_ptr(ptr(Some(4), 0), 2), m.clone())
    );
    let CoreCallOutcome::Ok(Val::BoxPtr { ptr: cp, len: Some(2) }, mc) =
        call(&m, CoreCallOp::BoxClone, &[rw], &bsl)
    else {
        panic!("box clone")
    };
    assert_ne!(cp.alloc_id, Some(4));
    assert_eq!(mc.find(cp.alloc_id.unwrap()).unwrap().bytes, init_b(&[1, 0, 2, 0]));

    // Negative controls: layout-mismatched Box<u32> buffer (8 B align 8 vs.
    // 4 B align 4) UB, shared BoxDerefMut Unsupported, and
    // Box<Box<u8>>::clone Unsupported.
    let bad_lay_ref = [(rty(SH, bu32.clone()), Val::Ptr(ptr(Some(6), 0)))];
    assert!(is_cc_fault(
        &call(&m, CoreCallOp::BoxDeref, &bad_lay_ref, &rty(SH, tu32.clone())),
        FaultKind::Undefined
    ));
    let ro_ref = [(rty(SH, bu32.clone()), Val::Ptr(ptr(Some(7), 0)))];
    assert!(is_cc_fault(
        &call(&m, CoreCallOp::BoxDerefMut, &ro_ref, &rty(MT, tu32.clone())),
        FaultKind::Unsupported
    ));
    let bb = bx(bx(tu8.clone()));
    let m_bb = MemoryState::new(
        10,
        vec![
            alloc(2, 3, MT, encode_val(LE, &bb, &bxv(Some(3), None), true).unwrap()),
            alloc(3, 3, MT, encode_val(LE, &bx(tu8), &bxv(Some(4), None), true).unwrap()),
            alloc(4, 0, MT, init_b(&[7])),
        ],
    );
    assert!(is_cc_fault(
        &call(
            &m_bb,
            CoreCallOp::BoxClone,
            &[(rty(SH, bb.clone()), Val::Ptr(ptr(Some(2), 0)))],
            &bb
        ),
        FaultKind::Unsupported
    ));

    // CastKind::BoxAsRef succeeds on Box<u32> -> &u32; BoxAsRawPtr stays
    // Unsupported.
    let cast = |k, ty| {
        assign(
            0,
            Rvalue::Cast {
                cast_kind: k,
                operand: Operand::Copy { local: 1, projection: vec![] },
                ty,
            },
        )
    };
    let cm = CallerMemory { allocations: vec![alloc(3, 2, MT, init_b(&77u32.to_le_bytes()))] };
    let as_ref = run_v2(
        1,
        vec![rty(SH, tu32.clone()), bu32.clone()],
        vec![ret_blk(vec![cast(CastKind::BoxAsRef, rty(SH, tu32.clone()))])],
        std::slice::from_ref(&bv),
        cm.clone(),
    );
    assert!(
        matches!(as_ref, Outcome::Returned(TerminalOut::Returned { ret, .. }) if ret == Val::Ptr(ptr(Some(3), 0)))
    );
    let raw_ty = Ty::RawPtr { mutability: SH, pointee: Box::new(tu32) };
    let as_raw = run_v2(
        1,
        vec![raw_ty.clone(), bu32],
        vec![ret_blk(vec![cast(CastKind::BoxAsRawPtr, raw_ty)])],
        &[bv],
        cm,
    );
    assert!(is_fault(&as_raw, FaultKind::Unsupported));
}

#[test]
fn box_new_host_cap_zst_entry_duplicate_buf_and_probe_bounds() {
    let tu8 = Ty::Int(U8);
    let st_huge = |id: u32, size: usize| {
        Ty::Struct(StructTy {
            layout: StructLayout { id, size, align_log2: 0, field_offsets: vec![0] },
            fields: vec![tu8.clone()],
        })
    };

    // `Box::new` with declared struct size above `MAX_HOST_ALLOC_BYTES` fails
    // closed as `Unsupported` before allocating an encode buffer.
    let v0 = Val::Tuple(vec![Val::u8(0)]);
    for (id, size) in [(90, 1usize << 60), (91, (MAX_HOST_ALLOC_BYTES as usize) * 2)] {
        let s = st_huge(id, size);
        let cc = Terminator::CoreCall {
            op: CoreCallOp::BoxNew { pointee: s.clone() },
            args: vec![Operand::Move { local: 1, projection: vec![] }],
            dst: Place::local(0),
            target: Some(1),
            unwind: UnwindAction::Continue,
        };
        let b0 = Block { statements: Vec::new(), terminator: cc, cleanup: false };
        let out = run_v2(
            1,
            vec![bx(s.clone()), s.clone()],
            vec![b0, ret_blk(vec![])],
            std::slice::from_ref(&v0),
            CallerMemory::default(),
        );
        assert!(is_fault(&out, FaultKind::Unsupported));
        let cc_out = call(
            &MemoryState::entry_memory(),
            CoreCallOp::BoxNew { pointee: s.clone() },
            &[(s.clone(), v0.clone())],
            &bx(s),
        );
        assert!(is_cc_fault(&cc_out, FaultKind::Unsupported));
    }

    // Entry `Box<[(); N]>` succeeds up to `MAX_HOST_ZST_ARRAY_ELEMS` and fails
    // closed as `Unsupported` (not `Undefined`) above the host bound.
    let arr = |len: u64| Ty::Array { elem: Box::new(Ty::Unit), len };
    let dang = [Val::BoxPtr { ptr: ptr(None, 1), len: None }];
    let ok_zst = run_v2(
        1,
        vec![Ty::Unit, bx(arr(MAX_HOST_ZST_ARRAY_ELEMS))],
        vec![ret_blk(vec![])],
        &dang,
        CallerMemory::default(),
    );
    assert!(matches!(ok_zst, Outcome::Returned(_)));
    let over_zst = run_v2(
        1,
        vec![Ty::Unit, bx(arr(1u64 << 22))],
        vec![ret_blk(vec![])],
        &dang,
        CallerMemory::default(),
    );
    assert!(is_fault(&over_zst, FaultKind::Unsupported));

    // A 1-byte struct wrapping `[(); 65_536]` fails closed as `Unsupported`
    // under entry `&[S]`, `Vec<S>`, and `Box<[S; 256]>` via the cumulative
    // host decode-node budget instead of amplifying into host memory.
    let wrap_s = Ty::Struct(StructTy {
        layout: StructLayout { id: 95, size: 1, align_log2: 0, field_offsets: vec![0, 1] },
        fields: vec![tu8.clone(), arr(MAX_HOST_ZST_ARRAY_ELEMS)],
    });
    let wrap_cm = CallerMemory { allocations: vec![alloc(20, 0, MT, init_b(&[0u8; 256]))] };
    let wrap_cases = [
        (rty(SH, sl(wrap_s.clone())), Val::SlicePtr { ptr: ptr(Some(20), 0), len: 256 }),
        (
            Ty::Vec { elem: Box::new(wrap_s.clone()) },
            Val::Vec { ptr: ptr(Some(20), 0), cap: 256, len: 256 },
        ),
        (
            bx(Ty::Array { elem: Box::new(wrap_s), len: 256 }),
            Val::BoxPtr { ptr: ptr(Some(20), 0), len: None },
        ),
    ];
    for (arg_ty, arg_val) in wrap_cases {
        let out =
            run_v2(1, vec![Ty::Unit, arg_ty], vec![ret_blk(vec![])], &[arg_val], wrap_cm.clone());
        assert!(is_fault(&out, FaultKind::Unsupported));
    }

    // Entry `&mut { Vec<u8>, Vec<u8> }` sharing one backing heap buffer faults
    // `Undefined` (`Bytes.lean:1452-1458`).
    let v8 = Ty::Vec { elem: Box::new(tu8.clone()) };
    let dup_s = Ty::Struct(StructTy {
        layout: StructLayout { id: 40, size: 48, align_log2: 3, field_offsets: vec![0, 24] },
        fields: vec![v8.clone(), v8],
    });
    let vh = Val::Vec { ptr: ptr(Some(21), 0), cap: 4, len: 4 };
    let bs = encode_val(LE, &dup_s, &Val::Tuple(vec![vh.clone(), vh]), true).unwrap();
    let cm = CallerMemory {
        allocations: vec![alloc(20, 3, MT, bs), alloc(21, 0, MT, init_b(&[1, 2, 3, 4]))],
    };
    let dup_out = run_v2(
        1,
        vec![Ty::Unit, rty(MT, dup_s)],
        vec![ret_blk(vec![])],
        &[Val::Ptr(ptr(Some(20), 0))],
        cm,
    );
    assert!(is_fault(&dup_out, FaultKind::Undefined));

    // Probing `*mut S` enforces `MAX_HOST_ALLOC_BYTES` cumulatively across
    // candidate pools and parameters: huge/8 MiB single or multi-arg shapes
    // fail closed cleanly, while one 3 MiB `*mut S` fits (12 MiB pool + 1
    // non-empty case) and two 3 MiB `*mut S` parameters fail closed.
    let probe_tys = |local_tys: Vec<Ty>, max_cases| {
        let body = Body {
            arg_count: local_tys.len() - 1,
            is_unsafe: false,
            local_tys,
            blocks: vec![ret_blk(vec![])],
            identity: "probe_cap".into(),
        };
        let prog = Program {
            scope: Scope::Crate,
            bodies: vec![body],
            entry_def_id: 0,
            pointer_width_bits: 64,
            mir_profile_version: 2,
            panic: PanicStrategy::Abort,
            has_local_panic_handler: false,
            overflow_checks: false,
        };
        probe_body(
            &prog,
            0,
            &ProbeConfig { max_cases, fuel: 8, seed: 1 },
            &EvalConfig::profile_v2(LE),
        )
    };
    let rp = |id, sz| Ty::RawPtr { mutability: MT, pointee: Box::new(st_huge(id, sz)) };
    let rp_8m = rp(93, (MAX_HOST_ALLOC_BYTES / 2) as usize);
    let rp_3m = rp(94, 3 * 1024 * 1024);
    assert!(probe_tys(vec![Ty::Unit, rp(92, 1usize << 60)], 4).unsupported_param_shape);
    assert!(probe_tys(vec![Ty::Unit, rp_8m.clone()], 16).unsupported_param_shape);
    assert!(probe_tys(vec![Ty::Unit, rp_8m.clone(), rp_8m], 16).unsupported_param_shape);
    let one_3m = probe_tys(vec![Ty::Unit, rp_3m.clone()], 16);
    assert!(!one_3m.unsupported_param_shape && one_3m.cases_run <= 4);
    assert!(probe_tys(vec![Ty::Unit, rp_3m.clone(), rp_3m], 16).unsupported_param_shape);
}
