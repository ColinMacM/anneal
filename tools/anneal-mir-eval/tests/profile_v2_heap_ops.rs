// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Profile v2 heap `Box`/`Vec` contracts,
//! `CastKind::BoxAsRef`, and `Terminator::Drop` (`AllocContracts.lean` &
//! `Step.lean`).

use anneal_mir_eval::{
    AdtEnumLayout, AdtEnumTy, AdtTagEncoding, AllocByte, Allocation, Block, Body, CallerMemory,
    CastKind, ConstLit, CoreCallOp, CoreCallOutcome, EvalConfig, FaultKind, ISIZE_MAX_BYTES, IntTy,
    IntWidth, MAX_HOST_ALLOC_BYTES, MAX_HOST_ZST_ARRAY_ELEMS, MemoryState, Mutability, Operand,
    Outcome, PanicStrategy, Place, ProbeConfig, Program, ProjectionElem, PtrVal, Rvalue, Scope,
    Statement, StructLayout, StructTy, TargetEndian, TerminalOut, Terminator, Ty, UnwindAction,
    Val, dangling_aligned, drop_glue_v2, encode_val, eval_body_with_caller_mem,
    exec_core_call_with_mem_outcome, is_drop_handle_ref_v2, load_indirect, probe_body,
    ty_needs_drop_v2,
};

const LE: TargetEndian = TargetEndian::Little;
const U8: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U16: IntTy = IntTy { width: IntWidth::I16, signed: false };
const U32: IntTy = IntTy { width: IntWidth::I32, signed: false };
const USIZE: IntTy = IntTy { width: IntWidth::Isize, signed: false };
const SH: Mutability = Mutability::Shared;
const MT: Mutability = Mutability::Mut;

fn bx(t: Ty) -> Ty {
    Ty::Box { pointee: Box::new(t) }
}
fn vc(t: Ty) -> Ty {
    Ty::Vec { elem: Box::new(t) }
}
fn sl(t: Ty) -> Ty {
    Ty::Slice { elem: Box::new(t) }
}
fn rty(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}
fn opt(t: Ty) -> Ty {
    Ty::Option { elem: Box::new(t) }
}
fn st(id: u32, size: usize, al: u32, offs: &[usize], fields: Vec<Ty>) -> Ty {
    Ty::Struct(StructTy {
        layout: StructLayout { id, size, align_log2: al, field_offsets: offs.to_vec() },
        fields,
    })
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
fn run_v2_with_panic(
    ac: usize,
    tys: Vec<Ty>,
    blks: Vec<Block>,
    args: &[Val],
    cm: CallerMemory,
    panic: PanicStrategy,
) -> Outcome {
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
        panic,
        has_local_panic_handler: false,
        overflow_checks: false,
    };
    eval_body_with_caller_mem(&prog, 0, args, cm, 64, &EvalConfig::profile_v2(LE)).outcome
}
fn run_v2(ac: usize, tys: Vec<Ty>, blks: Vec<Block>, args: &[Val], cm: CallerMemory) -> Outcome {
    run_v2_with_panic(ac, tys, blks, args, cm, PanicStrategy::Abort)
}
fn ret_blk(statements: Vec<Statement>) -> Block {
    Block { statements, terminator: Terminator::Ret, cleanup: false }
}
fn drop_blk(place: Place, target: u32) -> Block {
    let terminator = Terminator::Drop { place, target, unwind: UnwindAction::Continue };
    Block { statements: Vec::new(), terminator, cleanup: false }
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

#[test]
fn drop_terminator_glue_projected_places_rec_adt_and_uaf() {
    let (tu8, tu32) = (Ty::Int(U8), Ty::Int(U32));
    let bu32 = bx(tu32.clone());
    let bv = bxv(Some(3), None);
    assert!(ty_needs_drop_v2(&bu32) && !ty_needs_drop_v2(&tu32));
    assert!(
        is_drop_handle_ref_v2(&[rty(MT, bu32.clone())], 0)
            && !is_drop_handle_ref_v2(&[rty(SH, bu32.clone())], 0)
    );

    // Unprojected Drop retires Box buffer; reading a saved &u32 afterward
    // faults Undefined (UAF).
    let cm3 = CallerMemory { allocations: vec![alloc(3, 2, MT, init_b(&5u32.to_le_bytes()))] };
    let b0 = Block {
        statements: vec![assign(
            2,
            Rvalue::Cast {
                cast_kind: CastKind::BoxAsRef,
                operand: Operand::Copy { local: 1, projection: vec![] },
                ty: rty(SH, tu32.clone()),
            },
        )],
        terminator: Terminator::Drop {
            place: Place::local(1),
            target: 1,
            unwind: UnwindAction::Continue,
        },
        cleanup: false,
    };
    let b1 = ret_blk(vec![assign(
        0,
        Rvalue::Use {
            operand: Operand::Copy { local: 2, projection: vec![ProjectionElem::Deref] },
            with_retag: false,
        },
    )]);
    let uaf = run_v2(
        1,
        vec![tu32.clone(), bu32.clone(), rty(SH, tu32.clone())],
        vec![b0, b1],
        std::slice::from_ref(&bv),
        cm3.clone(),
    );
    assert!(is_fault(&uaf, FaultKind::Undefined));

    // Handle-ref Drop(*r) on &mut Box<u32> and &mut Vec<u8> retires buffers
    // and deinits handle slots.
    let cm_h = CallerMemory {
        allocations: vec![
            alloc(2, 3, MT, encode_val(LE, &bu32, &bv, true).unwrap()),
            alloc(3, 2, MT, init_b(&9u32.to_le_bytes())),
        ],
    };
    let dh = run_v2(
        1,
        vec![Ty::Unit, rty(MT, bu32.clone())],
        vec![
            drop_blk(Place { local: 1, projection: vec![ProjectionElem::Deref] }, 1),
            ret_blk(vec![]),
        ],
        &[Val::Ptr(ptr(Some(2), 0))],
        cm_h,
    );
    let Outcome::Returned(TerminalOut::Returned { caller_mem, .. }) = dh else { panic!("{dh:?}") };
    assert!(
        !caller_mem.allocations[1].live
            && caller_mem.allocations[0].bytes.iter().all(|b| matches!(b, AllocByte::Uninit))
    );
    let vty = vc(tu8.clone());
    let dv = run_v2(
        1,
        vec![Ty::Unit, rty(MT, vty.clone())],
        vec![
            drop_blk(Place { local: 1, projection: vec![ProjectionElem::Deref] }, 1),
            ret_blk(vec![]),
        ],
        &[Val::Ptr(ptr(Some(2), 0))],
        CallerMemory {
            allocations: vec![
                alloc(
                    2,
                    3,
                    MT,
                    encode_val(LE, &vty, &Val::Vec { ptr: ptr(Some(3), 0), cap: 2, len: 1 }, true)
                        .unwrap(),
                ),
                alloc(3, 0, MT, init_b(&[7, 0])),
            ],
        },
    );
    let Outcome::Returned(TerminalOut::Returned { caller_mem: cm_dv, .. }) = dv else {
        panic!("{dv:?}")
    };
    assert!(
        !cm_dv.allocations[1].live
            && cm_dv.allocations[0].bytes.iter().all(|b| matches!(b, AllocByte::Uninit))
    );

    // Projected drops: tuple field t.0, deref struct field (*r).0, Option
    // downcast, RecAdt, AdtEnum, and Index refusal.
    let f0 = ProjectionElem::Field { field_idx: 0, ty: bu32.clone() };
    let f1 = ProjectionElem::Field { field_idx: 1, ty: bu32.clone() };
    let cm34 = CallerMemory {
        allocations: vec![
            alloc(3, 2, MT, init_b(&1u32.to_le_bytes())),
            alloc(4, 2, MT, init_b(&2u32.to_le_bytes())),
        ],
    };
    let tup_drop = run_v2(
        1,
        vec![bu32.clone(), Ty::Tuple { fields: vec![bu32.clone(), bu32.clone()] }],
        vec![
            drop_blk(Place { local: 1, projection: vec![f0.clone()] }, 1),
            ret_blk(vec![assign(
                0,
                Rvalue::Use {
                    operand: Operand::Move { local: 1, projection: vec![f1] },
                    with_retag: false,
                },
            )]),
        ],
        &[Val::Tuple(vec![bv.clone(), bxv(Some(4), None)])],
        cm34.clone(),
    );
    let Outcome::Returned(TerminalOut::Returned { caller_mem: cm_td, .. }) = tup_drop else {
        panic!("{tup_drop:?}")
    };
    assert!(!cm_td.allocations[0].live && cm_td.allocations[1].live);

    let pair_s = st(20, 16, 3, &[0, 8], vec![bu32.clone(), tu32.clone()]);
    let cm_s = CallerMemory {
        allocations: vec![
            alloc(
                2,
                3,
                MT,
                encode_val(LE, &pair_s, &Val::Tuple(vec![bv.clone(), Val::u32(7)]), true).unwrap(),
            ),
            alloc(3, 2, MT, init_b(&5u32.to_le_bytes())),
        ],
    };
    let sd = run_v2(
        1,
        vec![Ty::Unit, rty(MT, pair_s.clone())],
        vec![
            drop_blk(Place { local: 1, projection: vec![ProjectionElem::Deref, f0.clone()] }, 1),
            ret_blk(vec![]),
        ],
        &[Val::Ptr(ptr(Some(2), 0))],
        cm_s,
    );
    let Outcome::Returned(TerminalOut::Returned { caller_mem: cm_sd, .. }) = sd else {
        panic!("{sd:?}")
    };
    assert!(
        !cm_sd.allocations[1].live
            && cm_sd.allocations[0].bytes[8..12] == init_b(&7u32.to_le_bytes())
    );

    let dc = Place { local: 1, projection: vec![ProjectionElem::Downcast { variant_idx: 1 }, f0] };
    let ob = opt(bu32.clone());
    let ob_some = run_v2(
        1,
        vec![Ty::Unit, ob.clone()],
        vec![drop_blk(dc.clone(), 1), ret_blk(vec![])],
        &[Val::OptionVal(Some(Box::new(bv)))],
        cm3,
    );
    let Outcome::Returned(TerminalOut::Returned { caller_mem: cm_ob, .. }) = ob_some else {
        panic!("{ob_some:?}")
    };
    assert!(!cm_ob.allocations[0].live);
    assert!(is_fault(
        &run_v2(
            1,
            vec![Ty::Unit, ob],
            vec![drop_blk(dc, 1), ret_blk(vec![])],
            &[Val::OptionVal(None)],
            CallerMemory::default()
        ),
        FaultKind::Undefined
    ));

    let node_s = st(30, 16, 3, &[0, 8], vec![tu32.clone(), opt(bx(Ty::RecSelf { id: 30 }))]);
    let node_ty = Ty::RecAdt { id: 30, defn: Box::new(node_s) };
    let n2 = Val::Tuple(vec![Val::u32(2), Val::OptionVal(None)]);
    let n1 = Val::Tuple(vec![Val::u32(1), Val::OptionVal(Some(Box::new(bxv(Some(4), None))))]);
    let mut rm = MemoryState::new(
        10,
        vec![
            alloc(3, 3, MT, encode_val(LE, &node_ty, &n1, true).unwrap()),
            alloc(4, 3, MT, encode_val(LE, &node_ty, &n2, true).unwrap()),
        ],
    );
    drop_glue_v2(&mut rm, LE, &bx(node_ty), &bxv(Some(3), None)).unwrap();
    assert!(!rm.find(3).unwrap().live && !rm.find(4).unwrap().live);

    let elay = AdtEnumLayout {
        id: 40,
        size: 16,
        align_log2: 3,
        tag_offset: 0,
        tag: U8,
        discr: U8,
        encoding: AdtTagEncoding::Direct,
        tag_valid_start: 0,
        tag_valid_end: 1,
        discriminants: vec![0, 1],
    };
    let adt_ty = Ty::AdtEnum(Box::new(AdtEnumTy {
        layout: elay,
        local: true,
        variants: vec![st(41, 16, 3, &[], vec![]), st(42, 16, 3, &[8], vec![bu32.clone()])],
    }));
    let mut am = MemoryState::new(10, vec![alloc(3, 2, MT, init_b(&11u32.to_le_bytes()))]);
    drop_glue_v2(
        &mut am,
        LE,
        &adt_ty,
        &Val::AdtVal { variant: 1, payload: Box::new(Val::Tuple(vec![bxv(Some(3), None)])) },
    )
    .unwrap();
    assert!(!am.find(3).unwrap().live);

    // Dropping a caller-owned `Box<u32>` marks `live = false` while preserving
    // its bytes in the returned `CallerMemory` (`Memory.lean:176-178`,
    // `449-451`).
    let b42 = init_b(&42u32.to_le_bytes());
    let cm20 = CallerMemory { allocations: vec![alloc(20, 2, MT, b42.clone())] };
    let free_caller = run_v2(
        1,
        vec![Ty::Unit, bu32],
        vec![drop_blk(Place::local(1), 1), ret_blk(vec![])],
        &[bxv(Some(20), None)],
        cm20,
    );
    let Outcome::Returned(TerminalOut::Returned { caller_mem: cm_dead, .. }) = free_caller else {
        panic!("{free_caller:?}")
    };
    assert_eq!(cm_dead.allocations.len(), 1);
    assert!(!cm_dead.allocations[0].live && cm_dead.allocations[0].bytes == b42);

    let idx_drop = run_v2(
        1,
        vec![Ty::Unit, pair_s],
        vec![
            drop_blk(Place { local: 1, projection: vec![ProjectionElem::Index { local: 1 }] }, 1),
            ret_blk(vec![]),
        ],
        &[Val::Tuple(vec![bxv(Some(3), None), Val::u32(0)])],
        cm34,
    );
    assert!(is_fault(&idx_drop, FaultKind::Unsupported));

    // Iterative drop worklist handles deep 520-node `RecAdt` chains without
    // overflowing the host stack and still fails closed via fuel on cycles.
    let deep_s = st(31, 16, 3, &[0, 8], vec![tu32, opt(bx(Ty::RecSelf { id: 31 }))]);
    let deep_ty = Ty::RecAdt { id: 31, defn: Box::new(deep_s) };
    let mut deep_allocs = Vec::with_capacity(520);
    for id in 10u64..530 {
        let nxt = if id + 1 < 530 { Some(bxv(Some(id + 1), None)) } else { None };
        let nv = Val::Tuple(vec![Val::u32(id as u32), Val::OptionVal(nxt.map(Box::new))]);
        deep_allocs.push(alloc(id, 3, MT, encode_val(LE, &deep_ty, &nv, true).unwrap()));
    }
    let mut deep_m = MemoryState::new(1000, deep_allocs);
    drop_glue_v2(&mut deep_m, LE, &bx(deep_ty.clone()), &bxv(Some(10), None)).unwrap();
    assert!(deep_m.allocations.iter().all(|a| !a.live));
    let cyc_nv =
        Val::Tuple(vec![Val::u32(10), Val::OptionVal(Some(Box::new(bxv(Some(10), None))))]);
    let mut cyc_m = MemoryState::new(
        10,
        vec![alloc(10, 3, MT, encode_val(LE, &deep_ty, &cyc_nv, true).unwrap())],
    );
    assert_eq!(
        drop_glue_v2(&mut cyc_m, LE, &bx(deep_ty), &bxv(Some(10), None)).unwrap_err().kind,
        FaultKind::Unsupported
    );
}

fn load_vec(m: &MemoryState, el: &Ty, aid: u64) -> (PtrVal, u64, u64) {
    let mp = anneal_mir_eval::MemPlace { alloc_id: aid, offset: 0 };
    match load_indirect(m, LE, &vc(el.clone()), mp, true).unwrap().unwrap() {
        Val::Vec { ptr, cap, len } => (ptr, cap, len),
        other => panic!("{other:?}"),
    }
}

fn mem_with_vec(el: &Ty, v: Val, extra: Vec<Allocation>) -> MemoryState {
    let mut allocs = vec![alloc(10, 3, MT, encode_val(LE, &vc(el.clone()), &v, true).unwrap())];
    allocs.extend(extra);
    MemoryState::new(20, allocs)
}

fn ok_mem(o: CoreCallOutcome) -> (Val, MemoryState) {
    match o {
        CoreCallOutcome::Ok(v, m) => (v, m),
        other => panic!("expected Ok, got {other:?}"),
    }
}

#[test]
fn vec_lifecycle_growth_tiers_resize_extend_and_box_from_vec() {
    let (tu8, tu16, tu32, tus) = (Ty::Int(U8), Ty::Int(U16), Ty::Int(U32), Ty::Int(USIZE));
    let big = st(99, 1028, 2, &[0], vec![tu32.clone()]);

    // VecNew dangling alignment and VecPush min_non_zero growth tiers (8/4/1)
    // plus doubling and old-buffer retirement.
    for (el, al, first_cap, val) in [
        (tu8.clone(), 0u32, 8u64, Val::u8(1)),
        (tu32.clone(), 2, 4, Val::u32(7)),
        (big.clone(), 2, 1, Val::Tuple(vec![Val::u32(9)])),
    ] {
        let m0 = MemoryState::entry_memory();
        let (nv, m1) =
            ok_mem(call(&m0, CoreCallOp::VecNew { elem: el.clone() }, &[], &vc(el.clone())));
        assert_eq!((nv.clone(), m1), (Val::Vec { ptr: dangling_aligned(al), cap: 0, len: 0 }, m0));
        let mut m = mem_with_vec(&el, nv, vec![]);
        let rv = (rty(MT, vc(el.clone())), Val::Ptr(ptr(Some(10), 0)));
        for _ in 0..first_cap {
            (_, m) = ok_mem(call(
                &m,
                CoreCallOp::VecPush,
                &[rv.clone(), (el.clone(), val.clone())],
                &Ty::Unit,
            ));
        }
        let (p1, c1, l1) = load_vec(&m, &el, 10);
        assert_eq!((c1, l1), (first_cap, first_cap));
        (_, m) = ok_mem(call(&m, CoreCallOp::VecPush, &[rv.clone(), (el.clone(), val)], &Ty::Unit));
        let (p2, c2, l2) = load_vec(&m, &el, 10);
        assert_eq!((c2, l2), (first_cap * 2, first_cap + 1));
        assert_ne!(p1.alloc_id, p2.alloc_id);
        assert!(!m.find(p1.alloc_id.unwrap()).unwrap().live);
    }

    // VecLen, VecIndex, VecIndexMut, VecDeref, VecDerefMut, VecReserve,
    // VecResize (grow & truncate preserving tail), and VecExtendFromSlice.
    let (v0, m0) = ok_mem(call(
        &MemoryState::entry_memory(),
        CoreCallOp::VecWithCapacity { elem: tu8.clone() },
        &[(tus.clone(), Val::usize_val(2))],
        &vc(tu8.clone()),
    ));
    let mut m = mem_with_vec(&tu8, v0, m0.allocations);
    let rv_m = (rty(MT, vc(tu8.clone())), Val::Ptr(ptr(Some(10), 0)));
    let rv_s = (rty(SH, vc(tu8.clone())), Val::Ptr(ptr(Some(10), 0)));
    for b in [10u8, 20] {
        (_, m) = ok_mem(call(
            &m,
            CoreCallOp::VecPush,
            &[rv_m.clone(), (tu8.clone(), Val::u8(b))],
            &Ty::Unit,
        ));
    }
    let (lv, _) = ok_mem(call(&m, CoreCallOp::VecLen, std::slice::from_ref(&rv_s), &tus));
    assert_eq!(lv, Val::usize_val(2));
    let (p0, _, _) = load_vec(&m, &tu8, 10);
    let (ix1, _) = ok_mem(call(
        &m,
        CoreCallOp::VecIndex,
        &[rv_s.clone(), (tus.clone(), Val::usize_val(1))],
        &rty(SH, tu8.clone()),
    ));
    assert_eq!(ix1, Val::Ptr(ptr(p0.alloc_id, 1)));
    let (ixm, _) = ok_mem(call(
        &m,
        CoreCallOp::VecIndexMut,
        &[rv_m.clone(), (tus.clone(), Val::usize_val(0))],
        &rty(MT, tu8.clone()),
    ));
    assert_eq!(ixm, Val::Ptr(p0));
    let (ds, _) = ok_mem(call(&m, CoreCallOp::VecDeref, &[rv_s], &rty(SH, sl(tu8.clone()))));
    let (dm, _) = ok_mem(call(
        &m,
        CoreCallOp::VecDerefMut,
        std::slice::from_ref(&rv_m),
        &rty(MT, sl(tu8.clone())),
    ));
    assert_eq!(ds, Val::slice_ptr(p0, 2));
    assert_eq!(dm, Val::slice_ptr(p0, 2));

    // Reserve within cap is no-op; reserve past cap grows & retires old buffer.
    (_, m) = ok_mem(call(
        &m,
        CoreCallOp::VecReserve,
        &[rv_m.clone(), (tus.clone(), Val::usize_val(0))],
        &Ty::Unit,
    ));
    assert_eq!(load_vec(&m, &tu8, 10).0, p0);
    (_, m) = ok_mem(call(
        &m,
        CoreCallOp::VecReserve,
        &[rv_m.clone(), (tus.clone(), Val::usize_val(3))],
        &Ty::Unit,
    ));
    let (p_res, c_res, _) = load_vec(&m, &tu8, 10);
    assert!(
        c_res >= 8 && p_res.alloc_id != p0.alloc_id && !m.find(p0.alloc_id.unwrap()).unwrap().live
    );

    // Resize grow fills repeated bytes; truncate shrinks len and keeps tail.
    (_, m) = ok_mem(call(
        &m,
        CoreCallOp::VecResize,
        &[rv_m.clone(), (tus.clone(), Val::usize_val(5)), (tu8.clone(), Val::u8(99))],
        &Ty::Unit,
    ));
    let (p_rz, _, l_rz) = load_vec(&m, &tu8, 10);
    assert_eq!(l_rz, 5);
    assert_eq!(m.find(p_rz.alloc_id.unwrap()).unwrap().bytes[..5], init_b(&[10, 20, 99, 99, 99]));
    (_, m) = ok_mem(call(
        &m,
        CoreCallOp::VecResize,
        &[rv_m.clone(), (tus.clone(), Val::usize_val(3)), (tu8.clone(), Val::u8(0))],
        &Ty::Unit,
    ));
    assert_eq!(load_vec(&m, &tu8, 10).2, 3);
    assert_eq!(m.find(p_rz.alloc_id.unwrap()).unwrap().bytes[3..5], init_b(&[99, 99]));

    // ExtendFromSlice appends external slice bytes cleanly.
    m.allocations.push(alloc(15, 0, SH, init_b(&[7, 8])));
    let ext_sl = (rty(SH, sl(tu8.clone())), Val::slice_ptr(ptr(Some(15), 0), 2));
    (_, m) = ok_mem(call(&m, CoreCallOp::VecExtendFromSlice, &[rv_m, ext_sl], &Ty::Unit));
    let (p_ex, c_ex, l_ex) = load_vec(&m, &tu8, 10);
    assert_eq!(l_ex, 5);
    assert_eq!(m.find(p_ex.alloc_id.unwrap()).unwrap().bytes[..5], init_b(&[10, 20, 99, 7, 8]));

    // BoxFromVec: cap > len shrinks & retires old buffer; cap == len keeps it;
    // cap > 0 && len == 0 retires old buffer and returns dangling pointer.
    let bsl8 = bx(sl(tu8.clone()));
    let (bv1, mb1) = ok_mem(call(
        &m,
        CoreCallOp::BoxFromVec,
        &[(vc(tu8.clone()), Val::Vec { ptr: p_ex, cap: c_ex, len: l_ex })],
        &bsl8,
    ));
    let Val::BoxPtr { ptr: bp1, len: Some(5) } = bv1 else { panic!("{bv1:?}") };
    assert!(bp1.alloc_id != p_ex.alloc_id && !mb1.find(p_ex.alloc_id.unwrap()).unwrap().live);
    assert_eq!(mb1.find(bp1.alloc_id.unwrap()).unwrap().bytes, init_b(&[10, 20, 99, 7, 8]));
    let (bv_keep, _) = ok_mem(call(
        &mb1,
        CoreCallOp::BoxFromVec,
        &[(vc(tu8.clone()), Val::Vec { ptr: bp1, cap: 5, len: 5 })],
        &bsl8,
    ));
    assert_eq!(bv_keep, Val::BoxPtr { ptr: bp1, len: Some(5) });
    let (bv_empty, mb_e) = ok_mem(call(
        &m,
        CoreCallOp::BoxFromVec,
        &[(vc(tu8.clone()), Val::Vec { ptr: p_ex, cap: c_ex, len: 0 })],
        &bsl8,
    ));
    assert_eq!(bv_empty, Val::BoxPtr { ptr: dangling_aligned(0), len: Some(0) });
    assert!(!mb_e.find(p_ex.alloc_id.unwrap()).unwrap().live);

    // End-to-end MIR body: VecWithCapacity -> VecPush -> BoxFromVec -> Ret
    // exposes the shrunk live Box<[u16]> heap buffer in returned caller memory.
    let v16 = vc(tu16.clone());
    let b0 = Block {
        statements: vec![],
        terminator: Terminator::CoreCall {
            op: CoreCallOp::VecWithCapacity { elem: tu16.clone() },
            args: vec![Operand::Constant { ty: tus, lit: ConstLit::Scalar { bits: 4 } }],
            dst: Place::local(1),
            target: Some(1),
            unwind: UnwindAction::Continue,
        },
        cleanup: false,
    };
    let b1 = Block {
        statements: vec![assign(2, Rvalue::Ref { mutability: MT, place: Place::local(1) })],
        terminator: Terminator::CoreCall {
            op: CoreCallOp::VecPush,
            args: vec![
                Operand::Copy { local: 2, projection: vec![] },
                Operand::Constant { ty: tu16.clone(), lit: ConstLit::Scalar { bits: 0x1234 } },
            ],
            dst: Place::local(3),
            target: Some(2),
            unwind: UnwindAction::Continue,
        },
        cleanup: false,
    };
    let b2 = Block {
        statements: vec![],
        terminator: Terminator::CoreCall {
            op: CoreCallOp::BoxFromVec,
            args: vec![Operand::Move { local: 1, projection: vec![] }],
            dst: Place::local(0),
            target: Some(3),
            unwind: UnwindAction::Continue,
        },
        cleanup: false,
    };
    let res = run_v2(
        0,
        vec![bx(sl(tu16)), v16.clone(), rty(MT, v16), Ty::Unit],
        vec![b0, b1, b2, ret_blk(vec![])],
        &[],
        CallerMemory::default(),
    );
    let Outcome::Returned(TerminalOut::Returned {
        ret: Val::BoxPtr { ptr: ret_p, len: Some(1) },
        caller_mem,
    }) = res
    else {
        panic!("{res:?}")
    };
    assert_eq!(caller_mem.allocations.len(), 1);
    assert_eq!(caller_mem.allocations[0].alloc_id, ret_p.alloc_id.unwrap());
    assert_eq!(caller_mem.allocations[0].bytes, init_b(&0x1234u16.to_le_bytes()));
}

#[test]
fn vec_panics_zst_isize_max_uaf_and_aliasing_negatives() {
    let (tu8, tu32, tus) = (Ty::Int(U8), Ty::Int(U32), Ty::Int(USIZE));
    let m0 = MemoryState::entry_memory();

    // VecWithCapacity: 0-cap and ZST avoid allocation; isize::MAX panics.
    let (z0, mz0) = ok_mem(call(
        &m0,
        CoreCallOp::VecWithCapacity { elem: tu32.clone() },
        &[(tus.clone(), Val::usize_val(0))],
        &vc(tu32.clone()),
    ));
    assert_eq!((z0, &mz0), (Val::Vec { ptr: dangling_aligned(2), cap: 0, len: 0 }, &m0));
    let (zu, mzu) = ok_mem(call(
        &m0,
        CoreCallOp::VecWithCapacity { elem: Ty::Unit },
        &[(tus.clone(), Val::usize_val(u64::MAX))],
        &vc(Ty::Unit),
    ));
    assert_eq!((zu, &mzu), (Val::Vec { ptr: dangling_aligned(0), cap: 0, len: 0 }, &m0));
    assert_eq!(
        call(
            &m0,
            CoreCallOp::VecWithCapacity { elem: tu8.clone() },
            &[(tus.clone(), Val::usize_val(ISIZE_MAX_BYTES))],
            &vc(tu8.clone()),
        ),
        CoreCallOutcome::Panicked
    );
    assert_eq!(
        call(
            &m0,
            CoreCallOp::VecWithCapacity { elem: tu32.clone() },
            &[(tus.clone(), Val::usize_val(1u64 << 61))],
            &vc(tu32),
        ),
        CoreCallOutcome::Panicked
    );

    // ZST Vec<()>: len >= 2^63 allowed without allocating, panics at 2^64,
    // index/deref/BoxFromVec/drop work, and cap >= 2^63 faults Undefined.
    let high_len = ISIZE_MAX_BYTES;
    let m_zst = mem_with_vec(
        &Ty::Unit,
        Val::Vec { ptr: dangling_aligned(0), cap: 0, len: high_len },
        vec![],
    );
    let rzu = (rty(MT, vc(Ty::Unit)), Val::Ptr(ptr(Some(10), 0)));
    let (_, m_zst2) =
        ok_mem(call(&m_zst, CoreCallOp::VecPush, &[rzu.clone(), (Ty::Unit, Val::Unit)], &Ty::Unit));
    assert_eq!(load_vec(&m_zst2, &Ty::Unit, 10), (dangling_aligned(0), 0, high_len + 1));
    assert_eq!(m_zst2.allocations.len(), m_zst.allocations.len());
    let (zix, _) = ok_mem(call(
        &m_zst2,
        CoreCallOp::VecIndex,
        &[rzu.clone(), (tus.clone(), Val::usize_val(high_len))],
        &rty(SH, Ty::Unit),
    ));
    assert_eq!(zix, Val::Ptr(dangling_aligned(0)));
    assert_eq!(
        call(
            &m_zst2,
            CoreCallOp::VecIndex,
            &[rzu.clone(), (tus.clone(), Val::usize_val(high_len + 1))],
            &rty(SH, Ty::Unit),
        ),
        CoreCallOutcome::Panicked
    );
    let m_zmax = mem_with_vec(
        &Ty::Unit,
        Val::Vec { ptr: dangling_aligned(0), cap: 0, len: u64::MAX },
        vec![],
    );
    assert_eq!(
        call(&m_zmax, CoreCallOp::VecPush, &[rzu.clone(), (Ty::Unit, Val::Unit)], &Ty::Unit),
        CoreCallOutcome::Panicked
    );
    assert_eq!(
        call(
            &m_zmax,
            CoreCallOp::VecReserve,
            &[rzu.clone(), (tus.clone(), Val::usize_val(1))],
            &Ty::Unit,
        ),
        CoreCallOutcome::Panicked
    );
    let zsl = (rty(SH, sl(Ty::Unit)), Val::slice_ptr(dangling_aligned(0), 1));
    assert_eq!(
        call(&m_zmax, CoreCallOp::VecExtendFromSlice, &[rzu, zsl], &Ty::Unit),
        CoreCallOutcome::Panicked
    );
    assert!(is_cc_fault(
        &call(
            &m0,
            CoreCallOp::BoxFromVec,
            &[(vc(Ty::Unit), Val::Vec { ptr: dangling_aligned(0), cap: ISIZE_MAX_BYTES, len: 0 })],
            &bx(sl(Ty::Unit)),
        ),
        FaultKind::Undefined
    ));

    // Safe panic routing in MIR: OOB VecIndex aborts under PanicStrategy::Abort
    // and unwinds cleanly under PanicStrategy::Unwind (`#1022`).
    let v8 = vc(tu8.clone());
    let oob_blks = vec![
        Block {
            statements: vec![assign(2, Rvalue::Ref { mutability: SH, place: Place::local(1) })],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::VecIndex,
                args: vec![
                    Operand::Copy { local: 2, projection: vec![] },
                    Operand::Constant { ty: tus.clone(), lit: ConstLit::Scalar { bits: 0 } },
                ],
                dst: Place::local(0),
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            cleanup: false,
        },
        ret_blk(vec![]),
    ];
    let oob_tys = vec![rty(SH, tu8.clone()), v8.clone(), rty(SH, v8.clone())];
    let empty_v = [Val::Vec { ptr: dangling_aligned(0), cap: 0, len: 0 }];
    assert!(matches!(
        run_v2_with_panic(
            1,
            oob_tys.clone(),
            oob_blks.clone(),
            &empty_v,
            CallerMemory::default(),
            PanicStrategy::Abort
        ),
        Outcome::Aborted { .. }
    ));
    assert!(matches!(
        run_v2_with_panic(
            1,
            oob_tys,
            oob_blks,
            &empty_v,
            CallerMemory::default(),
            PanicStrategy::Unwind
        ),
        Outcome::Returned(TerminalOut::Unwound { .. })
    ));

    // Post-reallocation UAF: saved &u8 into pre-growth buffer faults Undefined.
    let uaf_blks = vec![
        Block {
            statements: vec![assign(2, Rvalue::Ref { mutability: MT, place: Place::local(1) })],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::VecIndex,
                args: vec![
                    Operand::Copy { local: 2, projection: vec![] },
                    Operand::Constant { ty: tus.clone(), lit: ConstLit::Scalar { bits: 0 } },
                ],
                dst: Place::local(3),
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            cleanup: false,
        },
        Block {
            statements: vec![],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::VecPush,
                args: vec![
                    Operand::Copy { local: 2, projection: vec![] },
                    Operand::Constant { ty: tu8.clone(), lit: ConstLit::Scalar { bits: 2 } },
                ],
                dst: Place::local(4),
                target: Some(2),
                unwind: UnwindAction::Continue,
            },
            cleanup: false,
        },
        ret_blk(vec![assign(
            0,
            Rvalue::Use {
                operand: Operand::Copy { local: 3, projection: vec![ProjectionElem::Deref] },
                with_retag: false,
            },
        )]),
    ];
    let uaf_cm = CallerMemory { allocations: vec![alloc(3, 0, MT, init_b(&[1]))] };
    let uaf_out = run_v2(
        1,
        vec![tu8.clone(), v8.clone(), rty(MT, v8.clone()), rty(SH, tu8.clone()), Ty::Unit],
        uaf_blks,
        &[Val::Vec { ptr: ptr(Some(3), 0), cap: 1, len: 1 }],
        uaf_cm,
    );
    assert!(is_fault(&uaf_out, FaultKind::Undefined));

    // VecExtendFromSlice: self-slice retired by reserve -> Undefined;
    // overlapping range within same alloc -> Undefined.
    let rv8_m = (rty(MT, v8.clone()), Val::Ptr(ptr(Some(10), 0)));
    let m_ret = mem_with_vec(
        &tu8,
        Val::Vec { ptr: ptr(Some(3), 0), cap: 2, len: 2 },
        vec![alloc(3, 0, MT, init_b(&[1, 2]))],
    );
    let self_sl = (rty(SH, sl(tu8.clone())), Val::slice_ptr(ptr(Some(3), 0), 2));
    assert!(is_cc_fault(
        &call(&m_ret, CoreCallOp::VecExtendFromSlice, &[rv8_m.clone(), self_sl], &Ty::Unit),
        FaultKind::Undefined
    ));
    let m_ovl = mem_with_vec(
        &tu8,
        Val::Vec { ptr: ptr(Some(3), 0), cap: 6, len: 2 },
        vec![alloc(3, 0, MT, init_b(&[1, 2, 3, 4, 5, 6]))],
    );
    let ovl_sl = (rty(SH, sl(tu8.clone())), Val::slice_ptr(ptr(Some(3), 1), 2));
    assert!(is_cc_fault(
        &call(&m_ovl, CoreCallOp::VecExtendFromSlice, &[rv8_m.clone(), ovl_sl], &Ty::Unit),
        FaultKind::Undefined
    ));

    // Resize/ExtendFromSlice reject non-plain-data Vec<Box<u8>>; resize
    // overflow panics; shared &Vec mutators fail signature; RO alloc -> UB.
    let vbx = vc(bx(tu8.clone()));
    let m_vbx = mem_with_vec(
        &bx(tu8.clone()),
        Val::Vec { ptr: dangling_aligned(3), cap: 0, len: 0 },
        vec![],
    );
    let rv_bx = (rty(MT, vbx), Val::Ptr(ptr(Some(10), 0)));
    assert!(is_cc_fault(
        &call(
            &m_vbx,
            CoreCallOp::VecResize,
            &[rv_bx.clone(), (tus.clone(), Val::usize_val(1)), (bx(tu8.clone()), bxv(None, None))],
            &Ty::Unit,
        ),
        FaultKind::Unsupported
    ));
    assert!(is_cc_fault(
        &call(
            &m_vbx,
            CoreCallOp::VecExtendFromSlice,
            &[rv_bx, (rty(SH, sl(bx(tu8.clone()))), Val::slice_ptr(dangling_aligned(3), 0))],
            &Ty::Unit,
        ),
        FaultKind::Unsupported
    ));
    assert_eq!(
        call(
            &m_ovl,
            CoreCallOp::VecResize,
            &[rv8_m, (tus.clone(), Val::usize_val(ISIZE_MAX_BYTES)), (tu8.clone(), Val::u8(0))],
            &Ty::Unit,
        ),
        CoreCallOutcome::Panicked
    );
    let rv8_s = (rty(SH, v8.clone()), Val::Ptr(ptr(Some(10), 0)));
    assert!(is_cc_fault(
        &call(&m_ovl, CoreCallOp::VecPush, &[rv8_s.clone(), (tu8.clone(), Val::u8(1))], &Ty::Unit),
        FaultKind::Unsupported
    ));
    assert!(is_cc_fault(
        &call(&m_ovl, CoreCallOp::VecDerefMut, &[rv8_s], &rty(MT, sl(tu8.clone()))),
        FaultKind::Unsupported
    ));
    let m_ro = MemoryState::new(
        20,
        vec![
            alloc(
                2,
                3,
                MT,
                encode_val(LE, &v8, &Val::Vec { ptr: ptr(Some(3), 0), cap: 2, len: 1 }, true)
                    .unwrap(),
            ),
            alloc(3, 0, SH, init_b(&[1, 0])),
        ],
    );
    assert!(is_cc_fault(
        &call(
            &m_ro,
            CoreCallOp::VecIndexMut,
            &[(rty(MT, v8.clone()), Val::Ptr(ptr(Some(2), 0))), (tus.clone(), Val::usize_val(0))],
            &rty(MT, tu8.clone())
        ),
        FaultKind::Undefined
    ));

    // Host OOM cap: `Vec::<u8>::with_capacity(1 << 62)` and `reserve(1 << 62)`
    // fail closed as Unsupported instead of aborting the host process
    // (`AllocContracts.lean:64-78` models unbounded heap).
    let huge = Val::usize_val(1u64 << 62);
    assert!(is_cc_fault(
        &call(
            &MemoryState::entry_memory(),
            CoreCallOp::VecWithCapacity { elem: tu8.clone() },
            &[(tus.clone(), huge.clone())],
            &v8,
        ),
        FaultKind::Unsupported
    ));
    let m_empty_v =
        mem_with_vec(&tu8, Val::Vec { ptr: dangling_aligned(0), cap: 0, len: 0 }, vec![]);
    assert!(is_cc_fault(
        &call(
            &m_empty_v,
            CoreCallOp::VecReserve,
            &[(rty(MT, v8.clone()), Val::Ptr(ptr(Some(10), 0))), (tus.clone(), huge)],
            &Ty::Unit,
        ),
        FaultKind::Unsupported
    ));

    // `Vec::push` and `Vec::resize` with oversized struct layouts (`1 << 60`
    // and `32 MiB`) fail closed as `Unsupported` before encoding, without
    // allocating or panicking; dropping a retired buffer releases its bytes.
    let v0 = Val::Tuple(vec![Val::u8(0)]);
    for (id, size) in [(93, 1usize << 60), (94, (MAX_HOST_ALLOC_BYTES as usize) * 2)] {
        let big_s = Ty::Struct(StructTy {
            layout: StructLayout { id, size, align_log2: 0, field_offsets: vec![0] },
            fields: vec![tu8.clone()],
        });
        let m_big =
            mem_with_vec(&big_s, Val::Vec { ptr: dangling_aligned(0), cap: 0, len: 0 }, vec![]);
        let r_big = (rty(MT, vc(big_s.clone())), Val::Ptr(ptr(Some(10), 0)));
        assert!(is_cc_fault(
            &call(
                &m_big,
                CoreCallOp::VecPush,
                &[r_big.clone(), (big_s.clone(), v0.clone())],
                &Ty::Unit
            ),
            FaultKind::Unsupported
        ));
        assert!(is_cc_fault(
            &call(
                &m_big,
                CoreCallOp::VecResize,
                &[r_big, (tus.clone(), Val::usize_val(1)), (big_s, v0.clone())],
                &Ty::Unit,
            ),
            FaultKind::Unsupported
        ));
    }
    // Dropping a callee-created 16 MiB `Vec<u8>` buffer releases its host bytes
    // (`len == 0`) while a caller-owned allocation freed in the same memory
    // state retains its bytes (`Memory.lean:176-178`, `449-451`).
    let caller_u32 = init_b(&42u32.to_le_bytes());
    let cm_mix = CallerMemory { allocations: vec![alloc(20, 2, MT, caller_u32.clone())] };
    let base_mix = MemoryState::entry_memory_with_caller(&cm_mix).unwrap();
    let (wc_val, mut wc_mem) = ok_mem(call(
        &base_mix,
        CoreCallOp::VecWithCapacity { elem: tu8.clone() },
        &[(tus.clone(), Val::usize_val(MAX_HOST_ALLOC_BYTES))],
        &v8,
    ));
    let Val::Vec { ptr: wc_ptr, .. } = wc_val else { panic!("expected Vec") };
    assert_eq!(wc_ptr.alloc_id, Some(21));
    drop_glue_v2(&mut wc_mem, LE, &v8, &wc_val).unwrap();
    let dead_buf = wc_mem.find(wc_ptr.alloc_id.unwrap()).unwrap();
    assert!(!dead_buf.live && dead_buf.bytes.is_empty());
    drop_glue_v2(&mut wc_mem, LE, &bx(Ty::Int(U32)), &bxv(Some(20), None)).unwrap();
    let dead_caller = wc_mem.extract_caller_memory(&cm_mix);
    assert!(!dead_caller.allocations[0].live && dead_caller.allocations[0].bytes == caller_u32);

    // `Vec::resize` fails closed as `Unsupported` when `fill_bytes` exceeds
    // `MAX_HOST_ALLOC_BYTES`, even inside an oversized caller-supplied buffer.
    let over_cap = MAX_HOST_ALLOC_BYTES + 1;
    let m_over_fill = mem_with_vec(
        &tu8,
        Val::Vec { ptr: ptr(Some(11), 0), cap: over_cap, len: 0 },
        vec![alloc(11, 0, MT, vec![AllocByte::Uninit; over_cap as usize])],
    );
    assert!(is_cc_fault(
        &call(
            &m_over_fill,
            CoreCallOp::VecResize,
            &[
                (rty(MT, v8.clone()), Val::Ptr(ptr(Some(10), 0))),
                (tus, Val::usize_val(over_cap)),
                (tu8.clone(), Val::u8(7)),
            ],
            &Ty::Unit,
        ),
        FaultKind::Unsupported
    ));

    // Profile v2 entry rejects `(&mut Vec<u8>, &[u8])` into the Vec's
    // buffer (`nestedOwnedRefSpansV2`, `Bytes.lean:2308-2323`).
    let aliased_cm = CallerMemory {
        allocations: vec![
            alloc(
                2,
                3,
                MT,
                encode_val(LE, &v8, &Val::Vec { ptr: ptr(Some(3), 0), cap: 2, len: 2 }, true)
                    .unwrap(),
            ),
            alloc(3, 0, MT, init_b(&[10, 20])),
        ],
    };
    let aliased_out = run_v2(
        2,
        vec![Ty::Unit, rty(MT, v8), rty(SH, sl(tu8))],
        vec![ret_blk(vec![])],
        &[Val::Ptr(ptr(Some(2), 0)), Val::slice_ptr(ptr(Some(3), 0), 2)],
        aliased_cm,
    );
    assert!(is_fault(&aliased_out, FaultKind::Undefined));
}
