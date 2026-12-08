// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Profile v2 `ProjectionElem::{Index, ConstantIndex}`
//! reads, bounds checks, projected discriminants, and projected drops.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    AllocByte, Allocation, Block, Body, CallerMemory, EvalConfig, FaultKind, IntTy, IntWidth,
    Mutability, Operand, Outcome, PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue,
    Scope, Statement, StructLayout, StructTy, TargetEndian, TerminalOut, Terminator, Ty, UbClass,
    UnwindAction, Val, encode_val, eval_body_with_caller_mem,
};

const U32: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const USIZE: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISIZE: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const SH: Mutability = Mutability::Shared;
const MT: Mutability = Mutability::Mut;
const LE: TargetEndian = TargetEndian::Little;
const D: ProjectionElem = ProjectionElem::Deref;

fn ref_t(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}
fn sl_t(el: Ty) -> Ty {
    Ty::Slice { elem: Box::new(el) }
}
fn arr_t(el: Ty, len: u64) -> Ty {
    Ty::Array { elem: Box::new(el), len }
}
fn wrap_s(id: u32, size: usize, align_log2: u32, field: Ty) -> Ty {
    Ty::Struct(StructTy {
        layout: StructLayout { id, size, align_log2, field_offsets: vec![0] },
        fields: vec![field],
    })
}
fn cidx(offset: u64, min_length: u64, from_end: bool) -> ProjectionElem {
    ProjectionElem::ConstantIndex { offset, min_length, from_end }
}
fn idx_e(local: u32) -> ProjectionElem {
    ProjectionElem::Index { local }
}
fn fld(field_idx: u32, ty: Ty) -> ProjectionElem {
    ProjectionElem::Field { field_idx, ty }
}
fn assign_p(local: u32, projection: Vec<ProjectionElem>, value: Rvalue) -> Statement {
    Statement::Assign { local, projection, value }
}
fn use_cp(local: u32, projection: Vec<ProjectionElem>) -> Rvalue {
    Rvalue::Use { operand: Operand::Copy { local, projection }, with_retag: false }
}
fn ptr(aid: u64, off: u64) -> PtrVal {
    PtrVal { alloc_id: Some(aid), offset_bytes: off, width: IntWidth::Isize }
}
fn u32_bytes(xs: &[u32]) -> Vec<AllocByte> {
    xs.iter()
        .flat_map(|x| x.to_le_bytes().map(|byte| AllocByte::Init { byte, prov: None }))
        .collect()
}
fn alloc(
    alloc_id: u64,
    align_log2: u32,
    mutability: Mutability,
    bytes: Vec<AllocByte>,
) -> Allocation {
    Allocation { alloc_id, align_log2, mutability, bytes, live: true }
}
fn ret_blk(statements: Vec<Statement>) -> Block {
    Block { statements, terminator: Terminator::Ret, cleanup: false }
}
fn drop_blks(
    statements: Vec<Statement>,
    local: u32,
    projection: Vec<ProjectionElem>,
) -> Vec<Block> {
    vec![
        Block {
            statements,
            terminator: Terminator::Drop {
                place: Place { local, projection },
                target: 1,
                unwind: UnwindAction::Continue,
            },
            cleanup: false,
        },
        ret_blk(vec![]),
    ]
}
fn run_v2(
    arg_count: usize,
    local_tys: Vec<Ty>,
    blocks: Vec<Block>,
    args: &[Val],
    cm: CallerMemory,
) -> Outcome {
    let prog = Program {
        scope: Scope::Crate,
        bodies: vec![Body {
            arg_count,
            is_unsafe: false,
            local_tys,
            blocks,
            identity: "test::proj_v2".into(),
        }],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    };
    eval_body_with_caller_mem(&prog, 0, args, cm, 128, &EvalConfig::profile_v2(LE)).outcome
}
fn expect_ret(out: Outcome) -> (Val, CallerMemory) {
    match out {
        Outcome::Returned(TerminalOut::Returned { ret, caller_mem }) => (ret, caller_mem),
        other => panic!("expected Returned, got {other:?}"),
    }
}
fn expect_fault(out: Outcome, kind: FaultKind, ub: Option<UbClass>) {
    match out {
        Outcome::Fault(f) => {
            assert_eq!(f.kind, kind, "unexpected fault: {f:?}");
            if let Some(cls) = ub {
                assert_eq!(f.ub_class, Some(cls), "unexpected ub_class: {f:?}");
            }
        }
        other => panic!("expected Fault({kind:?}), got {other:?}"),
    }
}

#[test]
fn slice_index_and_constant_index_read_discriminant_and_bounds_ub() {
    let cm = |m| CallerMemory { allocations: vec![alloc(1, 2, m, u32_bytes(&[10, 20, 30]))] };
    let sl = Val::SlicePtr { ptr: ptr(1, 0), len: 3 };
    let read_sl = |proj, idx_v| {
        run_v2(
            2,
            vec![U32, ref_t(SH, sl_t(U32)), USIZE],
            vec![ret_blk(vec![assign_p(0, vec![], use_cp(1, proj))])],
            &[sl.clone(), Val::usize_val(idx_v)],
            cm(SH),
        )
    };

    // ConstantIndex (forward + 1-based from_end) and Index reads on `&[u32]`.
    for (p, want) in
        [(cidx(0, 3, false), 10), (cidx(1, 3, true), 30), (cidx(3, 3, true), 10), (idx_e(2), 20)]
    {
        assert_eq!(expect_ret(read_sl(vec![D, p], 1)).0, Val::u32(want));
    }

    // Bounds checks: min_length UB, from_end=0 / from_end>len UB, and dynamic
    // OOB / `u64::MAX` UB.
    for (p, iv) in [
        (cidx(0, 4, false), 0),
        (cidx(3, 3, false), 0),
        (cidx(0, 1, true), 0),
        (cidx(4, 3, true), 0),
        (idx_e(2), 3),
        (idx_e(2), u64::MAX),
    ] {
        expect_fault(read_sl(vec![D, p], iv), FaultKind::Undefined, None);
    }

    // `ConstantIndex { offset: 0, min_length: 0, from_end: true }` must fault
    // Undefined even when byte offset `len * elem_size` lies inside a larger
    // live allocation (both slice path and struct-array memory-layout path).
    let empty_sl_in_live_alloc = run_v2(
        1,
        vec![U32, ref_t(SH, sl_t(U32))],
        vec![ret_blk(vec![assign_p(0, vec![], use_cp(1, vec![D, cidx(0, 0, true)]))])],
        &[Val::SlicePtr { ptr: ptr(1, 0), len: 0 }],
        cm(SH),
    );
    expect_fault(empty_sl_in_live_alloc, FaultKind::Undefined, None);
    let a2 = arr_t(U32, 2);
    let s_with_tail = Ty::Struct(StructTy {
        layout: StructLayout { id: 15, size: 12, align_log2: 2, field_offsets: vec![0, 8] },
        fields: vec![a2.clone(), U32],
    });
    let layout_from_end_zero = run_v2(
        1,
        vec![U32, ref_t(SH, s_with_tail)],
        vec![ret_blk(vec![assign_p(0, vec![], use_cp(1, vec![D, fld(0, a2), cidx(0, 0, true)]))])],
        &[Val::Ptr(ptr(1, 0))],
        cm(SH),
    );
    expect_fault(layout_from_end_zero, FaultKind::Undefined, None);

    // Dead, uninitialized, and non-usize Index locals.
    expect_fault(
        run_v2(
            1,
            vec![U32, ref_t(SH, sl_t(U32)), USIZE],
            vec![ret_blk(vec![
                Statement::StorageDead { local: 2 },
                assign_p(0, vec![], use_cp(1, vec![D, idx_e(2)])),
            ])],
            std::slice::from_ref(&sl),
            cm(SH),
        ),
        FaultKind::Undefined,
        Some(UbClass::DeadLocalAccess),
    );
    expect_fault(
        run_v2(
            1,
            vec![U32, ref_t(SH, sl_t(U32)), USIZE],
            vec![ret_blk(vec![assign_p(0, vec![], use_cp(1, vec![D, idx_e(2)]))])],
            std::slice::from_ref(&sl),
            cm(SH),
        ),
        FaultKind::Undefined,
        Some(UbClass::UninitLocalRead),
    );
    expect_fault(
        run_v2(
            2,
            vec![U32, ref_t(SH, sl_t(U32)), U32],
            vec![ret_blk(vec![assign_p(0, vec![], use_cp(1, vec![D, idx_e(2)]))])],
            &[sl, Val::u32(0)],
            cm(SH),
        ),
        FaultKind::Unsupported,
        None,
    );

    // Projected Discriminant on &[Option<u32>] via [Deref, Index].
    let opt_u32 = Ty::Option { elem: Box::new(U32) };
    let mut ob = encode_val(LE, &opt_u32, &Val::OptionVal(None), true).unwrap();
    ob.extend(
        encode_val(LE, &opt_u32, &Val::OptionVal(Some(Box::new(Val::u32(9)))), true).unwrap(),
    );
    let discr = run_v2(
        2,
        vec![ISIZE, ref_t(SH, sl_t(opt_u32)), USIZE],
        vec![ret_blk(vec![assign_p(
            0,
            vec![],
            Rvalue::Discriminant { place: Place { local: 1, projection: vec![D, idx_e(2)] } },
        )])],
        &[Val::SlicePtr { ptr: ptr(1, 0), len: 2 }, Val::usize_val(1)],
        CallerMemory { allocations: vec![alloc(1, 2, SH, ob)] },
    );
    assert_eq!(expect_ret(discr).0, Val::isize_val(1));
}

#[test]
fn struct_array_projected_drops_and_oob_ub() {
    // Projected Drop on `s.0[i]` and `(*r).0[i]` for `Struct([Box<u32>; 2])`,
    // plus OOB UB.
    let ba2 = arr_t(Ty::Box { pointee: Box::new(U32) }, 2);
    let bs = wrap_s(11, 16, 3, ba2.clone());
    let bval = Val::Tuple(vec![Val::Array(vec![
        Val::BoxPtr { ptr: ptr(1, 0), len: None },
        Val::BoxPtr { ptr: ptr(2, 0), len: None },
    ])]);
    let cm_bx = CallerMemory {
        allocations: vec![alloc(1, 2, MT, u32_bytes(&[11])), alloc(2, 2, MT, u32_bytes(&[22]))],
    };
    let (_, ret_cm) = expect_ret(run_v2(
        2,
        vec![Ty::Unit, bs.clone(), USIZE],
        drop_blks(vec![], 1, vec![fld(0, ba2.clone()), idx_e(2)]),
        &[bval.clone(), Val::usize_val(0)],
        cm_bx.clone(),
    ));
    assert!(!ret_cm.allocations.iter().find(|a| a.alloc_id == 1).unwrap().live);
    assert!(ret_cm.allocations.iter().find(|a| a.alloc_id == 2).unwrap().live);

    let (_, ret_cm2) = expect_ret(run_v2(
        2,
        vec![Ty::Unit, bs.clone(), USIZE, ref_t(MT, bs.clone())],
        drop_blks(
            vec![assign_p(3, vec![], Rvalue::Ref { mutability: MT, place: Place::local(1) })],
            3,
            vec![D, fld(0, ba2.clone()), idx_e(2)],
        ),
        &[bval.clone(), Val::usize_val(1)],
        cm_bx.clone(),
    ));
    assert!(ret_cm2.allocations.iter().find(|a| a.alloc_id == 1).unwrap().live);
    assert!(!ret_cm2.allocations.iter().find(|a| a.alloc_id == 2).unwrap().live);

    expect_fault(
        run_v2(
            2,
            vec![Ty::Unit, bs, USIZE],
            drop_blks(vec![], 1, vec![fld(0, ba2), idx_e(2)]),
            &[bval, Val::usize_val(2)],
            cm_bx,
        ),
        FaultKind::Undefined,
        None,
    );

    // Uninitialized indirect projected read lets `.use` check type mismatch
    // before faulting `Undefined` (`Step.lean:2132-2134, 3018-3019`).
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let s_u32 = wrap_s(12, 4, 2, U32);
    let raw_s = Ty::RawPtr { mutability: MT, pointee: Box::new(s_u32.clone()) };
    let stmts = vec![
        assign_p(3, vec![], Rvalue::AddressOf { mutability: MT, place: Place::local(1) }),
        assign_p(2, vec![], use_cp(1, vec![fld(0, U32)])),
    ];
    for (dst_ty, want) in [(u8_ty, FaultKind::Unsupported), (U32, FaultKind::Undefined)] {
        let out = run_v2(
            0,
            vec![Ty::Unit, s_u32.clone(), dst_ty, raw_s.clone()],
            vec![ret_blk(stmts.clone())],
            &[],
            CallerMemory::default(),
        );
        expect_fault(out, want, None);
    }
}

#[test]
fn deref_struct_field_borrows_and_copy_spans() {
    let pair_s = Ty::Struct(StructTy {
        layout: StructLayout { id: 13, size: 8, align_log2: 2, field_offsets: vec![0, 4] },
        fields: vec![U32, U32],
    });
    let cm_pair = || CallerMemory { allocations: vec![alloc(1, 2, MT, u32_bytes(&[10, 20]))] };
    let stmts_ref = vec![
        assign_p(
            2,
            vec![],
            Rvalue::Ref {
                mutability: SH,
                place: Place { local: 1, projection: vec![D, fld(1, U32)] },
            },
        ),
        assign_p(0, vec![], use_cp(2, vec![D])),
    ];
    let out = run_v2(
        1,
        vec![U32, ref_t(SH, pair_s.clone()), ref_t(SH, U32)],
        vec![ret_blk(stmts_ref)],
        &[Val::Ptr(ptr(1, 0))],
        cm_pair(),
    );
    assert_eq!(expect_ret(out).0, Val::u32(20));

    let raw_s = Ty::RawPtr { mutability: SH, pointee: Box::new(pair_s.clone()) };
    let raw_u32 = Ty::RawPtr { mutability: SH, pointee: Box::new(U32) };
    let stmts_raw = vec![
        assign_p(
            2,
            vec![],
            Rvalue::AddressOf {
                mutability: SH,
                place: Place { local: 1, projection: vec![D, fld(1, U32)] },
            },
        ),
        assign_p(0, vec![], use_cp(2, vec![D])),
    ];
    let raw_out = run_v2(
        1,
        vec![U32, raw_s, raw_u32],
        vec![ret_blk(stmts_raw)],
        &[Val::Ptr(ptr(1, 0))],
        cm_pair(),
    );
    assert_eq!(expect_ret(raw_out).0, Val::u32(20));

    // Memory-copy struct-field read `(*p).0` resolves source copy span via
    // `proj_v2::project_memory_layout_v2`, succeeding when disjoint and
    // faulting `Undefined` on overlapping `*l2 = (*l1).0` copy.
    let inner_s = wrap_s(14, 8, 2, arr_t(U32, 2));
    let outer_s = wrap_s(15, 8, 2, inner_s.clone());
    let copy_read = run_v2(
        1,
        vec![inner_s.clone(), ref_t(SH, outer_s.clone())],
        vec![ret_blk(vec![assign_p(0, vec![], use_cp(1, vec![D, fld(0, inner_s.clone())]))])],
        &[Val::Ptr(ptr(1, 0))],
        cm_pair(),
    );
    assert_eq!(
        expect_ret(copy_read).0,
        Val::Tuple(vec![Val::Array(vec![Val::u32(10), Val::u32(20)])])
    );

    let overlap = run_v2(
        2,
        vec![
            Ty::Unit,
            Ty::RawPtr { mutability: SH, pointee: Box::new(outer_s) },
            Ty::RawPtr { mutability: MT, pointee: Box::new(inner_s.clone()) },
        ],
        vec![ret_blk(vec![assign_p(2, vec![D], use_cp(1, vec![D, fld(0, inner_s)]))])],
        &[Val::Ptr(ptr(1, 0)), Val::Ptr(ptr(1, 0))],
        cm_pair(),
    );
    expect_fault(overlap, FaultKind::Undefined, None);
}
