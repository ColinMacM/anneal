// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Profile v2 `ProjectionElem::{Index, ConstantIndex}`
//! reads, writes, borrows, copy-overlap hazards, projected discriminants,
//! projected drops, and multi-frame intra-crate `Call` / `CallNe` / `CallVia`
//! / `Return`.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallVia, CallerMemory, ConstLit,
    CoreCallOp, EvalConfig, FaultKind, IntTy, IntWidth, Mutability, Operand, Outcome,
    PanicStrategy, Place, Program, ProjectionElem, PtrVal, RodataByte, Rvalue, Scope, Statement,
    StructLayout, StructTy, TargetEndian, TerminalOut, Terminator, Ty, UbClass, UnwindAction, Val,
    body_call_admitted_v2, body_has_nested_ref_signature_v2, encode_val, eval_body_with_caller_mem,
    is_supported_v2_local_ty, validate_body_entry,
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
fn raw_t(m: Mutability, pt: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(pt) }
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
fn use_u32(v: u128) -> Rvalue {
    Rvalue::Use {
        operand: Operand::Constant { ty: U32, lit: ConstLit::Scalar { bits: v } },
        with_retag: false,
    }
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
            &[sl.clone(), Val::u32(0)],
            cm(SH),
        ),
        FaultKind::Unsupported,
        None,
    );

    // Mutable slice write via Index and ConstantIndex(from_end), plus
    // shared-ref write UB.
    let (rv, ret_cm) = expect_ret(run_v2(
        2,
        vec![U32, ref_t(MT, sl_t(U32)), USIZE],
        vec![ret_blk(vec![
            assign_p(1, vec![D, idx_e(2)], use_u32(77)),
            assign_p(1, vec![D, cidx(1, 3, true)], use_u32(88)),
            assign_p(0, vec![], use_cp(1, vec![D, cidx(1, 3, true)])),
        ])],
        &[sl.clone(), Val::usize_val(1)],
        cm(MT),
    ));
    assert_eq!(rv, Val::u32(88));
    assert_eq!(ret_cm.allocations[0].bytes, u32_bytes(&[10, 77, 88]));

    expect_fault(
        run_v2(
            2,
            vec![Ty::Unit, ref_t(SH, sl_t(U32)), USIZE],
            vec![ret_blk(vec![assign_p(1, vec![D, idx_e(2)], use_u32(5))])],
            &[sl.clone(), Val::usize_val(0)],
            cm(MT),
        ),
        FaultKind::Undefined,
        None,
    );

    // Borrow `&(*s)[i]` and `&raw const (*p)[i]` and read through the pointer.
    let borrow = |is_raw, idx_v| {
        let p = Place { local: 1, projection: vec![D, idx_e(2)] };
        let (sl_ty, el_ty, rv) = if is_raw {
            (raw_t(SH, sl_t(U32)), raw_t(SH, U32), Rvalue::AddressOf { mutability: SH, place: p })
        } else {
            (ref_t(SH, sl_t(U32)), ref_t(SH, U32), Rvalue::Ref { mutability: SH, place: p })
        };
        run_v2(
            2,
            vec![U32, sl_ty, USIZE, el_ty],
            vec![ret_blk(vec![assign_p(3, vec![], rv), assign_p(0, vec![], use_cp(3, vec![D]))])],
            &[sl.clone(), Val::usize_val(idx_v)],
            cm(SH),
        )
    };
    assert_eq!(expect_ret(borrow(false, 2)).0, Val::u32(30));
    assert_eq!(expect_ret(borrow(true, 1)).0, Val::u32(20));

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
fn struct_array_immediate_memory_drop_and_index_clobber_hazards() {
    let run_0 = |tys, stmts, args: &[Val]| {
        run_v2(args.len(), tys, vec![ret_blk(stmts)], args, CallerMemory::default())
    };
    let a3 = arr_t(U32, 3);
    let s3 = wrap_s(10, 12, 2, a3.clone());
    let s_val = Val::Tuple(vec![Val::Array(vec![Val::u32(4), Val::u32(5), Val::u32(6)])]);

    // Immediate & promoted indirect `s.0[i]` writes and `min_length` UB.
    let imm_ok = run_0(
        vec![U32, s3.clone(), USIZE],
        vec![
            assign_p(1, vec![fld(0, a3.clone()), idx_e(2)], use_u32(99)),
            assign_p(0, vec![], use_cp(1, vec![fld(0, a3.clone()), cidx(2, 3, true)])),
        ],
        &[s_val.clone(), Val::usize_val(1)],
    );
    assert_eq!(expect_ret(imm_ok).0, Val::u32(99));
    let mut_ok = run_0(
        vec![U32, s3.clone(), USIZE, ref_t(MT, s3.clone())],
        vec![
            assign_p(3, vec![], Rvalue::Ref { mutability: MT, place: Place::local(1) }),
            assign_p(3, vec![D, fld(0, a3.clone()), idx_e(2)], use_u32(42)),
            assign_p(0, vec![], use_cp(1, vec![fld(0, a3.clone()), cidx(1, 3, true)])),
        ],
        &[s_val.clone(), Val::usize_val(2)],
    );
    assert_eq!(expect_ret(mut_ok).0, Val::u32(42));
    expect_fault(
        run_0(
            vec![Ty::Unit, s3],
            vec![assign_p(1, vec![fld(0, a3), cidx(0, 4, false)], use_u32(1))],
            std::slice::from_ref(&s_val),
        ),
        FaultKind::Undefined,
        None,
    );

    // Unsupported Downcast destination fails closed at place_static_ty_v2.
    expect_fault(
        run_0(
            vec![Ty::Unit, Ty::Option { elem: Box::new(U32) }],
            vec![assign_p(
                1,
                vec![ProjectionElem::Downcast { variant_idx: 1 }, fld(0, U32)],
                use_u32(1),
            )],
            &[Val::OptionVal(Some(Box::new(Val::u32(0))))],
        ),
        FaultKind::Unsupported,
        None,
    );

    // Overlapping vs disjoint indexed memory-copy hazard (`ImmProjStepV2`).
    let pair_s = Ty::Struct(StructTy {
        layout: StructLayout { id: 12, size: 8, align_log2: 2, field_offsets: vec![0, 4] },
        fields: vec![U32, Ty::Int(IntTy { width: IntWidth::I8, signed: false })],
    });
    let pa2 = arr_t(pair_s.clone(), 2);
    let wrap_pa = wrap_s(13, 16, 2, pa2.clone());
    let (pv0, pv1) =
        (Val::Tuple(vec![Val::u32(1), Val::u8(2)]), Val::Tuple(vec![Val::u32(3), Val::u8(4)]));
    let wp_val = Val::Tuple(vec![Val::Array(vec![pv0, pv1.clone()])]);
    expect_fault(
        run_0(
            vec![Ty::Unit, wrap_pa.clone(), USIZE],
            vec![assign_p(
                1,
                vec![fld(0, pa2.clone()), idx_e(2)],
                use_cp(1, vec![fld(0, pa2.clone()), cidx(0, 2, false)]),
            )],
            &[wp_val.clone(), Val::usize_val(0)],
        ),
        FaultKind::Undefined,
        None,
    );
    let copy_ok = run_0(
        vec![pair_s, wrap_pa, USIZE],
        vec![
            assign_p(
                1,
                vec![fld(0, pa2.clone()), idx_e(2)],
                use_cp(1, vec![fld(0, pa2.clone()), cidx(1, 2, false)]),
            ),
            assign_p(0, vec![], use_cp(1, vec![fld(0, pa2), cidx(0, 2, false)])),
        ],
        &[wp_val, Val::usize_val(0)],
    );
    assert_eq!(expect_ret(copy_ok).0, pv1);

    // Disjoint live Index local inside AggregateTuple succeeds cleanly.
    let pair_ub = Ty::OverflowPair(IntTy { width: IntWidth::Isize, signed: false });
    let ab2 = arr_t(Ty::Bool, 2);
    let sb = wrap_s(14, 2, 0, ab2.clone());
    let sb_val = Val::Tuple(vec![Val::Array(vec![Val::Bool(false), Val::Bool(true)])]);
    let agg_ok = run_0(
        vec![pair_ub, sb, USIZE],
        vec![assign_p(
            0,
            vec![],
            Rvalue::AggregateTuple {
                fields: vec![
                    Operand::Constant { ty: USIZE, lit: ConstLit::Scalar { bits: 7 } },
                    Operand::Copy { local: 1, projection: vec![fld(0, ab2), idx_e(2)] },
                ],
            },
        )],
        &[sb_val, Val::usize_val(1)],
    );
    assert_eq!(expect_ret(agg_ok).0, Val::Tuple(vec![Val::usize_val(7), Val::Bool(true)]));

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
    // before faulting `Undefined` (`Step/RvaluesV2.lean evalRvalueV2`).
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let s_u32 = wrap_s(12, 4, 2, U32);
    let raw_s = Ty::RawPtr { mutability: MT, pointee: Box::new(s_u32.clone()) };
    let stmts = vec![
        assign_p(3, vec![], Rvalue::AddressOf { mutability: MT, place: Place::local(1) }),
        assign_p(2, vec![], use_cp(1, vec![fld(0, U32)])),
    ];
    for (dst_ty, want) in [(u8_ty.clone(), FaultKind::Unsupported), (U32, FaultKind::Undefined)] {
        let out = run_v2(
            0,
            vec![Ty::Unit, s_u32.clone(), dst_ty, raw_s.clone()],
            vec![ret_blk(stmts.clone())],
            &[],
            CallerMemory::default(),
        );
        expect_fault(out, want, None);
    }

    // Aggregate hazard loop fails closed on unresolved operands regardless of
    // operand position (`Step/AssignV2.lean:973-975`).
    let no_prov = PtrVal { alloc_id: None, offset_bytes: 1, width: IntWidth::Isize };
    let zst_s = wrap_s(13, 0, 0, Ty::Unit);
    let cm0 = CallerMemory::default();
    let cm_u = CallerMemory { allocations: vec![alloc(1, 0, SH, vec![])] };
    let tup_uu = Ty::Tuple { fields: vec![u8_ty.clone(), Ty::Unit] };
    let tup_z = Ty::Tuple { fields: vec![zst_s.clone(), u8_ty.clone()] };
    let cp_u8 = Operand::Copy { local: 1, projection: vec![] };
    let cp_deref = Operand::Copy { local: 2, projection: vec![D] };
    for (u8_first, pt, tup, pv, cm, ok) in [
        (true, Ty::Unit, tup_uu.clone(), no_prov, cm0.clone(), false),
        (false, zst_s, tup_z, no_prov, cm0, false),
        (true, Ty::Unit, tup_uu, ptr(1, 0), cm_u, true),
    ] {
        let fields = if u8_first {
            vec![cp_u8.clone(), cp_deref.clone()]
        } else {
            vec![cp_deref.clone(), cp_u8.clone()]
        };
        let out = run_v2(
            2,
            vec![Ty::Unit, u8_ty.clone(), raw_t(SH, pt), tup],
            vec![ret_blk(vec![assign_p(3, vec![], Rvalue::AggregateTuple { fields })])],
            &[Val::u8(5), Val::Ptr(pv)],
            cm,
        );
        if ok {
            assert_eq!(expect_ret(out).0, Val::Unit);
        } else {
            expect_fault(out, FaultKind::Unsupported, None);
        }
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

    // Struct-field deref write `(*p).0 = 77` updates moved-byte tracking.
    let pair_val = Val::Tuple(vec![Val::u32(10), Val::u32(20)]);
    let mv_wr = |ri| {
        let mv = Rvalue::Use {
            operand: Operand::Move { local: 1, projection: vec![] },
            with_retag: false,
        };
        run_v2(
            1,
            vec![U32, pair_s.clone(), ref_t(MT, pair_s.clone()), pair_s.clone()],
            vec![ret_blk(vec![
                assign_p(2, vec![], Rvalue::Ref { mutability: MT, place: Place::local(1) }),
                assign_p(3, vec![], mv),
                assign_p(2, vec![D, fld(0, U32)], use_u32(77)),
                assign_p(0, vec![], use_cp(2, vec![D, fld(ri, U32)])),
            ])],
            std::slice::from_ref(&pair_val),
            CallerMemory::default(),
        )
    };
    assert_eq!(expect_ret(mv_wr(0)).0, Val::u32(77));
    expect_fault(mv_wr(1), FaultKind::Undefined, Some(UbClass::MoveDeinitLocalRead));

    // `&mut` borrow of a niche enum's untagged field admits `bool` and fails on
    // `u8`.
    let u8_it = IntTy { width: IntWidth::I8, signed: false };
    let u8_ty = Ty::Int(u8_it);
    let try_niche = |ft: Ty| {
        use anneal_mir_eval::{AdtEnumLayout, AdtEnumTy, AdtTagEncoding};
        let l = AdtEnumLayout {
            id: 90,
            size: 1,
            align_log2: 0,
            tag_offset: 0,
            tag: u8_it,
            discr: u8_it,
            encoding: AdtTagEncoding::Niche { untagged: 0, first: 1, last: 1, start: 255 },
            tag_valid_start: 0,
            tag_valid_end: 254,
            discriminants: vec![0, 1],
        };
        let v1 = Ty::Struct(StructTy {
            layout: StructLayout { id: 92, size: 1, align_log2: 0, field_offsets: vec![] },
            fields: vec![],
        });
        let en = Ty::AdtEnum(Box::new(AdtEnumTy {
            layout: l,
            local: true,
            variants: vec![wrap_s(91, 1, 0, ft.clone()), v1],
        }));
        let pl = Place {
            local: 1,
            projection: vec![D, ProjectionElem::Downcast { variant_idx: 0 }, fld(0, ft.clone())],
        };
        run_v2(
            1,
            vec![ft.clone(), ref_t(MT, en), ref_t(MT, ft)],
            vec![ret_blk(vec![
                assign_p(2, vec![], Rvalue::Ref { mutability: MT, place: pl }),
                assign_p(0, vec![], use_cp(2, vec![D])),
            ])],
            &[Val::Ptr(ptr(1, 0))],
            CallerMemory {
                allocations: vec![alloc(1, 0, MT, vec![AllocByte::Init { byte: 1, prov: None }])],
            },
        )
    };
    assert_eq!(expect_ret(try_niche(Ty::Bool)).0, Val::Bool(true));
    expect_fault(try_niche(u8_ty.clone()), FaultKind::Unsupported, None);

    // `AddressOf` refuses promoting pointer-bearing locals (`&raw const _1.1`).
    let raw_u8 = raw_t(SH, u8_ty.clone());
    let pt = Ty::Tuple { fields: vec![raw_u8.clone(), u8_ty.clone()] };
    let val = Val::Tuple(vec![Val::Ptr(ptr(2, 0)), Val::u8(1)]);
    let cm2 = CallerMemory {
        allocations: vec![alloc(2, 0, SH, vec![AllocByte::Init { byte: 9, prov: None }])],
    };
    let Outcome::Fault(f) = run_v2(
        1,
        vec![Ty::Unit, pt, raw_u8],
        vec![ret_blk(vec![assign_p(
            2,
            vec![],
            Rvalue::AddressOf {
                mutability: SH,
                place: Place { local: 1, projection: vec![fld(1, u8_ty)] },
            },
        )])],
        &[val],
        cm2,
    ) else {
        panic!("expected AddressOf Unsupported fault")
    };
    assert!(
        f.kind == FaultKind::Unsupported
            && f.reason == "unsupported AddressOf place projection in Profile v2"
    );
}

fn b_of(ac: usize, tys: Vec<Ty>, blks: Vec<Block>) -> Body {
    Body { arg_count: ac, is_unsafe: false, local_tys: tys, blocks: blks, identity: "t::f".into() }
}
fn blk(s: Vec<Statement>, t: Terminator) -> Block {
    Block { statements: s, terminator: t, cleanup: false }
}
fn c1(ac: usize, tys: Vec<Ty>, s: Vec<Statement>, t: Terminator) -> Body {
    b_of(ac, tys, vec![blk(s, t), ret_blk(vec![])])
}
fn set(l: u32, rv: Rvalue) -> Statement {
    assign_p(l, vec![], rv)
}
fn cp(l: u32) -> Operand {
    Operand::Copy { local: l, projection: vec![] }
}
fn mv(l: u32) -> Operand {
    Operand::Move { local: l, projection: vec![] }
}
fn cu32(v: u128) -> Operand {
    Operand::Constant { ty: U32, lit: ConstLit::Scalar { bits: v } }
}
fn rl(m: Mutability, l: u32) -> Rvalue {
    Rvalue::Ref { mutability: m, place: Place::local(l) }
}
fn bin(op: BinOp, left: Operand, right: Operand) -> Rvalue {
    Rvalue::Binary { op, left, right }
}
fn ct(callee: u32, args: Vec<Operand>, dst_local: u32, target: Option<u32>) -> Terminator {
    let (dst_projection, unwind) = (vec![], UnwindAction::Continue);
    Terminator::Call { callee, args, dst_local, dst_projection, target, unwind }
}
fn run_p(mut bodies: Vec<Body>, args: &[Val], cm: CallerMemory) -> Outcome {
    bodies.iter_mut().enumerate().for_each(|(i, b)| b.identity = format!("t::f{i}"));
    let p = Program {
        scope: Scope::Crate,
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    };
    eval_body_with_caller_mem(&p, 0, args, cm, 256, &EvalConfig::profile_v2(LE)).outcome
}
fn ok_v(bs: Vec<Body>, args: &[Val], cm: CallerMemory) -> Val {
    expect_ret(run_p(bs, args, cm)).0
}

#[test]
fn profile_v2_multi_frame_call_call_ne_recursion_and_caller_mem() {
    let (bx, empty) = (Ty::Box { pointee: Box::new(U32) }, CallerMemory::default());
    let (r_sh, r_mt) = (ref_t(SH, U32), ref_t(MT, U32));
    // 1. CallerMemory isolation: mutate caller_mem `&mut u32`, promote callee
    //    stack local (stays excluded), return fresh heap `Box<u32>`.
    let (op, dst, target, unwind) =
        (CoreCallOp::BoxNew { pointee: U32 }, Place::local(0), Some(1), UnwindAction::Continue);
    let bnew = Terminator::CoreCall {
        op,
        args: vec![Operand::Copy { local: 2, projection: vec![D] }],
        dst,
        target,
        unwind,
    };
    let s1 = vec![assign_p(1, vec![D], use_u32(77)), set(3, use_u32(99)), set(4, rl(SH, 3))];
    let bm = c1(2, vec![bx.clone(), r_mt.clone(), r_sh.clone(), U32, r_sh.clone()], s1, bnew);
    let s0 = vec![set(2, use_u32(42)), set(3, rl(SH, 2))];
    let e0 = c1(1, vec![bx, r_mt, U32, r_sh.clone()], s0, ct(1, vec![cp(1), cp(3)], 0, Some(1)));
    let cm0 = CallerMemory { allocations: vec![alloc(1, 2, MT, u32_bytes(&[5]))] };
    let (rb, rcm) = expect_ret(run_p(vec![e0, bm], &[Val::Ptr(ptr(1, 0))], cm0));
    let Val::BoxPtr { ptr: bp, len: None } = rb else { panic!("expected BoxPtr") };
    let by = |id| rcm.allocations.iter().find(|a| a.alloc_id == id).unwrap().bytes.clone();
    let got = (rcm.allocations.len(), by(1), by(bp.alloc_id.unwrap()));
    assert_eq!(got, (2, u32_bytes(&[77]), u32_bytes(&[42])));

    // 2. Callee returns `&u32` into caller's stack local; caller reads it.
    let id_r = b_of(1, vec![r_sh.clone(); 2], vec![ret_blk(vec![set(0, use_cp(1, vec![]))])]);
    let cr0 = blk(vec![set(1, use_u32(123)), set(2, rl(SH, 1))], ct(1, vec![cp(2)], 3, Some(1)));
    let cr_blks = vec![cr0, ret_blk(vec![set(0, use_cp(3, vec![D]))])];
    let cr = b_of(0, vec![U32, U32, r_sh.clone(), r_sh], cr_blks);
    assert_eq!(ok_v(vec![cr, id_r], &[], empty.clone()), Val::u32(123));

    // 3. Recursive call: sum(4) == 10.
    let sw = Terminator::SwitchInt { operand: cp(1), targets: vec![(0, 1)], otherwise: 2 };
    let r2 = blk(vec![set(2, bin(BinOp::Sub, cp(1), cu32(1)))], ct(0, vec![cp(2)], 3, Some(3)));
    let r3 = ret_blk(vec![set(0, bin(BinOp::Add, cp(1), cp(3)))]);
    let rec =
        b_of(1, vec![U32; 4], vec![blk(vec![], sw), ret_blk(vec![set(0, use_u32(0))]), r2, r3]);
    assert_eq!(ok_v(vec![rec], &[Val::u32(4)], empty.clone()), Val::u32(10));

    // 4. CallNe negates bool return; non-bool return faults Unsupported.
    let eq_s = vec![set(0, bin(BinOp::Eq, cp(1), cp(2)))];
    let eq = b_of(2, vec![Ty::Bool, U32, U32], vec![ret_blk(eq_s)]);
    let ne_t = |args| {
        let (dst_local, dst_projection, target, unwind) =
            (0, vec![], Some(1), UnwindAction::Continue);
        Terminator::CallNe { eq_callee: 1, args, dst_local, dst_projection, target, unwind }
    };
    let ne = c1(2, vec![Ty::Bool, U32, U32], vec![], ne_t(vec![cp(1), cp(2)]));
    for (b, want) in [(5, false), (6, true)] {
        let got = ok_v(vec![ne.clone(), eq.clone()], &[Val::u32(5), Val::u32(b)], empty.clone());
        assert_eq!(got, Val::Bool(want));
    }
    let ret1 = b_of(0, vec![U32], vec![ret_blk(vec![set(0, use_u32(1))])]);
    let bne = c1(0, vec![U32], vec![], ne_t(vec![]));
    expect_fault(run_p(vec![bne, ret1], &[], empty), FaultKind::Unsupported, None);
}

#[test]
fn profile_v2_call_via_ref_partial_eq_and_box_clone() {
    let (r_sh, d_cp) = (ref_t(SH, U32), |l| Operand::Copy { local: l, projection: vec![D] });
    let via_t = |via, args| {
        let (dst_local, dst_projection, target, unwind) =
            (0, vec![], Some(1), UnwindAction::Continue);
        Terminator::CallVia { via, callee: 1, args, dst_local, dst_projection, target, unwind }
    };
    let eq_s = vec![set(0, bin(BinOp::Eq, d_cp(1), d_cp(2)))];
    let eq_r = b_of(2, vec![Ty::Bool, r_sh.clone(), r_sh.clone()], vec![ret_blk(eq_s)]);
    let rpe = |negate, im| {
        let (r1, r2) = (ref_t(im, U32), ref_t(SH, ref_t(im, U32)));
        let t = via_t(CallVia::RefPartialEq { negate }, vec![cp(3), cp(4)]);
        let st = vec![set(3, rl(SH, 1)), set(4, rl(SH, 2))];
        c1(2, vec![Ty::Bool, r1.clone(), r1, r2.clone(), r2], st, t)
    };
    let cm = CallerMemory {
        allocations: vec![
            alloc(1, 2, MT, u32_bytes(&[9])),
            alloc(2, 2, MT, u32_bytes(&[9])),
            alloc(3, 2, MT, u32_bytes(&[4])),
        ],
    };
    let (p1, p2, p3) = (Val::Ptr(ptr(1, 0)), Val::Ptr(ptr(2, 0)), Val::Ptr(ptr(3, 0)));
    for (neg, r, w) in [(false, p2.clone(), true), (true, p2.clone(), false), (true, p3, true)] {
        let got = ok_v(vec![rpe(neg, SH), eq_r.clone()], &[p1.clone(), r], cm.clone());
        assert_eq!(got, Val::Bool(w));
    }
    expect_fault(run_p(vec![rpe(false, MT), eq_r], &[p1, p2], cm), FaultKind::Unsupported, None);

    // BoxClone for sized Box<u32> (fresh distinct heap alloc) and ZST Box<()>.
    let bc_c = |pt: Ty| {
        let bt = Ty::Box { pointee: Box::new(pt.clone()) };
        let t = via_t(CallVia::BoxClone { pointee: pt }, vec![cp(1)]);
        c1(1, vec![bt.clone(), ref_t(SH, bt)], vec![], t)
    };
    let bx = Ty::Box { pointee: Box::new(U32) };
    let cl = b_of(1, vec![U32, r_sh], vec![ret_blk(vec![set(0, use_cp(1, vec![D]))])]);
    let bh = encode_val(LE, &bx, &Val::BoxPtr { ptr: ptr(2, 0), len: None }, true).unwrap();
    let cm_bc =
        CallerMemory { allocations: vec![alloc(1, 3, SH, bh), alloc(2, 2, MT, u32_bytes(&[55]))] };
    let (cv, rcm) = expect_ret(run_p(vec![bc_c(U32), cl], &[Val::Ptr(ptr(1, 0))], cm_bc));
    let Val::BoxPtr { ptr: cp_p, len: None } = cv else { panic!("expected BoxPtr") };
    let naid = cp_p.alloc_id.unwrap();
    assert_ne!(naid, 2);
    assert_eq!(
        rcm.allocations.iter().find(|a| a.alloc_id == naid).unwrap().bytes,
        u32_bytes(&[55])
    );

    let bu = Ty::Box { pointee: Box::new(Ty::Unit) };
    let clu = b_of(1, vec![Ty::Unit, ref_t(SH, Ty::Unit)], vec![ret_blk(vec![])]);
    let dang = PtrVal { alloc_id: None, offset_bytes: 1, width: IntWidth::Isize };
    let ub = encode_val(LE, &bu, &Val::BoxPtr { ptr: dang, len: None }, true).unwrap();
    let cm_u = CallerMemory { allocations: vec![alloc(1, 3, SH, ub)] };
    let got_u = ok_v(vec![bc_c(Ty::Unit), clu], &[Val::Ptr(ptr(1, 0))], cm_u);
    assert_eq!(got_u, Val::BoxPtr { ptr: dang, len: None });
}

#[test]
fn profile_v2_call_admission_uaf_and_aliasing_rejections() {
    let (empty, r_sh, r_mt) = (CallerMemory::default(), ref_t(SH, U32), ref_t(MT, U32));
    assert!(is_supported_v2_local_ty(&ref_t(SH, r_sh.clone())));
    assert!(is_supported_v2_local_ty(&ref_t(SH, r_mt.clone())));
    assert!(is_supported_v2_local_ty(&ref_t(SH, ref_t(SH, sl_t(U32)))));
    for bad in [
        ref_t(MT, r_sh.clone()),
        ref_t(MT, ref_t(SH, sl_t(U32))),
        ref_t(SH, ref_t(SH, r_sh.clone())),
        ref_t(SH, ref_t(SH, sl_t(raw_t(SH, U32)))),
        Ty::Option { elem: Box::new(ref_t(SH, r_sh.clone())) },
        arr_t(U32, 2),
        ref_t(SH, arr_t(U32, 2)),
        raw_t(SH, arr_t(U32, 2)),
    ] {
        assert!(!is_supported_v2_local_ty(&bad), "must reject {bad:?}");
    }

    let nsig = b_of(1, vec![Ty::Unit, ref_t(SH, r_sh.clone())], vec![ret_blk(vec![])]);
    assert!(body_has_nested_ref_signature_v2(&nsig));
    assert!(validate_body_entry(&nsig, &EvalConfig::profile_v2(LE)).is_err());
    let mut unsf = b_of(0, vec![Ty::Unit], vec![ret_blk(vec![])]);
    unsf.is_unsafe = true;
    let (cond, expected, msg, target, unwind) =
        (cu32(1), true, AssertKind::BoundsCheck, 1, UnwindAction::Continue);
    let ba_t = Terminator::Assert { cond, expected, msg, target, unwind };
    let bad_callees = [
        nsig,
        b_of(0, vec![Ty::Unit], vec![]),
        b_of(0, vec![Ty::Unit, r_sh.clone(), raw_t(SH, U32)], vec![ret_blk(vec![])]),
        c1(0, vec![Ty::Unit], vec![], ba_t),
    ];
    assert!(body_call_admitted_v2(&unsf));
    assert!(bad_callees.iter().all(|b| !body_call_admitted_v2(b)));

    // Escaping callee frame local ref -> UAF Undefined on callee Ret.
    let esc_s = vec![set(1, use_u32(7)), set(0, rl(SH, 1))];
    let esc = b_of(0, vec![r_sh.clone(), U32], vec![ret_blk(esc_s)]);
    let ec_b =
        vec![blk(vec![], ct(1, vec![], 1, Some(1))), ret_blk(vec![set(0, use_cp(1, vec![D]))])];
    let esc_c = b_of(0, vec![U32, r_sh.clone()], ec_b);
    expect_fault(run_p(vec![esc_c, esc], &[], empty.clone()), FaultKind::Undefined, None);

    // Dead dst (UB), move==dst, indirect args/dst (Unsupported).
    let id1 = b_of(1, vec![U32, U32], vec![ret_blk(vec![set(0, use_cp(1, vec![]))])]);
    let id2 = b_of(2, vec![U32; 3], vec![ret_blk(vec![set(0, use_cp(1, vec![]))])]);
    let ds = vec![Statement::StorageLive { local: 1 }, Statement::StorageDead { local: 1 }];
    let dead = c1(0, vec![Ty::Unit, U32], ds, ct(1, vec![cu32(1)], 1, Some(1)));
    let (u, c0) = (FaultKind::Undefined, |a| ct(1, a, 0, Some(1)));
    expect_fault(
        run_p(vec![dead, id1.clone()], &[], empty.clone()),
        u,
        Some(UbClass::DeadLocalAccess),
    );
    let u1 = c1(1, vec![U32, U32], vec![], ct(1, vec![mv(1)], 1, Some(1)));
    let u2 = c1(1, vec![U32, U32, r_sh.clone()], vec![set(2, rl(SH, 1))], c0(vec![mv(1)]));
    let u3 =
        c1(2, vec![U32, U32, U32, r_sh.clone()], vec![set(3, rl(SH, 1))], c0(vec![cp(1), mv(2)]));
    let u4 = c1(0, vec![U32, r_sh], vec![set(0, use_u32(1)), set(1, rl(SH, 0))], c0(vec![cu32(2)]));
    for (ca, cb, args) in [
        (u1, id1.clone(), vec![Val::u32(3)]),
        (u2, id1.clone(), vec![Val::u32(3)]),
        (u3, id2, vec![Val::u32(3), Val::u32(4)]),
        (u4, id1, vec![]),
    ] {
        expect_fault(run_p(vec![ca, cb], &args, empty.clone()), FaultKind::Unsupported, None);
    }

    // Overlapping `&mut` passed to callee AND returned from callee.
    let cm_m = CallerMemory { allocations: vec![alloc(1, 2, MT, u32_bytes(&[1]))] };
    let two_m = b_of(2, vec![Ty::Unit, r_mt.clone(), r_mt.clone()], vec![ret_blk(vec![])]);
    let reb = Rvalue::Ref { mutability: MT, place: Place { local: 1, projection: vec![D] } };
    let ala = c1(
        1,
        vec![Ty::Unit, r_mt.clone(), r_mt.clone()],
        vec![set(2, reb.clone())],
        c0(vec![cp(1), cp(2)]),
    );
    let arg_p = [Val::Ptr(ptr(1, 0))];
    expect_fault(
        run_p(vec![ala, two_m], &arg_p, cm_m.clone()),
        u,
        Some(UbClass::EntryInvalidRefArg),
    );
    let pm = Ty::Tuple { fields: vec![r_mt.clone(), r_mt.clone()] };
    let ral_s = vec![set(2, reb), set(0, Rvalue::AggregateTuple { fields: vec![cp(1), cp(2)] })];
    let ral = b_of(1, vec![pm.clone(), r_mt.clone(), r_mt.clone()], vec![ret_blk(ral_s)]);
    let alr = c1(1, vec![pm, r_mt], vec![], c0(vec![cp(1)]));
    expect_fault(run_p(vec![alr, ral], &arg_p, cm_m), u, Some(UbClass::OverlappingMutRefsReturned));

    // Argument evaluation precedes callee parameter-type checking
    // (`Step/CallsTermV2.lean:740` `evalCallV2`): an uninitialized local whose
    // type disagrees with the callee parameter faults `Undefined`
    // (`UninitLocalRead`), whereas an initialized mismatched argument faults
    // `Unsupported`.
    let callee_u32 = b_of(1, vec![U32, U32], vec![ret_blk(vec![set(0, use_cp(1, vec![]))])]);
    let uninit_mismatch = c1(0, vec![U32, Ty::Bool], vec![], c0(vec![cp(1)]));
    expect_fault(
        run_p(vec![uninit_mismatch, callee_u32.clone()], &[], empty.clone()),
        u,
        Some(UbClass::UninitLocalRead),
    );
    let init_mismatch = c1(
        0,
        vec![U32, Ty::Bool],
        vec![set(
            1,
            Rvalue::Use {
                operand: Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 1 } },
                with_retag: false,
            },
        )],
        c0(vec![cp(1)]),
    );
    expect_fault(run_p(vec![init_mismatch, callee_u32], &[], empty), FaultKind::Unsupported, None);
}

#[test]
fn copy_deref_of_nested_ref_enforces_inner_validity() {
    let tu8 = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let c7 = Operand::Constant { ty: tu8.clone(), lit: ConstLit::Scalar { bits: 7 } };
    let deref_cp = Operand::Copy { local: 3, projection: vec![D] };
    let deref_mv = Operand::Move { local: 3, projection: vec![D] };
    let empty = CallerMemory::default();

    for inner_mut in [SH, MT] {
        let r1 = ref_t(inner_mut, tu8.clone());
        let r2 = ref_t(SH, r1.clone());
        let tys = vec![Ty::Unit, tu8.clone(), r1.clone(), r2, r1];
        let mk_base = |dead_inner: bool| {
            let mut s = vec![
                Statement::StorageLive { local: 1 },
                assign_p(1, vec![], Rvalue::Use { operand: c7.clone(), with_retag: false }),
                assign_p(2, vec![], Rvalue::Ref { mutability: inner_mut, place: Place::local(1) }),
                assign_p(3, vec![], Rvalue::Ref { mutability: SH, place: Place::local(2) }),
            ];
            if dead_inner {
                s.push(Statement::StorageDead { local: 1 });
            }
            s
        };

        // `Use(copy (*_3))` and `UseRetag(copy (*_3))` both fault `Undefined`
        // when the inner referent is dead, and return `Unit` when alive
        // (`Step/RvaluesV2.lean:929-952`).
        for rval in [
            Rvalue::Use { operand: deref_cp.clone(), with_retag: false },
            Rvalue::UseRetag { operand: deref_cp.clone() },
        ] {
            let mut dead_s = mk_base(true);
            dead_s.push(assign_p(4, vec![], rval.clone()));
            expect_fault(
                run_v2(0, tys.clone(), vec![ret_blk(dead_s)], &[], empty.clone()),
                FaultKind::Undefined,
                None,
            );
            let mut live_s = mk_base(false);
            live_s.push(assign_p(4, vec![], rval));
            let (ret, _) =
                expect_ret(run_v2(0, tys.clone(), vec![ret_blk(live_s)], &[], empty.clone()));
            assert_eq!(ret, Val::Unit);
        }

        // `Move` through a dereference projection stays `Unsupported` for both
        // `Use` and `UseRetag` (`Step/PlacesV2.lean` `readPlaceV2`).
        for mv_rv in [
            Rvalue::Use { operand: deref_mv.clone(), with_retag: false },
            Rvalue::UseRetag { operand: deref_mv.clone() },
        ] {
            let mut mv_s = mk_base(false);
            mv_s.push(assign_p(4, vec![], mv_rv));
            expect_fault(
                run_v2(0, tys.clone(), vec![ret_blk(mv_s)], &[], empty.clone()),
                FaultKind::Unsupported,
                None,
            );
        }
    }

    // Deinitializing the inner referent via move also faults `Undefined` on
    // `Use(copy (*_3))`.
    let r1 = ref_t(SH, tu8.clone());
    let r2 = ref_t(SH, r1.clone());
    let uninit_s = vec![
        assign_p(1, vec![], Rvalue::Use { operand: c7, with_retag: false }),
        assign_p(2, vec![], Rvalue::Ref { mutability: SH, place: Place::local(1) }),
        assign_p(3, vec![], Rvalue::Ref { mutability: SH, place: Place::local(2) }),
        assign_p(
            5,
            vec![],
            Rvalue::Use {
                operand: Operand::Move { local: 1, projection: vec![] },
                with_retag: false,
            },
        ),
        assign_p(4, vec![], Rvalue::Use { operand: deref_cp, with_retag: false }),
    ];
    expect_fault(
        run_v2(
            0,
            vec![Ty::Unit, tu8.clone(), r1.clone(), r2, r1, tu8],
            vec![ret_blk(uninit_s)],
            &[],
            empty,
        ),
        FaultKind::Undefined,
        None,
    );
}

#[test]
fn profile_v2_multi_frame_unwind_cleanup_and_box_clone_retirement() {
    let (r_sh, r_mt) = (ref_t(SH, U32), ref_t(MT, U32));
    let cfalse = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
    let panic_assert = |uw| Terminator::Assert {
        cond: cfalse.clone(),
        expected: true,
        msg: AssertKind::BoundsCheck,
        target: 1,
        unwind: uw,
    };
    let cleanup_blk = |stmts, term| Block { statements: stmts, terminator: term, cleanup: true };
    let call_uw = |callee, args, dst_local, uw| Terminator::Call {
        callee,
        args,
        dst_local,
        dst_projection: vec![],
        target: Some(1),
        unwind: uw,
    };

    // Callee panics into its cleanup block, writes caller_mem &mut u32 = 33,
    // executes UnwindResume (deallocating callee locals), then caller runs its
    // cleanup block writing 77 and finishes via UnwindResume -> Unwound.
    let callee = b_of(
        1,
        vec![Ty::Unit, r_mt.clone(), U32],
        vec![
            blk(vec![set(2, use_u32(11))], panic_assert(UnwindAction::Cleanup { block: 2 })),
            ret_blk(vec![]),
            cleanup_blk(vec![assign_p(1, vec![D], use_u32(33))], Terminator::UnwindResume),
        ],
    );
    let caller = b_of(
        1,
        vec![Ty::Unit, r_mt],
        vec![
            blk(vec![], call_uw(1, vec![cp(1)], 0, UnwindAction::Cleanup { block: 2 })),
            ret_blk(vec![]),
            cleanup_blk(vec![assign_p(1, vec![D], use_u32(77))], Terminator::UnwindResume),
        ],
    );
    let cm = CallerMemory { allocations: vec![alloc(1, 2, MT, u32_bytes(&[5]))] };
    let Outcome::Returned(TerminalOut::Unwound { caller_mem }) =
        run_p(vec![caller.clone(), callee.clone()], &[Val::Ptr(ptr(1, 0))], cm.clone())
    else {
        panic!("expected multi-frame Unwound");
    };
    assert_eq!(caller_mem.allocations.len(), 1);
    assert_eq!(caller_mem.allocations[0].bytes, u32_bytes(&[77]));

    // Under -Cpanic=abort, a Call with UnwindAction::Cleanup fails closed.
    let mut bodies_abort = vec![caller, callee];
    bodies_abort.iter_mut().enumerate().for_each(|(i, b)| b.identity = format!("t::a{i}"));
    let p_abort = Program {
        scope: Scope::Crate,
        bodies: bodies_abort,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    };
    let abort_out = eval_body_with_caller_mem(
        &p_abort,
        0,
        &[Val::Ptr(ptr(1, 0))],
        cm,
        64,
        &EvalConfig::profile_v2(LE),
    )
    .outcome;
    assert!(matches!(abort_out, Outcome::Fault(f) if f.kind == FaultKind::Unsupported));

    // Caller UnwindAction::{Terminate, Unreachable} on callee Continue unwind.
    let panicking_callee = c1(0, vec![Ty::Unit], vec![], panic_assert(UnwindAction::Continue));
    let call_term = c1(0, vec![Ty::Unit], vec![], call_uw(1, vec![], 0, UnwindAction::Terminate));
    assert!(matches!(
        run_p(vec![call_term, panicking_callee.clone()], &[], CallerMemory::default()),
        Outcome::Aborted { .. }
    ));
    let call_unreach =
        c1(0, vec![Ty::Unit], vec![], call_uw(1, vec![], 0, UnwindAction::Unreachable));
    expect_fault(
        run_p(vec![call_unreach, panicking_callee], &[], CallerMemory::default()),
        FaultKind::Undefined,
        None,
    );

    // CallVia::BoxClone unwinding from T::clone retires the pending heap buffer
    // before propagating to caller's UnwindAction.
    let bx = Ty::Box { pointee: Box::new(U32) };
    let bc_panic_callee =
        b_of(1, vec![U32, r_sh], vec![blk(vec![], panic_assert(UnwindAction::Continue))]);
    let bc_caller = b_of(
        1,
        vec![bx.clone(), ref_t(SH, bx.clone())],
        vec![
            blk(
                vec![],
                Terminator::CallVia {
                    via: CallVia::BoxClone { pointee: U32 },
                    callee: 1,
                    args: vec![cp(1)],
                    dst_local: 0,
                    dst_projection: vec![],
                    target: Some(1),
                    unwind: UnwindAction::Cleanup { block: 2 },
                },
            ),
            ret_blk(vec![]),
            cleanup_blk(vec![], Terminator::UnwindResume),
        ],
    );
    let bh = encode_val(LE, &bx, &Val::BoxPtr { ptr: ptr(2, 0), len: None }, true).unwrap();
    let cm_bc =
        CallerMemory { allocations: vec![alloc(1, 3, SH, bh), alloc(2, 2, MT, u32_bytes(&[55]))] };
    let Outcome::Returned(TerminalOut::Unwound { caller_mem: bc_cm }) =
        run_p(vec![bc_caller, bc_panic_callee.clone()], &[Val::Ptr(ptr(1, 0))], cm_bc.clone())
    else {
        panic!("expected BoxClone unwind cleanup -> Unwound");
    };
    assert_eq!(bc_cm.allocations.len(), 2);

    // Sized & ZST BoxClone unwind retire any heap buffer and reset dst_local.
    let mk_bc_uw = |pt: Ty, cl_stmts| {
        let box_t = Ty::Box { pointee: Box::new(pt.clone()) };
        b_of(
            1,
            vec![box_t.clone(), ref_t(SH, box_t)],
            vec![
                blk(
                    vec![],
                    Terminator::CallVia {
                        via: CallVia::BoxClone { pointee: pt },
                        callee: 1,
                        args: vec![cp(1)],
                        dst_local: 0,
                        dst_projection: vec![],
                        target: Some(1),
                        unwind: UnwindAction::Cleanup { block: 2 },
                    },
                ),
                ret_blk(vec![]),
                cleanup_blk(cl_stmts, Terminator::UnwindResume),
            ],
        )
    };
    expect_fault(
        run_p(
            vec![mk_bc_uw(U32, vec![set(0, use_cp(0, vec![]))]), bc_panic_callee],
            &[Val::Ptr(ptr(1, 0))],
            cm_bc,
        ),
        FaultKind::Undefined,
        Some(UbClass::UninitLocalRead),
    );
    let bu = Ty::Box { pointee: Box::new(Ty::Unit) };
    let dang = PtrVal { alloc_id: None, offset_bytes: 1, width: IntWidth::Isize };
    let ub = encode_val(LE, &bu, &Val::BoxPtr { ptr: dang, len: None }, true).unwrap();
    let cm_u = CallerMemory { allocations: vec![alloc(1, 3, SH, ub)] };
    let bu_callee = b_of(
        1,
        vec![Ty::Unit, ref_t(SH, Ty::Unit)],
        vec![blk(vec![], panic_assert(UnwindAction::Continue))],
    );
    let Outcome::Returned(TerminalOut::Unwound { caller_mem: bu_cm }) =
        run_p(vec![mk_bc_uw(Ty::Unit, vec![]), bu_callee], &[Val::Ptr(ptr(1, 0))], cm_u)
    else {
        panic!("expected ZST BoxClone unwind -> Unwound");
    };
    assert_eq!(bu_cm.allocations.len(), 1);

    // 3-frame unwind (`root Cleanup -> mid Continue -> leaf Continue`),
    // 2-frame `Continue -> Continue -> Unwound`, non-root CoreCall/PanicAbort,
    // and intra-crate `unsafe fn` calls (`#950`).
    let mid = b_of(
        0,
        vec![Ty::Unit, U32, U32],
        vec![
            blk(vec![set(1, use_u32(9))], call_uw(2, vec![], 2, UnwindAction::Continue)),
            ret_blk(vec![]),
        ],
    );
    let leaf_core = b_of(
        0,
        vec![U32, Ty::Option { elem: Box::new(U32) }],
        vec![
            blk(
                vec![set(
                    1,
                    Rvalue::AggregateOption { variant_idx: 0, inner_ty: U32, payload: None },
                )],
                Terminator::CoreCall {
                    op: CoreCallOp::OptionUnwrap { inner: U32 },
                    args: vec![cp(1)],
                    dst: Place::local(0),
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            ),
            ret_blk(vec![]),
        ],
    );
    let root3 = b_of(
        0,
        vec![Ty::Unit],
        vec![
            blk(vec![], call_uw(1, vec![], 0, UnwindAction::Cleanup { block: 2 })),
            ret_blk(vec![]),
            cleanup_blk(vec![], Terminator::UnwindResume),
        ],
    );
    assert!(matches!(
        run_p(vec![root3, mid, leaf_core], &[], CallerMemory::default()),
        Outcome::Returned(TerminalOut::Unwound { .. })
    ));

    let leaf_pabort = b_of(
        0,
        vec![Ty::Never],
        vec![blk(
            vec![],
            Terminator::CoreCall {
                op: CoreCallOp::PanicAbort,
                args: vec![Operand::Constant {
                    ty: ref_t(SH, Ty::Str),
                    lit: ConstLit::RodataRef {
                        bytes: b"boom".iter().map(|&byte| RodataByte::Init { byte }).collect(),
                        align_log2: 0,
                        offset_bytes: 0,
                        slice_len: Some(4),
                    },
                }],
                dst: Place::local(0),
                target: None,
                unwind: UnwindAction::Continue,
            },
        )],
    );
    let root_cont =
        c1(0, vec![Ty::Unit, Ty::Never], vec![], call_uw(1, vec![], 1, UnwindAction::Continue));
    assert!(matches!(
        run_p(vec![root_cont, leaf_pabort], &[], CallerMemory::default()),
        Outcome::Returned(TerminalOut::Unwound { .. })
    ));

    let mut unsf_callee = b_of(1, vec![U32, U32], vec![ret_blk(vec![set(0, use_cp(1, vec![]))])]);
    unsf_callee.is_unsafe = true;
    let safe_caller = c1(1, vec![U32, U32], vec![], ct(1, vec![cp(1)], 0, Some(1)));
    assert_eq!(
        ok_v(vec![safe_caller, unsf_callee], &[Val::u32(41)], CallerMemory::default()),
        Val::u32(41)
    );
}
