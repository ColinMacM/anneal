// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use super::*;

#[test]
fn call_sysroot_call_and_unchecked_arith_validation() {
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });
    let isize_discr = IntTy {
        width: IntWidth::Isize,
        signed: true,
    };
    let enum_a = EnumTy::try_new(303, isize_discr, EnumTagRepr::ZeroSized, vec![0]).unwrap();
    let enum_ty = Ty::Enum(enum_a);

    // Unchecked integer arithmetic admits matching IntTy
    // operands/destination.
    for op in [
        BinOp::AddUnchecked,
        BinOp::SubUnchecked,
        BinOp::MulUnchecked,
    ] {
        assert!(Body::try_new(
            2,
            false,
            vec![u16_ty.clone(), u16_ty.clone(), u16_ty.clone()],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Binary {
                        op,
                        left: Operand::Copy { local: 1 },
                        right: Operand::Copy { local: 2 },
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            format!("rust-path-v1::unchecked_{op:?}"),
        )
        .is_ok());
    }

    // Duplicate Move operand or Move aliasing dst fails closed.
    let dup_move = Body::try_new(
        1,
        false,
        vec![u16_ty.clone(), u16_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::SysrootCall {
                    op: SysrootNumOp {
                        kind: SysrootNumKind::UncheckedAdd,
                        ty: IntTy {
                            width: IntWidth::I16,
                            signed: false,
                        },
                    },
                    args: vec![Operand::Move { local: 1 }, Operand::Move { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
                cleanup: false,
            },
        ],
        "rust-path-v1::dup_move".into(),
    )
    .unwrap_err();
    assert!(dup_move.contains("duplicate Move operand"), "{dup_move}");

    let alias_dst = Body::try_new(
        1,
        false,
        vec![u16_ty.clone(), u16_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::Call {
                    callee: 0,
                    args: vec![Operand::Move { local: 0 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
                cleanup: false,
            },
        ],
        "rust-path-v1::alias_dst".into(),
    )
    .unwrap_err();
    assert!(alias_dst.contains("aliases a Move operand"), "{alias_dst}");

    // Cross-body Program::try_new rejects oob callee, arity mismatch, and
    // argument/return type mismatch, while admitting matching signatures.
    let callee_body = Body::try_new(
        1,
        false,
        vec![enum_ty.clone(), enum_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Move { local: 1 },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::callee_enum".into(),
    )
    .unwrap();
    let caller_ok = Body::try_new(
        1,
        false,
        vec![enum_ty.clone(), enum_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::Call {
                    callee: 1,
                    args: vec![Operand::Copy { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
                cleanup: false,
            },
        ],
        "rust-path-v1::caller_ok".into(),
    )
    .unwrap();
    let prog_ok = Program::try_new(
        Scope::Crate {
            excluded_traits: BTreeSet::new(),
        },
        vec![caller_ok, callee_body.clone()],
    )
    .unwrap();
    let mut ids = BTreeSet::new();
    prog_ok.bodies()[0].collect_enum_ids(&mut ids);
    assert!(ids.contains(&303));

    let caller_bad_type = Body::try_new(
        1,
        false,
        vec![u32_ty.clone(), u32_ty],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::Call {
                    callee: 1,
                    args: vec![Operand::Copy { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
                cleanup: false,
            },
        ],
        "rust-path-v1::caller_bad_type".into(),
    )
    .unwrap();
    let mismatch = Program::try_new(
        Scope::Crate {
            excluded_traits: BTreeSet::new(),
        },
        vec![caller_bad_type, callee_body],
    )
        .unwrap_err();
    assert!(mismatch.contains("disagrees with callee"), "{mismatch}");
}

#[test]
fn array_eq_rejects_enum_elements() {
    let enum_ty = EnumTy::try_new(
        303,
        IntTy {
            width: IntWidth::I8,
            signed: false,
        },
        EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: false,
        }),
        vec![0, 1],
    )
    .unwrap();
    let arr_ty = Ty::Array {
        elem: Box::new(Ty::Enum(enum_ty.clone())),
        len: 2,
    };
    let ref_arr_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(arr_ty),
    };
    let err = Body::try_new(
        2,
        false,
        vec![Ty::Bool, ref_arr_ty.clone(), ref_arr_ty],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::ArrayEq {
                        elem: Ty::Enum(enum_ty),
                        len: 2,
                    },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                    dst: Place {
                        local: 0,
                        projection: vec![],
                    },
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
                cleanup: false,
            },
        ],
        "rust-path-v1::enum_array_eq".into(),
    )
    .unwrap_err();
    assert!(err.contains("invalid CoreCall ArrayEq"), "{err}");
}

#[test]
fn call_ne_partial_eq_ne_and_drop_terminators_are_typed() {
    let pair = pair_ty();
    let pair_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair.clone()) };
    let eq = single_block_body(
        2,
        vec![Ty::Bool, pair_ref.clone(), pair_ref.clone()],
        vec![],
        Terminator::Ret,
        "rust-path-v1::<Pair as PartialEq>::eq",
    )
    .unwrap();
    let call_ne = |locals: Vec<Ty>| {
        single_block_body(
            2,
            locals,
            vec![],
            Terminator::CallNe {
                eq_callee: 1,
                args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                dst: 0,
                target: Some(1),
                unwind: UnwindAction::Terminate { reason: UnwindTerminateReason::Abi },
            },
            "rust-path-v1::differ",
        )
    };
    let ne = call_ne(vec![Ty::Bool, pair_ref.clone(), pair_ref.clone()]).unwrap();
    assert!(ne.uses_profile_v2());
    let program = Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![ne, eq.clone()]).unwrap();
    assert_eq!(program.mir_profile_version(), 2);
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("(Trusted.MirAst.TerminatorKind.callNe\n"), "{rendered}");
    assert!(rendered.contains("Trusted.MirAst.UnwindAction.terminate)"), "{rendered}");
    // The `eq` callee's signature must match the call.
    let bad_eq = single_block_body(
        2,
        vec![u8_ty(), pair_ref.clone(), pair_ref.clone()],
        vec![],
        Terminator::Ret,
        "rust-path-v1::<Pair as PartialEq>::eq",
    )
    .unwrap();
    let ne = call_ne(vec![Ty::Bool, pair_ref.clone(), pair_ref.clone()]).unwrap();
    assert!(Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![ne, bad_eq]).is_err());
    assert!(call_ne(vec![u8_ty(), pair_ref.clone(), pair_ref.clone()]).is_err());
    let u8_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) };
    assert!(call_ne(vec![Ty::Bool, u8_ref.clone(), u8_ref.clone()]).is_err());

    // `CoreCallOp::PartialEqNe` covers the structural primitive/array
    // fragment only.
    let array_ty = Ty::Array { elem: Box::new(u8_ty()), len: 4 };
    let array_ref =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(array_ty.clone()) };
    let core_ne = |ty: Ty, arg: Ty| {
        single_block_body(
            2,
            vec![Ty::Bool, arg.clone(), arg],
            vec![],
            Terminator::CoreCall {
                op: CoreCallOp::PartialEqNe { ty },
                args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                dst: place(0, vec![]),
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::array_ne",
        )
    };
    let body = core_ne(array_ty.clone(), array_ref.clone()).unwrap();
    let rendered = crate::lean::render(&Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![body]).unwrap());
    assert!(rendered.contains("Trusted.MirAst.CoreCallOp.partialEqNe"), "{rendered}");
    assert!(core_ne(pair.clone(), pair_ref.clone()).is_err());
    assert!(core_ne(u8_ty(), array_ref).is_err());

    // `Drop` admits an unprojected in-bounds local only.
    let drop_body = |place: Place| {
        single_block_body(
            1,
            vec![Ty::Unit, pair.clone()],
            vec![],
            Terminator::Drop { place, target: 1, unwind: UnwindAction::Unreachable },
            "rust-path-v1::consume",
        )
    };
    let body = drop_body(place(1, vec![])).unwrap();
    assert!(body.uses_profile_v2());
    let rendered = crate::lean::render(&Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![body]).unwrap());
    assert!(
        rendered.contains("(Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 []) 1 Trusted.MirAst.UnwindAction.unreachable)"),
        "{rendered}"
    );
    assert!(drop_body(place(5, vec![])).unwrap_err().contains("out of bounds"));
    // A field of a local is admitted only when its type has drop glue.
    assert!(
        drop_body(place(1, vec![PlaceElem::Field { index: 0, ty: u8_ty() }]))
            .unwrap_err()
            .contains("drop glue")
    );
    let vec_tuple = Ty::Tuple {
        fields: vec![u8_ty(), Ty::Vec { elem: Box::new(u8_ty()) }],
    };
    let tuple_field_drop = |local_ty: Ty, projection: Vec<PlaceElem>| {
        single_block_body(
            1,
            vec![Ty::Unit, local_ty],
            vec![],
            Terminator::Drop {
                place: place(1, projection),
                target: 1,
                unwind: UnwindAction::Unreachable,
            },
            "rust-path-v1::consume_field",
        )
    };
    let vec_field =
        PlaceElem::Field { index: 1, ty: Ty::Vec { elem: Box::new(u8_ty()) } };
    assert!(tuple_field_drop(vec_tuple.clone(), vec![vec_field.clone()]).is_ok());
    assert!(
        tuple_field_drop(vec_tuple.clone(), vec![PlaceElem::Field { index: 0, ty: u8_ty() }])
            .unwrap_err()
            .contains("drop glue")
    );
    assert!(
        tuple_field_drop(
            vec_tuple.clone(),
            vec![vec_field.clone(), PlaceElem::Field { index: 0, ty: u8_ty() }]
        )
        .is_err()
    );
    // Field and element places of a struct local are dropped in its stack
    // allocation; a downcast is refused.
    let vec_u8_ty = || Ty::Vec { elem: Box::new(u8_ty()) };
    let vec_pair_struct = Ty::Struct(
        StructTy::try_new(79, 48, 3, vec![0, 24], vec![vec_u8_ty(), vec_u8_ty()])
            .unwrap(),
    );
    assert!(tuple_field_drop(
        vec_pair_struct.clone(),
        vec![PlaceElem::Field { index: 1, ty: vec_u8_ty() }]
    )
    .is_ok());
    let vec_arr2 = Ty::Array { elem: Box::new(vec_u8_ty()), len: 2 };
    let arr_struct = Ty::Struct(
        StructTy::try_new(80, 56, 3, vec![48, 0], vec![u32_ty(), vec_arr2.clone()])
            .unwrap(),
    );
    assert!(tuple_field_drop(
        arr_struct.clone(),
        vec![
            PlaceElem::Field { index: 1, ty: vec_arr2.clone() },
            PlaceElem::ConstantIndex { offset: 1, min_length: 2, from_end: false },
        ]
    )
    .is_ok());
    assert!(
        tuple_field_drop(
            arr_struct,
            vec![
                PlaceElem::Field { index: 1, ty: vec_arr2 },
                PlaceElem::Downcast { variant_idx: 0 },
            ]
        )
        .is_err()
    );
    // A variant field of an enum field of a tuple local,
    // `(t.1 as Some).0`, is moved out of the tuple's value and its glue
    // run; a nested tuple place through a constant index is refused.
    let opt_vec_tuple = Ty::Tuple {
        fields: vec![u8_ty(), Ty::Option { elem: Box::new(vec_u8_ty()) }],
    };
    assert!(tuple_field_drop(
        opt_vec_tuple,
        vec![
            PlaceElem::Field { index: 1, ty: Ty::Option { elem: Box::new(vec_u8_ty()) } },
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field { index: 0, ty: vec_u8_ty() },
        ]
    )
    .is_ok());
    let arr_tuple = Ty::Tuple {
        fields: vec![u8_ty(), Ty::Array { elem: Box::new(vec_u8_ty()), len: 2 }],
    };
    assert!(
        tuple_field_drop(
            arr_tuple,
            vec![
                PlaceElem::Field {
                    index: 1,
                    ty: Ty::Array { elem: Box::new(vec_u8_ty()), len: 2 }
                },
                PlaceElem::ConstantIndex { offset: 0, min_length: 2, from_end: false },
            ]
        )
        .unwrap_err()
        .contains("Profile v2 layout")
    );
    // A variant field of an enum field of a struct local,
    // `(s.0 as Some).0`, has its glue run in place.
    let opt_vec = Ty::Option { elem: Box::new(vec_u8_ty()) };
    let opt_struct = Ty::Struct(
        StructTy::try_new(83, 32, 3, vec![0, 24], vec![opt_vec.clone(), u32_ty()]).unwrap(),
    );
    assert!(tuple_field_drop(
        opt_struct,
        vec![
            PlaceElem::Field { index: 0, ty: opt_vec },
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field { index: 0, ty: vec_u8_ty() },
        ]
    )
    .is_ok());

    // A `Drop` through a dereference needs `&mut T`, and a pointee other
    // than `Vec<T>` or `Box<P>` must be a supported local type with drop
    // glue, possibly reached through field projections.
    let vec_u8 = Ty::Vec { elem: Box::new(u8_ty()) };
    let box_u8 = Ty::Box { pointee: Box::new(u8_ty()) };
    let deref_drop = |ptr_ty: Ty| {
        single_block_body(
            1,
            vec![Ty::Unit, ptr_ty],
            vec![],
            Terminator::Drop {
                place: place(1, vec![PlaceElem::Deref]),
                target: 1,
                unwind: UnwindAction::Unreachable,
            },
            "rust-path-v1::reassign",
        )
    };
    for pointee in [vec_u8.clone(), box_u8.clone()] {
        let body =
            deref_drop(Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(pointee) })
                .unwrap();
        let rendered = crate::lean::render(
            &Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![body])
                .unwrap(),
        );
        assert!(
            rendered.contains(
                "(Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                 [Trusted.MirAst.ProjectionElem.deref]) 1"
            ),
            "{rendered}"
        );
    }
    for ptr_ty in [
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(vec_u8.clone()) },
        Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(u8_ty()) },
    ] {
        assert!(deref_drop(ptr_ty).unwrap_err().contains("dereference"));
    }
    // Raw pointers to handles are not admitted local types at all.
    let raw_box = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(box_u8.clone()) };
    assert!(deref_drop(raw_box).is_err());
    let opt_box = Ty::Option { elem: Box::new(box_u8.clone()) };
    assert!(
        deref_drop(Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(opt_box) })
            .is_ok()
    );
    let vec_struct = Ty::Struct(
        StructTy::try_new(78, 32, 3, vec![24, 0], vec![u32_ty(), vec_u8.clone()]).unwrap(),
    );
    let mut_ref_struct =
        Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(vec_struct) };
    let deref_field =
        |projection: Vec<PlaceElem>| tuple_field_drop(mut_ref_struct.clone(), projection);
    assert!(deref_field(vec![
        PlaceElem::Deref,
        PlaceElem::Field { index: 1, ty: vec_u8.clone() }
    ])
    .is_ok());
    assert!(deref_field(vec![PlaceElem::Deref, PlaceElem::Field { index: 0, ty: u32_ty() }])
        .unwrap_err()
        .contains("drop glue"));
    assert!(deref_field(vec![PlaceElem::Deref, PlaceElem::Downcast { variant_idx: 0 }])
        .unwrap_err()
        .contains("Drop place must be"));
    // An element of an array of handles, by a constant or a local index.
    let vec_array = Ty::Array { elem: Box::new(vec_u8.clone()), len: 2 };
    let array_drop = |projection: Vec<PlaceElem>| {
        single_block_body(
            1,
            vec![
                Ty::Unit,
                Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(vec_array.clone()) },
                Ty::Int(IntTy { width: IntWidth::Isize, signed: false }),
            ],
            vec![],
            Terminator::Drop {
                place: place(1, projection),
                target: 1,
                unwind: UnwindAction::Unreachable,
            },
            "rust-path-v1::drop_elem",
        )
    };
    assert!(array_drop(vec![PlaceElem::Deref, PlaceElem::Index { local: 2 }]).is_ok());
    // A slice of handles has no layout, so an element of one is refused.
    let slice_drop = single_block_body(
        1,
        vec![
            Ty::Unit,
            Ty::Ref {
                mutability: Mutability::Mut,
                pointee: Box::new(Ty::Slice { elem: Box::new(vec_u8.clone()) }),
            },
            Ty::Int(IntTy { width: IntWidth::Isize, signed: false }),
        ],
        vec![],
        Terminator::Drop {
            place: place(1, vec![PlaceElem::Deref, PlaceElem::Index { local: 2 }]),
            target: 1,
            unwind: UnwindAction::Unreachable,
        },
        "rust-path-v1::drop_slice_elem",
    );
    assert!(slice_drop.unwrap_err().contains("sized"));
    assert!(array_drop(vec![
        PlaceElem::Deref,
        PlaceElem::ConstantIndex { offset: 1, min_length: 2, from_end: false }
    ])
    .is_ok());

    // `needs_drop_v2` mirrors `Trusted.MirSemantics.tyNeedsDropV2`.
    assert!(vec_u8.needs_drop_v2());
    assert!(box_u8.needs_drop_v2());
    assert!(Ty::Tuple { fields: vec![u8_ty(), vec_u8.clone()] }.needs_drop_v2());
    assert!(Ty::Option { elem: Box::new(box_u8.clone()) }.needs_drop_v2());
    assert!(Ty::Array { elem: Box::new(vec_u8.clone()), len: 1 }.needs_drop_v2());
    assert!(!Ty::Array { elem: Box::new(vec_u8.clone()), len: 0 }.needs_drop_v2());
    assert!(
        !Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(vec_u8) }.needs_drop_v2()
    );
    assert!(!pair.needs_drop_v2());
    assert!(!Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false }).needs_drop_v2());
}

#[test]
fn program_admits_sysroot_call_in_profile_v2() {
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let body = Body::try_new(
        2,
        false,
        vec![
            Ty::Tuple {
                fields: vec![u64_ty.clone(), Ty::Unit],
            },
            u64_ty.clone(),
            u64_ty.clone(),
            u64_ty.clone(),
            Ty::Unit,
        ],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::SysrootCall {
                    op: SysrootNumOp {
                        kind: SysrootNumKind::WrappingAdd,
                        ty: IntTy {
                            width: IntWidth::I64,
                            signed: false,
                        },
                    },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                    dst: 3,
                    target: Some(1),
                    unwind: UnwindAction::Unreachable,
                },
                cleanup: false,
            },
            Block {
                statements: vec![
                    Statement::Assign {
                        local: 4,
                        value: Rvalue::AggregateTuple { fields: vec![] },
                    },
                    Statement::Assign {
                        local: 0,
                        value: Rvalue::AggregateTuple {
                            fields: vec![Operand::Move { local: 3 }, Operand::Move { local: 4 }],
                        },
                    },
                ],
                terminator: Terminator::Ret,
                cleanup: false,
            },
        ],
        "rust-path-v1::v2_sysroot_wrap".into(),
    )
    .expect("v2 body with SysrootCall must validate");
    assert!(body.uses_profile_v2());
    let prog = Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![body])
        .expect("Profile v2 program must admit SysrootCall");
    assert_eq!(prog.mir_profile_version(), 2);
}

#[test]
fn call_via_ref_partial_eq_is_typed_against_its_callee() {
    // `<&Pair as PartialEq>::eq(move _3, move _4)` with `_3, _4: &&Pair`,
    // executed as `<Pair as PartialEq>::eq(*_3, *_4)`.
    let pair_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ty()) };
    let pair_ref_ref =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ref.clone()) };
    let eq = |ret: Ty| {
        single_block_body(
            2,
            vec![ret, pair_ref.clone(), pair_ref.clone()],
            vec![],
            Terminator::Ret,
            "rust-path-v1::<Pair as PartialEq>::eq",
        )
        .unwrap()
    };
    let caller = |dst_ty: Ty, arg_ty: Ty, negate: bool| {
        single_block_body(
            2,
            vec![dst_ty, pair_ref.clone(), pair_ref.clone(), arg_ty.clone(), arg_ty],
            vec![],
            Terminator::CallVia {
                via: CallVia::RefPartialEq { negate },
                callee: 1,
                args: vec![Operand::Move { local: 3 }, Operand::Move { local: 4 }],
                dst: 0,
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::same",
        )
    };
    let scope = || Scope::Crate { excluded_traits: BTreeSet::new() };
    let body = caller(Ty::Bool, pair_ref_ref.clone(), true).unwrap();
    assert!(body.uses_profile_v2());
    let program = Program::try_new(scope(), vec![body, eq(Ty::Bool)]).unwrap();
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("(Trusted.MirAst.TerminatorKind.callVia\n"), "{rendered}");
    assert!(rendered.contains("(Trusted.MirAst.CallVia.refPartialEq true)"), "{rendered}");
    // The callee must return `bool`.
    let body = caller(Ty::Bool, pair_ref_ref.clone(), false).unwrap();
    assert!(Program::try_new(scope(), vec![body, eq(u8_ty())]).is_err());
    // The arguments must be `&&A` and the destination `bool`.
    assert!(caller(Ty::Bool, pair_ref.clone(), false).is_err());
    assert!(caller(u8_ty(), pair_ref_ref, false).is_err());
}

#[test]
fn call_via_partial_ord_is_typed_against_its_callee() {
    // `PartialOrd::ge(move _3, move _4)` with `_3, _4: &Pair`, executed as
    // `<Pair as PartialOrd>::partial_cmp(_3, _4)`.
    let pair_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ty()) };
    // `Option<Ordering>`, whose `None` is the niche value 2 of the `i8`
    // tag of `Ordering`.
    let opt_ord = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            90,
            false,
            1,
            0,
            IntTy { width: IntWidth::Isize, signed: true },
            vec![0, 1],
            0,
            IntTy { width: IntWidth::I8, signed: true },
            (254, 1),
            AdtTagEncoding::Niche { untagged: 1, first: 0, last: 0, start: 254 },
            vec![
                Ty::Struct(StructTy::try_new(91, 1, 0, vec![], vec![]).unwrap()),
                Ty::Struct(StructTy::try_new(92, 1, 0, vec![0], vec![Ty::Ordering]).unwrap()),
            ],
        )
        .unwrap(),
    ));
    let partial_cmp = |ret: Ty| {
        single_block_body(
            2,
            vec![ret, pair_ref.clone(), pair_ref.clone()],
            vec![],
            Terminator::Ret,
            "rust-path-v1::<Pair as PartialOrd>::partial_cmp",
        )
        .unwrap()
    };
    let caller = |dst_ty: Ty, arg_ty: Ty| {
        single_block_body(
            2,
            vec![dst_ty, pair_ref.clone(), pair_ref.clone(), arg_ty.clone(), arg_ty],
            vec![],
            Terminator::CallVia {
                via: CallVia::PartialOrd { greater: true, or_equal: true },
                callee: 1,
                args: vec![Operand::Move { local: 3 }, Operand::Move { local: 4 }],
                dst: 0,
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::ge",
        )
    };
    let scope = || Scope::Crate { excluded_traits: BTreeSet::new() };
    let body = caller(Ty::Bool, pair_ref.clone()).unwrap();
    assert!(body.uses_profile_v2());
    let program = Program::try_new(scope(), vec![body, partial_cmp(opt_ord.clone())]).unwrap();
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("(Trusted.MirAst.CallVia.partialOrd true true)"), "{rendered}");
    // The callee must return `Option<Ordering>`.
    let body = caller(Ty::Bool, pair_ref.clone()).unwrap();
    assert!(Program::try_new(scope(), vec![body, partial_cmp(Ty::Bool)]).is_err());
    // The arguments must be `&A` and the destination `bool`.
    let pair_ref_ref =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ref.clone()) };
    assert!(caller(Ty::Bool, pair_ref_ref).is_err());
    assert!(caller(u8_ty(), pair_ref.clone()).is_err());
}

#[test]
fn call_via_box_clone_is_typed_against_its_callee() {
    // `<Box<Pair> as Clone>::clone(move _1)` with `_1: &Box<Pair>`,
    // executed as a call of `<Pair as Clone>::clone(&**_1)`.
    let pair = pair_ty();
    let pair_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair.clone()) };
    let boxed = Ty::Box { pointee: Box::new(pair.clone()) };
    let box_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(boxed.clone()) };
    let clone = |ret: Ty| {
        single_block_body(
            1,
            vec![ret, pair_ref.clone()],
            vec![],
            Terminator::Ret,
            "rust-path-v1::<Pair as Clone>::clone",
        )
        .unwrap()
    };
    let caller = |dst_ty: Ty, arg_ty: Ty| {
        single_block_body(
            1,
            vec![dst_ty, arg_ty],
            vec![],
            Terminator::CallVia {
                via: CallVia::BoxClone { pointee: pair.clone() },
                callee: 1,
                args: vec![Operand::Move { local: 1 }],
                dst: 0,
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::dup",
        )
    };
    let scope = || Scope::Crate { excluded_traits: BTreeSet::new() };
    let body = caller(boxed.clone(), box_ref.clone()).unwrap();
    let program = Program::try_new(scope(), vec![body, clone(pair.clone())]).unwrap();
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("(Trusted.MirAst.CallVia.boxClone "), "{rendered}");
    // The callee must return the pointee.
    let body = caller(boxed.clone(), box_ref.clone()).unwrap();
    assert!(Program::try_new(scope(), vec![body, clone(u8_ty())]).is_err());
    // The argument must be `&Box<T>` and the destination `Box<T>`.
    assert!(caller(boxed.clone(), pair_ref).is_err());
    assert!(caller(u8_ty(), box_ref).is_err());
}

#[test]
fn array_index_range_and_range_from_validators_cover_ok_and_malformed_ir() {
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let range_usize = Ty::Range {
        elem: Box::new(usize_ty.clone()),
    };
    let range_from_usize = Ty::RangeFrom {
        elem: Box::new(usize_ty.clone()),
    };
    let range_to_usize = Ty::RangeTo {
        elem: Box::new(usize_ty.clone()),
    };

    let mk_body = |op: CoreCallOp, in_ty: Ty, idx_ty: Ty, dst_ty: Ty| {
        Body::try_new(
            2,
            false,
            vec![dst_ty, in_ty, idx_ty],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args: vec![Operand::Move { local: 1 }, Operand::Move { local: 2 }],
                        dst: Place {
                            local: 0,
                            projection: vec![],
                        },
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block {
                    statements: vec![],
                    terminator: Terminator::Ret,
                    cleanup: false,
                },
            ],
            "rust-path-v1::arr_idx_test".into(),
        )
    };
    let assert_invalid = |label: &str, op: CoreCallOp, in_ty: Ty, idx_ty: Ty, dst_ty: Ty| {
        let err = mk_body(op, in_ty, idx_ty, dst_ty)
            .expect_err(&format!("{label}: expected CoreCall rejection"));
        assert!(err.contains("invalid CoreCall"), "{label}: unexpected error `{err}`");
    };

    for mutability in [Mutability::Shared, Mutability::Mut] {
        let arr_ref = Ty::Ref {
            mutability,
            pointee: Box::new(Ty::Array {
                elem: Box::new(u8_ty.clone()),
                len: 8,
            }),
        };
        let max_arr_ref = Ty::Ref {
            mutability,
            pointee: Box::new(Ty::Array {
                elem: Box::new(u8_ty.clone()),
                len: isize::MAX as usize,
            }),
        };
        let slice_ref = Ty::Ref {
            mutability,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(u8_ty.clone()),
            }),
        };
        assert!(mk_body(
            CoreCallOp::SliceIndexRange {
                mutability,
                elem: u8_ty.clone(),
            },
            arr_ref.clone(),
            range_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRange {
                mutability,
                elem: u8_ty.clone(),
            },
            max_arr_ref.clone(),
            range_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRange {
                mutability,
                elem: u8_ty.clone(),
            },
            slice_ref.clone(),
            range_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRangeFrom {
                mutability,
                elem: u8_ty.clone(),
            },
            arr_ref.clone(),
            range_from_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRangeFrom {
                mutability,
                elem: u8_ty.clone(),
            },
            max_arr_ref.clone(),
            range_from_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRangeFrom {
                mutability,
                elem: u8_ty.clone(),
            },
            slice_ref.clone(),
            range_from_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        // `Index`/`IndexMut<RangeTo<usize>>` on slices and arrays.
        for in_ty in [arr_ref.clone(), max_arr_ref.clone(), slice_ref.clone()] {
            assert!(mk_body(
                CoreCallOp::SliceIndexRangeTo {
                    mutability,
                    elem: u8_ty.clone(),
                },
                in_ty,
                range_to_usize.clone(),
                slice_ref.clone(),
            )
            .is_ok());
        }
        // A `RangeTo` op does not accept a `RangeFrom` index, or vice versa.
        assert_invalid(
            "range_to_with_range_from_idx",
            CoreCallOp::SliceIndexRangeTo {
                mutability,
                elem: u8_ty.clone(),
            },
            slice_ref.clone(),
            range_from_usize.clone(),
            slice_ref.clone(),
        );
        assert_invalid(
            "range_from_with_range_to_idx",
            CoreCallOp::SliceIndexRangeFrom {
                mutability,
                elem: u8_ty.clone(),
            },
            slice_ref.clone(),
            range_to_usize.clone(),
            slice_ref,
        );
    }

    // Negative: shared array ref cannot satisfy IndexMut op.
    let shared_u8_arr = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array {
            elem: Box::new(u8_ty.clone()),
            len: 8,
        }),
    };
    let mut_u8_slice = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    assert_invalid(
        "range_mut_mismatch",
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Mut,
            elem: u8_ty.clone(),
        },
        shared_u8_arr.clone(),
        range_usize.clone(),
        mut_u8_slice.clone(),
    );
    assert_invalid(
        "range_from_mut_mismatch",
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Mut,
            elem: u8_ty.clone(),
        },
        shared_u8_arr.clone(),
        range_from_usize.clone(),
        mut_u8_slice.clone(),
    );
    assert_invalid(
        "range_to_mut_mismatch",
        CoreCallOp::SliceIndexRangeTo {
            mutability: Mutability::Mut,
            elem: u8_ty.clone(),
        },
        shared_u8_arr,
        range_to_usize.clone(),
        mut_u8_slice,
    );

    // Negative: mismatched element type between array and op.
    let shared_u16_arr = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array {
            elem: Box::new(u16_ty.clone()),
            len: 4,
        }),
    };
    let shared_u8_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    assert_invalid(
        "range_elem_mismatch",
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Shared,
            elem: u8_ty.clone(),
        },
        shared_u16_arr.clone(),
        range_usize.clone(),
        shared_u8_slice.clone(),
    );
    assert_invalid(
        "range_from_elem_mismatch",
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Shared,
            elem: u8_ty.clone(),
        },
        shared_u16_arr,
        range_from_usize.clone(),
        shared_u8_slice.clone(),
    );

    // Negative: overflowing array layout (`> isize::MAX` or `None`).
    let over_isize_arr = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array {
            elem: Box::new(u8_ty.clone()),
            len: (isize::MAX as usize) + 1,
        }),
    };
    let over_usize_u16_arr = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array {
            elem: Box::new(u16_ty.clone()),
            len: usize::MAX / 2 + 1,
        }),
    };
    let shared_u16_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u16_ty.clone()),
        }),
    };
    assert_invalid(
        "range_over_isize",
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Shared,
            elem: u8_ty.clone(),
        },
        over_isize_arr.clone(),
        range_usize.clone(),
        shared_u8_slice.clone(),
    );
    assert_invalid(
        "range_from_over_isize",
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Shared,
            elem: u8_ty,
        },
        over_isize_arr,
        range_from_usize.clone(),
        shared_u8_slice,
    );
    assert_invalid(
        "range_layout_none",
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Shared,
            elem: u16_ty.clone(),
        },
        over_usize_u16_arr.clone(),
        range_usize.clone(),
        shared_u16_slice.clone(),
    );
    assert_invalid(
        "range_from_layout_none",
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Shared,
            elem: u16_ty,
        },
        over_usize_u16_arr,
        range_from_usize.clone(),
        shared_u16_slice,
    );

    // Negative: Option<u64> array is not yet an admitted array pointee.
    let opt_u64 = Ty::Option {
        elem: Box::new(Ty::Int(IntTy {
            width: IntWidth::I64,
            signed: false,
        })),
    };
    assert!(mk_body(
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Shared,
            elem: opt_u64.clone(),
        },
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Array {
                elem: Box::new(opt_u64.clone()),
                len: 2,
            }),
        },
        range_usize,
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(opt_u64.clone()),
            }),
        },
    )
    .is_err());
    assert!(mk_body(
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Shared,
            elem: opt_u64.clone(),
        },
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Array {
                elem: Box::new(opt_u64.clone()),
                len: 2,
            }),
        },
        range_from_usize,
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(opt_u64),
            }),
        },
    )
    .is_err());
}

/// A one-block body whose terminator is `OsSync { eff, .. }` over the given
/// argument and destination types, validated under `mode`.
fn os_sync_body(
    eff: FutexEff,
    arg_tys: Vec<Ty>,
    dst_ty: Ty,
    dst_projection: Vec<PlaceElem>,
    target: Option<u32>,
    mode: AliasingMode,
) -> Result<Body, String> {
    let arg_count = arg_tys.len();
    let args = (1..=arg_count as u32).map(|local| Operand::Copy { local }).collect();
    let mut local_tys = vec![dst_ty];
    local_tys.extend(arg_tys);
    Body::try_new_with_mode(
        arg_count,
        false,
        local_tys,
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::OsSync {
                    eff,
                    args,
                    dst: Place { local: 0, projection: dst_projection },
                    target,
                    unwind: UnwindAction::Unreachable,
                },
                cleanup: false,
            },
            Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
        ],
        format!("rust-path-v1::os_sync_{eff:?}"),
        BTreeSet::new(),
        AbiKind::Rust,
        mode,
    )
}

#[test]
fn os_sync_futex_validation_and_lean_rendering() {
    let concurrent = AliasingMode::ConcurrentV2;
    for (eff, lean_eff) in [
        (FutexEff::FutexWait, "Trusted.MirAst.FutexEff.futexWait"),
        (FutexEff::FutexWake, "Trusted.MirAst.FutexEff.futexWake"),
    ] {
        let body = os_sync_body(eff, eff.arg_tys(), Ty::Bool, vec![], Some(1), concurrent)
            .unwrap_or_else(|err| panic!("{eff:?} must validate under ConcurrentV2: {err}"));
        let prog = Program::try_new_with_aliasing_mode(
            Scope::Crate { excluded_traits: BTreeSet::new() },
            false,
            PanicStrategy::Abort,
            false,
            concurrent,
            vec![body],
        )
        .unwrap();
        let lean = crate::lean::render(&prog);
        let expected = format!("(Trusted.MirAst.TerminatorKind.osSync {lean_eff} ");
        assert!(lean.contains(&expected), "{lean}");

        // Every non-concurrent aliasing mode refuses the terminator.
        for mode in [AliasingMode::NoAliasingV2, AliasingMode::TreeBorrowsV3] {
            assert!(
                os_sync_body(eff, eff.arg_tys(), Ty::Bool, vec![], Some(1), mode).is_err(),
                "{eff:?} must be refused under {mode:?}"
            );
        }

        // The destination must be an unprojected `bool` local.
        let err =
            os_sync_body(eff, eff.arg_tys(), u32_ty(), vec![], Some(1), concurrent).unwrap_err();
        assert!(err.contains("invalid OsSync"), "{err}");

        // A diverging futex call has no model.
        let err = os_sync_body(eff, eff.arg_tys(), Ty::Bool, vec![], None, concurrent).unwrap_err();
        assert!(err.contains("without return target"), "{err}");
    }

    // Each effect accepts only its own declaration's argument list.
    let wait_args = FutexEff::FutexWait.arg_tys();
    let wake_args = FutexEff::FutexWake.arg_tys();
    for (eff, bad_args) in [
        (FutexEff::FutexWait, wake_args.clone()),
        (FutexEff::FutexWake, wait_args.clone()),
        (FutexEff::FutexWait, vec![wait_args[0].clone(), u32_ty(), u32_ty()]),
        (FutexEff::FutexWake, vec![u32_ty()]),
        (FutexEff::FutexWake, vec![]),
    ] {
        let err = os_sync_body(eff, bad_args, Ty::Bool, vec![], Some(1), concurrent).unwrap_err();
        assert!(err.contains("invalid OsSync"), "{err}");
    }
}
