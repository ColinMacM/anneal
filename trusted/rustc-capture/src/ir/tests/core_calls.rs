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
fn core_panic_ops_validate_diverging_signatures() {
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let str_ref_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Str),
    };
    let valid_str_arg = Operand::Constant {
        ty: str_ref_ty.clone(),
        lit: ConstLit::RodataRef {
            bytes: vec![
                RodataByte::Init { byte: b'o' },
                RodataByte::Init { byte: b'k' },
            ],
            align_log2: 0,
            offset_bytes: 0,
            slice_len: Some(2),
        },
    };
    let never_dst = Place {
        local: 1,
        projection: vec![],
    };
    let unit_dst = Place {
        local: 0,
        projection: vec![],
    };

    // Valid `PanicAbort`: 1 `&str` rodata arg, `dst: !`, `target: None`.
    assert!(
        Body::try_new(
            0,
            false,
            vec![Ty::Unit, Ty::Never],
            vec![Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::PanicAbort,
                    args: vec![valid_str_arg.clone()],
                    dst: never_dst.clone(),
                    target: None,
                    unwind: UnwindAction::Unreachable,
                },
                cleanup: false,
            }],
            "rust-path-v1::panic_abort_ok".into(),
        )
        .is_ok()
    );

    // `PanicAbort` with `target: Some(_)` reaches the diverging target
    // guard ("diverging panic CoreCall PanicAbort must not have a return
    // target").
    let target_err = Body::try_new(
        0,
        false,
        vec![Ty::Unit, Ty::Never],
        vec![Block {
            statements: vec![],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::PanicAbort,
                args: vec![valid_str_arg.clone()],
                dst: never_dst.clone(),
                target: Some(0),
                unwind: UnwindAction::Unreachable,
            },
            cleanup: false,
        }],
        "rust-path-v1::panic_abort_bad_target".into(),
    )
    .unwrap_err();
    assert!(
        target_err
            .contains("diverging panic CoreCall PanicAbort must not have a return target"),
        "{target_err}"
    );

    // `PanicAbort` rejects 0 args, 2 args, non-`&str` args, and non-`!`
    // destinations (killing every guard clause).
    for bad_args in [
        vec![],
        vec![valid_str_arg.clone(), valid_str_arg.clone()],
        vec![Operand::Constant {
            ty: usize_ty.clone(),
            lit: ConstLit::Scalar { bits: 3 },
        }],
        vec![Operand::Constant {
            ty: Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice {
                    elem: Box::new(u8_ty),
                }),
            },
            lit: ConstLit::RodataRef {
                bytes: vec![RodataByte::Init { byte: b'o' }],
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1),
            },
        }],
    ] {
        let err = Body::try_new(
            0,
            false,
            vec![Ty::Unit, Ty::Never],
            vec![Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::PanicAbort,
                    args: bad_args,
                    dst: never_dst.clone(),
                    target: None,
                    unwind: UnwindAction::Unreachable,
                },
                cleanup: false,
            }],
            "rust-path-v1::panic_abort_bad_args".into(),
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall PanicAbort"), "{err}");
    }
    let dst_err = Body::try_new(
        0,
        false,
        vec![Ty::Unit, Ty::Never],
        vec![Block {
            statements: vec![],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::PanicAbort,
                args: vec![valid_str_arg],
                dst: unit_dst,
                target: None,
                unwind: UnwindAction::Unreachable,
            },
            cleanup: false,
        }],
        "rust-path-v1::panic_abort_bad_dst".into(),
    )
    .unwrap_err();
    assert!(dst_err.contains("invalid CoreCall PanicAbort"), "{dst_err}");

    // `validate_constant` enforces UTF-8, initialization, bounds,
    // alignment, and shared-reference-only invariants on `&str` rodata
    // constants.
    let hello_bytes: Vec<RodataByte> =
        b"hello".iter().map(|&byte| RodataByte::Init { byte }).collect();
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(5),
            },
        )
        .is_ok()
    );
    // Valid interior and exact-end subslices
    // (`offset_bytes + len <= bytes.len()`), plus maximum allowed
    // `align_log2 == 29`.
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 29,
                offset_bytes: 1,
                slice_len: Some(3),
            },
        )
        .is_ok()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 2,
                slice_len: Some(3),
            },
        )
        .is_ok()
    );
    // Out-of-bounds subslice (`offset_bytes + len > bytes.len()`), `usize`
    // addition overflow, excessive alignment (`align_log2 > 29`), excessive
    // `len >= 2^63`, missing `slice_len`, and `&mut str` must fail closed
    // without panicking.
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 3,
                slice_len: Some(3),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: usize::MAX,
                slice_len: Some(1),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 30,
                offset_bytes: 0,
                slice_len: Some(5),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1usize << 63),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 0,
                slice_len: None,
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &Ty::Ref {
                mutability: Mutability::Mut,
                pointee: Box::new(Ty::Str),
            },
            &ConstLit::RodataRef {
                bytes: hello_bytes,
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(5),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: vec![RodataByte::Init { byte: 0xff }],
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: vec![RodataByte::Uninit],
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &Ty::RawPtr {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Str),
            },
            &ConstLit::RodataRef {
                bytes: vec![RodataByte::Init { byte: b'a' }],
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1),
            },
        )
        .is_err()
    );

    // `Ty::Str` and `&str` predicates (`is_sized`,
    // `is_array_eq_elem_supported`, `v2_layout`, `is_supported_v2_local`,
    // `is_profile_v2`).
    let mut_str_ref_ty = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Str),
    };
    let const_str_ptr_ty = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Str),
    };
    let mut_str_ptr_ty = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Str),
    };
    assert!(!Ty::Str.is_sized());
    assert!(!Ty::Str.is_array_eq_elem_supported());
    assert_eq!(Ty::Str.v2_layout(), None);
    assert!(!Ty::Str.is_supported_v2_local());
    assert!(Ty::Str.is_profile_v2());
    assert!(str_ref_ty.is_sized());
    assert!(!str_ref_ty.is_array_eq_elem_supported());
    assert_eq!(str_ref_ty.v2_layout(), Some((16, 3)));
    assert!(str_ref_ty.is_supported_v2_local());
    assert!(str_ref_ty.is_profile_v2());
    assert!(mut_str_ref_ty.is_sized());
    assert_eq!(mut_str_ref_ty.v2_layout(), Some((16, 3)));
    assert!(mut_str_ref_ty.is_supported_v2_local());
    assert!(mut_str_ref_ty.is_ptr_or_ref_struct_field_v2());
    // Raw `str` pointers of both mutabilities are admitted wide locals and
    // struct fields (`Trusted.MirSemantics.isPtrOrRefStructFieldTyV2`).
    for raw_str_ptr_ty in [&const_str_ptr_ty, &mut_str_ptr_ty] {
        assert!(raw_str_ptr_ty.is_sized());
        assert_eq!(raw_str_ptr_ty.v2_layout(), Some((16, 3)));
        assert!(raw_str_ptr_ty.is_supported_v2_local());
        assert!(raw_str_ptr_ty.is_profile_v2());
        assert!(raw_str_ptr_ty.is_ptr_or_ref_struct_field_v2());
    }

    // `check_unary_types` for `UnOp::PtrMetadata` across shared/mut `&str`,
    // raw `str` pointers, slice references/pointers, and sized pointers.
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let u8_slice_ty = Ty::Slice {
        elem: Box::new(u8_ty.clone()),
    };
    assert!(check_unary_types(UnOp::PtrMetadata, &str_ref_ty, &usize_ty).is_ok());
    assert!(check_unary_types(UnOp::PtrMetadata, &str_ref_ty, &u64_ty).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &str_ref_ty, &Ty::Unit).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &mut_str_ref_ty, &usize_ty).is_ok());
    assert!(check_unary_types(UnOp::PtrMetadata, &mut_str_ref_ty, &u64_ty).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &mut_str_ref_ty, &Ty::Unit).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &const_str_ptr_ty, &usize_ty).is_ok());
    assert!(check_unary_types(UnOp::PtrMetadata, &const_str_ptr_ty, &u64_ty).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &const_str_ptr_ty, &Ty::Unit).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &mut_str_ptr_ty, &usize_ty).is_ok());
    assert!(check_unary_types(UnOp::PtrMetadata, &mut_str_ptr_ty, &u64_ty).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &mut_str_ptr_ty, &Ty::Unit).is_err());

    // `check_cast_types` for `PtrToPtr` between raw `str` pointers, raw slice
    // pointers, and thin raw pointers
    // (`Trusted.MirSemantics.evalPtrToPtrCastV2`).
    let raw = |mutability, pointee: &Ty| Ty::RawPtr {
        mutability,
        pointee: Box::new(pointee.clone()),
    };
    let nested_slice_ty = Ty::Slice {
        elem: Box::new(u8_slice_ty.clone()),
    };
    for (src_mut, dst_mut) in [
        (Mutability::Shared, Mutability::Shared),
        (Mutability::Mut, Mutability::Mut),
        (Mutability::Mut, Mutability::Shared),
    ] {
        for (src_pt, dst_pt) in [
            (&Ty::Str, &Ty::Str),
            (&Ty::Str, &u8_slice_ty),
            (&u8_slice_ty, &Ty::Str),
            (&Ty::Str, &u8_ty),
        ] {
            let (src, dst) = (raw(src_mut, src_pt), raw(dst_mut, dst_pt));
            check_cast_types(CastKind::PtrToPtr, &src, &dst, &dst).unwrap();
        }
        // A thin pointer has no length to give a `str` pointer, and a slice
        // of an unsized element is not a type.
        for (src_pt, dst_pt) in [
            (&u8_ty, &Ty::Str),
            (&Ty::Str, &nested_slice_ty),
            (&nested_slice_ty, &Ty::Str),
        ] {
            let (src, dst) = (raw(src_mut, src_pt), raw(dst_mut, dst_pt));
            assert!(check_cast_types(CastKind::PtrToPtr, &src, &dst, &dst).is_err());
        }
    }
    // `*const str` to `*mut str` stays refused like every const-to-mut cast,
    // and a `&str` source is never a `PtrToPtr` operand.
    assert!(check_cast_types(
        CastKind::PtrToPtr,
        &const_str_ptr_ty,
        &mut_str_ptr_ty,
        &mut_str_ptr_ty
    )
    .is_err());
    assert!(check_cast_types(
        CastKind::PtrToPtr,
        &str_ref_ty,
        &const_str_ptr_ty,
        &const_str_ptr_ty
    )
    .is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &Ty::Str, &usize_ty).is_err());
    for mutability in [Mutability::Shared, Mutability::Mut] {
        let slice_ref = Ty::Ref {
            mutability,
            pointee: Box::new(u8_slice_ty.clone()),
        };
        let slice_ptr = Ty::RawPtr {
            mutability,
            pointee: Box::new(u8_slice_ty.clone()),
        };
        let sized_ref = Ty::Ref {
            mutability,
            pointee: Box::new(u8_ty.clone()),
        };
        let sized_ptr = Ty::RawPtr {
            mutability,
            pointee: Box::new(u8_ty.clone()),
        };
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ref, &usize_ty).is_ok());
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ref, &Ty::Unit).is_err());
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ptr, &usize_ty).is_ok());
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ptr, &u64_ty).is_err());
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ptr, &Ty::Unit).is_err());
        assert!(check_unary_types(UnOp::PtrMetadata, &sized_ref, &Ty::Unit).is_ok());
        assert!(check_unary_types(UnOp::PtrMetadata, &sized_ref, &usize_ty).is_err());
        assert!(check_unary_types(UnOp::PtrMetadata, &sized_ptr, &Ty::Unit).is_ok());
        assert!(check_unary_types(UnOp::PtrMetadata, &sized_ptr, &usize_ty).is_err());
    }

    // `Body::uses_profile_v2` `Assert` narrowing: primitive Profile v1
    // `AssertKind`s stay in Profile v1, while optional overflow kinds
    // route to Profile v2.
    let mk_assert_body = |cond: Operand, msg: AssertKind| {
        Body::try_new(
            0,
            false,
            vec![Ty::Unit, Ty::Bool],
            vec![
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::Assert {
                        cond,
                        expected: true,
                        msg,
                        target: 1,
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::Ret,
                    cleanup: false,
                },
            ],
            "rust-path-v1::assert_profile_routing".into(),
        )
        .unwrap()
    };
    let v1_bool_cond = Operand::Copy { local: 1 };
    for v1_msg in [
        AssertKind::DivByZero,
        AssertKind::RemByZero,
        AssertKind::Overflow { op: BinOp::Div },
        AssertKind::Overflow { op: BinOp::Rem },
        AssertKind::BoundsCheck,
        AssertKind::MisalignedPtrDeref,
        AssertKind::NullPtrDeref,
    ] {
        assert!(
            !mk_assert_body(v1_bool_cond.clone(), v1_msg).uses_profile_v2(),
            "expected Profile v1 for {v1_msg:?}"
        );
    }
    for v2_msg in [
        AssertKind::Overflow { op: BinOp::Add },
        AssertKind::Overflow { op: BinOp::Sub },
        AssertKind::Overflow { op: BinOp::Mul },
        AssertKind::Overflow { op: BinOp::Shl },
        AssertKind::Overflow { op: BinOp::Shr },
        AssertKind::OverflowNeg,
    ] {
        assert!(
            mk_assert_body(v1_bool_cond.clone(), v2_msg).uses_profile_v2(),
            "expected Profile v2 for {v2_msg:?}"
        );
    }
}

#[test]
fn box_and_vec_core_calls_and_box_as_ref_reject_mismatched_types() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let shared_ref = |pointee: &Ty| Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(pointee.clone()),
    };
    let box_of = |pointee: &Ty| Ty::Box {
        pointee: Box::new(pointee.clone()),
    };
    let vec_u8 = Ty::Vec {
        elem: Box::new(u8_ty.clone()),
    };
    // Local 0 is the destination; locals 1.. are the arguments, in order.
    let call = |op: CoreCallOp, local_tys: Vec<Ty>| {
        let args = (1..local_tys.len() as u32)
            .map(|local| Operand::Copy { local })
            .collect();
        Body::try_new(
            local_tys.len() - 1,
            false,
            local_tys,
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args,
                        dst: Place {
                            local: 0,
                            projection: vec![],
                        },
                        target: Some(1),
                        unwind: UnwindAction::Unreachable,
                    },
                    cleanup: false,
                },
                Block {
                    statements: vec![],
                    terminator: Terminator::Ret,
                    cleanup: false,
                },
            ],
            "rust-path-v1::box_vec_core_call".into(),
        )
    };
    let assert_invalid = |op: CoreCallOp, local_tys: Vec<Ty>| {
        let err = call(op.clone(), local_tys.clone()).unwrap_err();
        assert!(
            err.contains("invalid CoreCall"),
            "{op:?} {local_tys:?}: {err}"
        );
    };

    // `VecLen` needs both a `&Vec<_>` argument and a `usize` destination.
    call(
        CoreCallOp::VecLen,
        vec![usize_ty.clone(), shared_ref(&vec_u8)],
    )
    .unwrap();
    assert_invalid(CoreCallOp::VecLen, vec![u8_ty.clone(), shared_ref(&vec_u8)]);
    assert_invalid(
        CoreCallOp::VecLen,
        vec![usize_ty.clone(), shared_ref(&u8_ty)],
    );

    // `BoxDeref` maps `&Box<T>` to `&T` for the same `T`.
    let ref_box_u8 = shared_ref(&box_of(&u8_ty));
    call(
        CoreCallOp::BoxDeref,
        vec![shared_ref(&u8_ty), ref_box_u8.clone()],
    )
    .unwrap();
    assert_invalid(
        CoreCallOp::BoxDeref,
        vec![shared_ref(&u16_ty), ref_box_u8.clone()],
    );
    assert_invalid(
        CoreCallOp::BoxDeref,
        vec![shared_ref(&u8_ty), shared_ref(&u8_ty)],
    );

    // `BoxClone` maps `&Box<T>` to `Box<T>` for the same `T`.
    call(
        CoreCallOp::BoxClone,
        vec![box_of(&u8_ty), ref_box_u8.clone()],
    )
    .unwrap();
    assert_invalid(CoreCallOp::BoxClone, vec![box_of(&u16_ty), ref_box_u8]);
    assert_invalid(
        CoreCallOp::BoxClone,
        vec![u8_ty.clone(), shared_ref(&u8_ty)],
    );

    // `BoxNew { pointee: T }` maps a `T` to `Box<T>`.
    let box_new_u8 = || CoreCallOp::BoxNew {
        pointee: u8_ty.clone(),
    };
    call(box_new_u8(), vec![box_of(&u8_ty), u8_ty.clone()]).unwrap();
    assert_invalid(box_new_u8(), vec![box_of(&u16_ty), u8_ty.clone()]);
    assert_invalid(box_new_u8(), vec![box_of(&u8_ty), u16_ty.clone()]);

    // `BoxAsRef` casts `Box<T>` to `&T` for the same `T`.
    check_cast_types(
        CastKind::BoxAsRef,
        &box_of(&u8_ty),
        &shared_ref(&u8_ty),
        &shared_ref(&u8_ty),
    )
    .unwrap();
    let err = check_cast_types(
        CastKind::BoxAsRef,
        &box_of(&u8_ty),
        &shared_ref(&u16_ty),
        &shared_ref(&u16_ty),
    )
    .unwrap_err();
    assert!(err.contains("unsupported cast"), "{err}");
}

pub(super) fn check_core_scalar_slice_and_size_of_signature_guards() {
    let i8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
    let u16_ity = IntTy { width: IntWidth::I16, signed: false };
    let i16_ity = IntTy { width: IntWidth::I16, signed: true };
    let i32_ity = IntTy { width: IntWidth::I32, signed: true };
    let u64_ity = IntTy { width: IntWidth::I64, signed: false };
    let i64_ity = IntTy { width: IntWidth::I64, signed: true };
    let isize_signed = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
    let u16_ty = Ty::Int(u16_ity);
    let i16_ty = Ty::Int(i16_ity);
    let i32_ty = Ty::Int(i32_ity);
    let u64_ty = Ty::Int(u64_ity);
    let i64_ty = Ty::Int(i64_ity);

    let call_body = |dst_ty: Ty, arg_tys: Vec<Ty>, op: CoreCallOp| {
        let arg_count = arg_tys.len();
        let args = (0..arg_count).map(|i| Operand::Copy { local: (i + 1) as u32 }).collect();
        let mut locals = vec![dst_ty];
        locals.extend(arg_tys);
        single_block_body(
            arg_count,
            locals,
            vec![],
            Terminator::CoreCall {
                op,
                args,
                dst: place(0, vec![]),
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::core_scalar_sig_guard",
        )
    };
    let assert_invalid_call = |label: &str, dst_ty: Ty, arg_tys: Vec<Ty>, op: CoreCallOp| {
        let err = call_body(dst_ty, arg_tys, op)
            .expect_err(&format!("{label}: expected CoreCall rejection"));
        assert!(err.contains("invalid CoreCall"), "{label}: unexpected error `{err}`");
    };

    // 1. Generalized `SliceGetUnchecked{RangeTo, RangeFrom, Range}` over
    // integer slices.
    let slice_ref = |m: Mutability, elem: Ty| Ty::Ref {
        mutability: m,
        pointee: Box::new(Ty::Slice { elem: Box::new(elem) }),
    };
    let u16_sl = slice_ref(Mutability::Shared, u16_ty.clone());
    let u16_sl_mut = slice_ref(Mutability::Mut, u16_ty.clone());
    let i32_sl = slice_ref(Mutability::Shared, i32_ty.clone());
    let i32_sl_mut = slice_ref(Mutability::Mut, i32_ty.clone());
    let bool_sl = slice_ref(Mutability::Shared, Ty::Bool);
    let bool_sl_mut = slice_ref(Mutability::Mut, Ty::Bool);
    let u16_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u16_ty.clone()) };
    let range_to_usize = Ty::RangeTo { elem: Box::new(usize_ty()) };
    let range_to_u32 = Ty::RangeTo { elem: Box::new(u32_ty()) };
    let range_from_usize = Ty::RangeFrom { elem: Box::new(usize_ty()) };
    let range_from_u32 = Ty::RangeFrom { elem: Box::new(u32_ty()) };
    let range_usize = Ty::Range { elem: Box::new(usize_ty()) };
    let range_u32 = Ty::Range { elem: Box::new(u32_ty()) };

    assert!(
        call_body(
            u16_sl.clone(),
            vec![u16_sl.clone(), range_to_usize.clone()],
            CoreCallOp::SliceGetUncheckedRangeTo,
        )
        .is_ok()
    );
    assert_invalid_call(
        "range_to_bad_idx",
        u16_sl.clone(),
        vec![u16_sl.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert!(
        call_body(
            u16_sl.clone(),
            vec![u16_sl.clone(), range_to_u32],
            CoreCallOp::SliceGetUncheckedRangeTo,
        )
        .is_err()
    );
    assert_invalid_call(
        "range_to_non_int_elem",
        bool_sl.clone(),
        vec![bool_sl.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_non_slice",
        u16_ref.clone(),
        vec![u16_ref.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_mut_in",
        u16_sl.clone(),
        vec![u16_sl_mut.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_mut_dst",
        u16_sl_mut.clone(),
        vec![u16_sl.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_mismatched_dst_elem",
        i32_sl.clone(),
        vec![u16_sl.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_bad_arity",
        u16_sl.clone(),
        vec![u16_sl.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );

    assert!(
        call_body(
            i32_sl.clone(),
            vec![i32_sl.clone(), range_from_usize.clone()],
            CoreCallOp::SliceGetUncheckedRangeFrom,
        )
        .is_ok()
    );
    assert_invalid_call(
        "range_from_bad_idx",
        i32_sl.clone(),
        vec![i32_sl.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert!(
        call_body(
            i32_sl.clone(),
            vec![i32_sl.clone(), range_from_u32],
            CoreCallOp::SliceGetUncheckedRangeFrom,
        )
        .is_err()
    );
    assert_invalid_call(
        "range_from_non_int_elem",
        bool_sl.clone(),
        vec![bool_sl.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert_invalid_call(
        "range_from_non_slice",
        u16_ref.clone(),
        vec![u16_ref.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert_invalid_call(
        "range_from_mut_in",
        i32_sl.clone(),
        vec![i32_sl_mut.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert_invalid_call(
        "range_from_mut_dst",
        i32_sl_mut.clone(),
        vec![i32_sl.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert_invalid_call(
        "range_from_mismatched_dst_elem",
        u16_sl.clone(),
        vec![i32_sl.clone(), range_from_usize],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );

    assert!(
        call_body(
            u16_sl.clone(),
            vec![u16_sl.clone(), range_usize.clone()],
            CoreCallOp::SliceGetUncheckedRange,
        )
        .is_ok()
    );
    assert_invalid_call(
        "range_bad_idx",
        u16_sl.clone(),
        vec![u16_sl.clone(), range_to_usize],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert!(
        call_body(
            u16_sl.clone(),
            vec![u16_sl.clone(), range_u32],
            CoreCallOp::SliceGetUncheckedRange,
        )
        .is_err()
    );
    assert_invalid_call(
        "range_non_int_elem",
        bool_sl.clone(),
        vec![bool_sl.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert_invalid_call(
        "range_non_slice",
        u16_ref.clone(),
        vec![u16_ref.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert_invalid_call(
        "range_mut_in",
        u16_sl.clone(),
        vec![u16_sl_mut.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert_invalid_call(
        "range_mut_dst",
        u16_sl_mut,
        vec![u16_sl.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert_invalid_call(
        "range_mismatched_dst_elem",
        i32_sl,
        vec![u16_sl.clone(), range_usize],
        CoreCallOp::SliceGetUncheckedRange,
    );

    // 2. `SliceGetUncheckedIndex` over sized ref-free elements.
    let bool_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Bool) };
    let bool_ref_mut = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(Ty::Bool) };
    let arr_u8_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array { elem: Box::new(u8_ty()), len: 4 }),
    };
    let u8_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) };
    assert!(
        call_body(
            bool_ref.clone(),
            vec![bool_sl.clone(), usize_ty()],
            CoreCallOp::SliceGetUncheckedIndex,
        )
        .is_ok()
    );
    assert_invalid_call(
        "idx_bad_idx_ty",
        bool_ref.clone(),
        vec![bool_sl.clone(), u32_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    assert_invalid_call(
        "idx_non_slice_pointee",
        u8_ref.clone(),
        vec![arr_u8_ref, usize_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    assert_invalid_call(
        "idx_mut_in",
        bool_ref.clone(),
        vec![bool_sl_mut, usize_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    assert_invalid_call(
        "idx_mut_dst",
        bool_ref_mut,
        vec![bool_sl.clone(), usize_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    assert_invalid_call(
        "idx_mismatched_dst_elem",
        u8_ref,
        vec![bool_sl, usize_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    // Struct slice elements are also rejected (`!Pair.is_sized_no_ref()`).
    let pair = pair_ty();
    assert!(
        call_body(
            Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair.clone()) },
            vec![slice_ref(Mutability::Shared, pair.clone()), usize_ty()],
            CoreCallOp::SliceGetUncheckedIndex,
        )
        .is_err()
    );

    // 3. `IntFromLeBytes`: exact `[u8; bits / 8] -> Int(int_ty)` checks.
    let byte_arr = |len: usize| Ty::Array { elem: Box::new(u8_ty()), len };
    assert!(
        call_body(
            u8_ty(),
            vec![byte_arr(1)],
            CoreCallOp::IntFromLeBytes { int_ty: IntTy { width: IntWidth::I8, signed: false } },
        )
        .is_ok()
    );
    assert!(
        call_body(
            u16_ty.clone(),
            vec![byte_arr(2)],
            CoreCallOp::IntFromLeBytes { int_ty: u16_ity },
        )
        .is_ok()
    );
    assert!(
        call_body(
            i64_ty.clone(),
            vec![byte_arr(8)],
            CoreCallOp::IntFromLeBytes { int_ty: i64_ity },
        )
        .is_ok()
    );
    for (label, dst_ty, arg_tys) in [
        ("from_le_len_zero_mod8", u16_ty.clone(), vec![byte_arr(0)]),
        ("from_le_len_short", u16_ty.clone(), vec![byte_arr(1)]),
        ("from_le_len_long", u16_ty.clone(), vec![byte_arr(4)]),
        ("from_le_len_mul8", u16_ty.clone(), vec![byte_arr(128)]),
        (
            "from_le_signed_byte_elem",
            u16_ty.clone(),
            vec![Ty::Array { elem: Box::new(i8_ty), len: 2 }],
        ),
        (
            "from_le_u16_elem",
            u16_ty.clone(),
            vec![Ty::Array { elem: Box::new(u16_ty.clone()), len: 2 }],
        ),
        ("from_le_non_array_arg", u16_ty.clone(), vec![u16_ty.clone()]),
        ("from_le_bad_dst_width", u32_ty(), vec![byte_arr(2)]),
        ("from_le_bad_dst_sign", i16_ty.clone(), vec![byte_arr(2)]),
        ("from_le_empty_args", u16_ty.clone(), vec![]),
        ("from_le_two_args", u16_ty.clone(), vec![byte_arr(2), byte_arr(2)]),
    ] {
        assert_invalid_call(
            label,
            dst_ty,
            arg_tys,
            CoreCallOp::IntFromLeBytes { int_ty: u16_ity },
        );
    }

    // 4. `NumNextMultipleOf` and `NumDivCeil` (unsigned-only, `Int(ity)`
    // return, unlike `NumIsMultipleOf`).
    for (name, mk_op) in [
        ("next_multiple_of", CoreCallOp::NumNextMultipleOf as fn(IntTy) -> CoreCallOp),
        ("div_ceil", CoreCallOp::NumDivCeil as fn(IntTy) -> CoreCallOp),
    ] {
        assert!(
            call_body(u64_ty.clone(), vec![u64_ty.clone(), u64_ty.clone()], mk_op(u64_ity),)
                .is_ok()
        );
        assert_invalid_call(
            &format!("{name}_signed"),
            i64_ty.clone(),
            vec![i64_ty.clone(), i64_ty.clone()],
            mk_op(i64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_lhs"),
            u64_ty.clone(),
            vec![u32_ty(), u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_rhs"),
            u64_ty.clone(),
            vec![u64_ty.clone(), u32_ty()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bool_dst"),
            Ty::Bool,
            vec![u64_ty.clone(), u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_dst_sign"),
            i64_ty.clone(),
            vec![u64_ty.clone(), u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_arity"),
            u64_ty.clone(),
            vec![u64_ty.clone()],
            mk_op(u64_ity),
        );
    }
    // Also ensure `NumIsMultipleOf` still rejects `Int(ity)` destination
    // (preserving the `if matches!` split).
    assert_invalid_call(
        "is_multiple_of_int_dst",
        u64_ty.clone(),
        vec![u64_ty.clone(), u64_ty.clone()],
        CoreCallOp::NumIsMultipleOf(u64_ity),
    );

    // 5. `NumCheckedShl(ity)`: `(Int(ity), u32) -> Option<Int(ity)>` for
    // signed and unsigned `ity`.
    let opt_u64 = Ty::Option { elem: Box::new(u64_ty.clone()) };
    let opt_i16 = Ty::Option { elem: Box::new(i16_ty.clone()) };
    assert!(
        call_body(
            opt_u64.clone(),
            vec![u64_ty.clone(), u32_ty()],
            CoreCallOp::NumCheckedShl(u64_ity),
        )
        .is_ok()
    );
    assert!(
        call_body(opt_i16, vec![i16_ty.clone(), u32_ty()], CoreCallOp::NumCheckedShl(i16_ity),)
            .is_ok()
    );
    for (label, dst_ty, arg_tys) in [
        ("cshl_bad_lhs_width", opt_u64.clone(), vec![u32_ty(), u32_ty()]),
        ("cshl_bad_lhs_sign", opt_u64.clone(), vec![i64_ty.clone(), u32_ty()]),
        ("cshl_bad_rhs_width", opt_u64.clone(), vec![u64_ty.clone(), u64_ty.clone()]),
        ("cshl_bad_rhs_sign", opt_u64.clone(), vec![u64_ty.clone(), i32_ty.clone()]),
        ("cshl_non_option_dst", u64_ty.clone(), vec![u64_ty.clone(), u32_ty()]),
        (
            "cshl_bad_dst_inner_width",
            Ty::Option { elem: Box::new(u32_ty()) },
            vec![u64_ty.clone(), u32_ty()],
        ),
        (
            "cshl_bad_dst_inner_sign",
            Ty::Option { elem: Box::new(i64_ty.clone()) },
            vec![u64_ty.clone(), u32_ty()],
        ),
        ("cshl_bad_arity", opt_u64.clone(), vec![u64_ty.clone()]),
    ] {
        assert_invalid_call(label, dst_ty, arg_tys, CoreCallOp::NumCheckedShl(u64_ity));
    }

    // 6. `NumCountOnes` and `NumTrailingZeros`: `(Int(ity)) -> u32`.
    for (name, mk_op) in [
        ("count_ones", CoreCallOp::NumCountOnes as fn(IntTy) -> CoreCallOp),
        ("trailing_zeros", CoreCallOp::NumTrailingZeros as fn(IntTy) -> CoreCallOp),
    ] {
        assert!(call_body(u32_ty(), vec![i16_ty.clone()], mk_op(i16_ity)).is_ok());
        assert!(call_body(u32_ty(), vec![u64_ty.clone()], mk_op(u64_ity)).is_ok());
        assert_invalid_call(
            &format!("{name}_bad_lhs_sign"),
            u32_ty(),
            vec![u16_ty.clone()],
            mk_op(i16_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_lhs_width"),
            u32_ty(),
            vec![u8_ty()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_dst_width"),
            u64_ty.clone(),
            vec![u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_dst_sign"),
            i32_ty.clone(),
            vec![u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_arity"),
            u32_ty(),
            vec![u64_ty.clone(), u64_ty.clone()],
            mk_op(u64_ity),
        );
    }

    // 7. `NumNextPowerOfTwo(ity)`: unsigned-only `(Int(ity)) -> Int(ity)`.
    assert!(call_body(
        u16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    )
    .is_ok());
    assert_invalid_call(
        "npot_signed_ity",
        i16_ty.clone(),
        vec![i16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(i16_ity),
    );
    assert_invalid_call(
        "npot_bad_lhs_width",
        u16_ty.clone(),
        vec![u32_ty()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );
    assert_invalid_call(
        "npot_bad_lhs_sign",
        u16_ty.clone(),
        vec![i16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );
    assert_invalid_call(
        "npot_bad_dst_width",
        u32_ty(),
        vec![u16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );
    assert_invalid_call(
        "npot_bad_dst_sign",
        i16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );
    assert_invalid_call(
        "npot_bad_arity",
        u16_ty.clone(),
        vec![u16_ty.clone(), u16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );

    // `NonZero<Int>`, `NumIsPowerOfTwo`, and `NonZero::{get,new,...}`
    let nz_u16_ty = Ty::NonZero(u16_ity);
    let nz_i16_ty = Ty::NonZero(i16_ity);
    assert!(nz_u16_ty.is_retag_noop());
    assert!(nz_u16_ty.is_sized());
    assert!(nz_u16_ty.is_supported_v2_data());
    assert!(!nz_u16_ty.is_supported_scalar_or_unit());
    assert!(nz_u16_ty.is_sized_no_ref());
    assert!(!nz_u16_ty.is_option_payload_supported_v2());
    assert!(nz_u16_ty.is_profile_v2());
    assert_eq!(nz_u16_ty.v2_layout(), Some((2, 1)));
    assert!(validate_constant(&nz_u16_ty, &ConstLit::Scalar { bits: 1 }).is_ok());
    assert!(validate_constant(&nz_u16_ty, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&nz_u16_ty, &ConstLit::Scalar { bits: 0x1_0000 }).is_err());

    assert!(call_body(Ty::Bool, vec![u16_ty.clone()], CoreCallOp::NumIsPowerOfTwo(u16_ity)).is_ok());
    assert_invalid_call(
        "is_pot_signed",
        Ty::Bool,
        vec![i16_ty.clone()],
        CoreCallOp::NumIsPowerOfTwo(i16_ity),
    );
    assert!(call_body(u16_ty.clone(), vec![nz_u16_ty.clone()], CoreCallOp::NonZeroGet(u16_ity)).is_ok());
    assert_invalid_call(
        "nz_get_int_arg",
        u16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NonZeroGet(u16_ity),
    );
    assert!(call_body(
        nz_u16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NonZeroNewUnchecked(u16_ity),
    )
    .is_ok());
    assert_invalid_call(
        "nz_new_unchecked_bad_dst",
        nz_i16_ty,
        vec![i16_ty.clone()],
        CoreCallOp::NonZeroNewUnchecked(u16_ity),
    );
    let opt_nz_adt = AdtEnumTy::try_new(
        9901,
        false,
        2,
        1,
        u16_ity,
        vec![0, 1],
        0,
        u16_ity,
        (0, u16::MAX as u128),
        AdtTagEncoding::Niche {
            untagged: 1,
            first: 0,
            last: 0,
            start: 0,
        },
        vec![
            Ty::Struct(StructTy::try_new(9902, 2, 1, vec![], vec![]).unwrap()),
            Ty::Struct(StructTy::try_new(9903, 2, 1, vec![0], vec![nz_u16_ty.clone()]).unwrap()),
        ],
    )
    .unwrap();
    let opt_nz_ty = Ty::AdtEnum(Box::new(opt_nz_adt));
    assert!(call_body(
        opt_nz_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NonZeroNew(u16_ity),
    )
    .is_ok());
    assert!(call_body(
        nz_u16_ty.clone(),
        vec![opt_nz_ty],
        CoreCallOp::OptionUnwrap { inner: nz_u16_ty },
    )
    .is_ok());
    assert_invalid_call(
        "nz_new_bad_dst",
        u16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NonZeroNew(u16_ity),
    );
    let opt_u16_adt = AdtEnumTy::try_new(
        9904,
        false,
        2,
        1,
        u16_ity,
        vec![0, 1],
        0,
        u16_ity,
        (0, u16::MAX as u128),
        AdtTagEncoding::Niche {
            untagged: 1,
            first: 0,
            last: 0,
            start: 0,
        },
        vec![
            Ty::Struct(StructTy::try_new(9905, 2, 1, vec![], vec![]).unwrap()),
            Ty::Struct(StructTy::try_new(9906, 2, 1, vec![0], vec![u16_ty.clone()]).unwrap()),
        ],
    )
    .unwrap();
    assert_invalid_call(
        "option_unwrap_non_nonzero_adt_enum",
        u16_ty.clone(),
        vec![Ty::AdtEnum(Box::new(opt_u16_adt))],
        CoreCallOp::OptionUnwrap { inner: u16_ty.clone() },
    );

    // 8. `NumOverflowingMul(ity)`: `(Int, Int) -> OverflowPair(ity)`.
    assert!(
        call_body(
            Ty::OverflowPair(u64_ity),
            vec![u64_ty.clone(), u64_ty.clone()],
            CoreCallOp::NumOverflowingMul(u64_ity),
        )
        .is_ok()
    );
    assert!(
        call_body(
            Ty::OverflowPair(i32_ity),
            vec![i32_ty.clone(), i32_ty.clone()],
            CoreCallOp::NumOverflowingMul(i32_ity),
        )
        .is_ok()
    );
    assert_invalid_call(
        "omul_bad_lhs",
        Ty::OverflowPair(u64_ity),
        vec![u32_ty(), u64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );
    assert_invalid_call(
        "omul_bad_rhs",
        Ty::OverflowPair(u64_ity),
        vec![u64_ty.clone(), i64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );
    assert_invalid_call(
        "omul_bad_dst_pair_ty",
        Ty::OverflowPair(i64_ity),
        vec![u64_ty.clone(), u64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );
    assert_invalid_call(
        "omul_tuple_dst",
        Ty::Tuple { fields: vec![u64_ty.clone(), Ty::Bool] },
        vec![u64_ty.clone(), u64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );
    assert_invalid_call(
        "omul_bad_arity",
        Ty::OverflowPair(u64_ity),
        vec![u64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );

    // 9. `MemSizeOf { ty }`: `is_sized()`, `is_supported_v2_local()`,
    // `v2_layout().is_some()`, and `dst_ty == usize_ty`.
    assert!(
        call_body(usize_ty(), vec![], CoreCallOp::MemSizeOf { ty: u64_ty.clone() }).is_ok()
    );
    assert!(call_body(usize_ty(), vec![], CoreCallOp::MemSizeOf { ty: opt_u64 }).is_ok());
    let struct_size_body =
        call_body(usize_ty(), vec![], CoreCallOp::MemSizeOf { ty: pair.clone() }).unwrap();
    let mut struct_ids = BTreeSet::new();
    struct_size_body.collect_struct_ids(&mut struct_ids);
    assert_eq!(struct_ids, BTreeSet::from([77]));
    let size_term = Terminator::CoreCall {
        op: CoreCallOp::MemSizeOf { ty: pair.clone() },
        args: vec![],
        dst: place(0, vec![]),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    assert_eq!(size_term.ast_nodes(), 2 + pair.ast_nodes() + place(0, vec![]).ast_nodes());

    // Unsized (`!is_sized()`).
    assert_invalid_call(
        "sizeof_unsized_slice",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: Ty::Slice { elem: Box::new(u8_ty()) } },
    );
    assert_invalid_call(
        "sizeof_unsized_str",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: Ty::Str },
    );
    // Sized with `v2_layout` (`Some((8, 3))`), `!is_supported_v2_local()`.
    let nested_ref = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Ref {
            mutability: Mutability::Mut,
            pointee: Box::new(Ty::Bool),
        }),
    };
    assert!(
        nested_ref.is_sized()
            && nested_ref.v2_layout().is_some()
            && !nested_ref.is_supported_v2_local()
    );
    assert_invalid_call(
        "sizeof_unsupported_v2_local",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: nested_ref },
    );
    // Sized + `is_supported_v2_local()`, but `v2_layout().is_none()`
    // (`(u8, u16)` and `Option<&u8>`).
    let local_tuple = Ty::Tuple { fields: vec![u8_ty(), u16_ty.clone()] };
    assert!(
        local_tuple.is_sized()
            && local_tuple.is_supported_v2_local()
            && local_tuple.v2_layout().is_none()
    );
    assert_invalid_call(
        "sizeof_tuple_no_v2_layout",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: local_tuple.clone() },
    );
    let opt_ref = Ty::Option {
        elem: Box::new(Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) }),
    };
    assert!(
        opt_ref.is_sized() && opt_ref.is_supported_v2_local() && opt_ref.v2_layout().is_none()
    );
    assert_invalid_call(
        "sizeof_option_ref_no_v2_layout",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: opt_ref },
    );
    // Bad destination type (`dst_ty != usize_ty`) and non-empty arguments.
    assert_invalid_call(
        "sizeof_bad_dst_width",
        u32_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: u64_ty.clone() },
    );
    assert_invalid_call(
        "sizeof_bad_dst_sign",
        isize_signed,
        vec![],
        CoreCallOp::MemSizeOf { ty: u64_ty.clone() },
    );
    assert_invalid_call(
        "sizeof_non_empty_args",
        usize_ty(),
        vec![u64_ty.clone()],
        CoreCallOp::MemSizeOf { ty: u8_ty() },
    );

    // 10. `MemZeroed`, `MemSizeOfVal`, `StrAsBytes`, `PtrCast`, and
    // `Int{To,From}{Be,Ne}Bytes`.
    assert!(call_body(u32_ty(), vec![], CoreCallOp::MemZeroed { ty: u32_ty() }).is_ok());
    assert!(call_body(pair.clone(), vec![], CoreCallOp::MemZeroed { ty: pair.clone() }).is_ok());
    assert_invalid_call(
        "mem_zeroed_overflow_pair",
        Ty::OverflowPair(u64_ity),
        vec![],
        CoreCallOp::MemZeroed { ty: Ty::OverflowPair(u64_ity) },
    );
    assert_invalid_call(
        "mem_zeroed_tuple",
        local_tuple.clone(),
        vec![],
        CoreCallOp::MemZeroed { ty: local_tuple },
    );
    assert_invalid_call(
        "mem_zeroed_vec",
        Ty::Vec { elem: Box::new(u8_ty()) },
        vec![],
        CoreCallOp::MemZeroed { ty: Ty::Vec { elem: Box::new(u8_ty()) } },
    );

    let shared_str_ty = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    let shared_u8_slice_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
    };
    let shared_u16_slice_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u16_ty.clone()) }),
    };
    assert!(
        call_body(
            usize_ty(),
            vec![shared_str_ty.clone()],
            CoreCallOp::MemSizeOfVal { pointee: Ty::Str },
        )
        .is_ok()
    );
    assert!(
        call_body(
            usize_ty(),
            vec![shared_u16_slice_ty.clone()],
            CoreCallOp::MemSizeOfVal { pointee: Ty::Slice { elem: Box::new(u16_ty.clone()) } },
        )
        .is_ok()
    );
    assert!(
        call_body(
            usize_ty(),
            vec![Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair.clone()) }],
            CoreCallOp::MemSizeOfVal { pointee: pair },
        )
        .is_ok()
    );
    assert_invalid_call(
        "size_of_val_mut_ref",
        usize_ty(),
        vec![Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(u32_ty()) }],
        CoreCallOp::MemSizeOfVal { pointee: u32_ty() },
    );

    assert!(
        call_body(shared_u8_slice_ty.clone(), vec![shared_str_ty.clone()], CoreCallOp::StrAsBytes)
            .is_ok()
    );
    assert_invalid_call(
        "str_as_bytes_bad_arg",
        shared_u8_slice_ty,
        vec![shared_u16_slice_ty],
        CoreCallOp::StrAsBytes,
    );

    let raw_const_u16_slice = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u16_ty.clone()) }),
    };
    let raw_const_u8 = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty()),
    };
    let raw_mut_u32 = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u32_ty()),
    };
    let raw_mut_u8 = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty()),
    };
    assert!(
        call_body(
            raw_const_u8.clone(),
            vec![raw_const_u16_slice.clone()],
            CoreCallOp::PtrCast { mutability: Mutability::Shared },
        )
        .is_ok()
    );
    assert!(
        call_body(
            raw_mut_u8.clone(),
            vec![raw_mut_u32],
            CoreCallOp::PtrCast { mutability: Mutability::Mut },
        )
        .is_ok()
    );
    let raw_const_u8_slice = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
    };
    let raw_mut_u8_slice = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
    };
    let raw_mut_str = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Str) };
    let raw_const_str = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    // Same-pointee wide-to-wide `PtrCast` (e.g. `NonNull::<[u8]>::as_ptr`,
    // `NonNull::<str>::as_ptr`) and `str` wide-to-thin `PtrCast` are admitted.
    for (dst, arg, mutability) in [
        (raw_mut_u8_slice.clone(), raw_mut_u8_slice.clone(), Mutability::Mut),
        (raw_const_u16_slice.clone(), raw_const_u16_slice.clone(), Mutability::Shared),
        (raw_mut_str.clone(), raw_mut_str.clone(), Mutability::Mut),
        (raw_const_str.clone(), raw_const_str.clone(), Mutability::Shared),
        (raw_mut_u8.clone(), raw_mut_str.clone(), Mutability::Mut),
        (raw_const_u8.clone(), raw_const_str.clone(), Mutability::Shared),
    ] {
        assert!(call_body(dst, vec![arg], CoreCallOp::PtrCast { mutability }).is_ok());
    }
    assert_invalid_call(
        "ptr_cast_unsized_dst_mismatch_slice_elem",
        raw_const_u8_slice,
        vec![raw_const_u16_slice.clone()],
        CoreCallOp::PtrCast { mutability: Mutability::Shared },
    );
    assert_invalid_call(
        "ptr_cast_unsized_dst_slice_to_str",
        raw_mut_str.clone(),
        vec![raw_mut_u8_slice.clone()],
        CoreCallOp::PtrCast { mutability: Mutability::Mut },
    );
    assert_invalid_call(
        "ptr_cast_thin_to_unsized_dst",
        raw_const_u16_slice,
        vec![raw_const_u8.clone()],
        CoreCallOp::PtrCast { mutability: Mutability::Shared },
    );
    assert_invalid_call(
        "ptr_cast_mut_mismatch",
        raw_const_u8,
        vec![Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u32_ty()) }],
        CoreCallOp::PtrCast { mutability: Mutability::Shared },
    );
    assert_invalid_call(
        "ptr_cast_const_to_mut_via_shared_op",
        raw_mut_u8.clone(),
        vec![Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty()) }],
        CoreCallOp::PtrCast { mutability: Mutability::Shared },
    );
    assert_invalid_call(
        "ptr_cast_const_to_mut_via_mut_op",
        raw_mut_u8,
        vec![Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty()) }],
        CoreCallOp::PtrCast { mutability: Mutability::Mut },
    );

    // Raw-pointer `CoreCallOp::SliceLen` (`*const [T]::len` / `*mut [T]::len`).
    let usize_ty_len = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    assert!(
        call_body(usize_ty_len.clone(), vec![raw_mut_u8_slice.clone()], CoreCallOp::SliceLen)
            .is_ok()
    );
    assert!(
        call_body(
            usize_ty_len.clone(),
            vec![Ty::RawPtr {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(u32_ty()) }),
            }],
            CoreCallOp::SliceLen,
        )
        .is_ok()
    );
    assert_invalid_call("slice_len_raw_str_rejected", usize_ty_len.clone(), vec![raw_mut_str.clone()], CoreCallOp::SliceLen);
    assert_invalid_call("slice_len_raw_bad_dst", u32_ty(), vec![raw_mut_u8_slice], CoreCallOp::SliceLen);

    // `NonNull::new_unchecked(ptr: *mut T) -> NonNull<T>` for thin, slice,
    // and `str` pointees.
    let raw_mut =
        |pointee: Ty| Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(pointee) };
    let raw_const =
        |pointee: Ty| Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(pointee) };
    let non_null = |pointee: Ty| Ty::NonNull { pointee: Box::new(pointee) };
    let opt = |elem: Ty| Ty::Option { elem: Box::new(elem) };
    let u16_slice = Ty::Slice { elem: Box::new(u16_ty.clone()) };
    for pointee in [u32_ty(), u16_slice.clone(), Ty::Str] {
        assert!(
            call_body(
                non_null(pointee.clone()),
                vec![raw_mut(pointee.clone())],
                CoreCallOp::NonNullNewUnchecked { pointee: pointee.clone() },
            )
            .is_ok(),
            "new_unchecked {pointee:?}"
        );
        // `NonNull::new(ptr: *mut T) -> Option<NonNull<T>>`.
        assert!(
            call_body(
                opt(non_null(pointee.clone())),
                vec![raw_mut(pointee.clone())],
                CoreCallOp::NonNullNew { pointee: pointee.clone() },
            )
            .is_ok(),
            "new {pointee:?}"
        );
    }
    for (label, dst_ty, arg_ty, pointee) in [
        ("non_null_new_unchecked_const_arg", non_null(u32_ty()), raw_const(u32_ty()), u32_ty()),
        // The pre-`MirTy.nonNull` `*mut T` destination is refused.
        ("non_null_new_unchecked_raw_dst", raw_mut(u32_ty()), raw_mut(u32_ty()), u32_ty()),
        ("non_null_new_unchecked_const_dst", raw_const(u32_ty()), raw_mut(u32_ty()), u32_ty()),
        ("non_null_new_unchecked_arg_pointee", non_null(u32_ty()), raw_mut(u8_ty()), u32_ty()),
        ("non_null_new_unchecked_dst_pointee", non_null(u8_ty()), raw_mut(u32_ty()), u32_ty()),
        ("non_null_new_unchecked_non_null_arg", non_null(u32_ty()), non_null(u32_ty()), u32_ty()),
    ] {
        assert_invalid_call(
            label,
            dst_ty,
            vec![arg_ty],
            CoreCallOp::NonNullNewUnchecked { pointee },
        );
    }
    for (label, dst_ty, arg_ty, pointee) in [
        ("non_null_new_bare_dst", non_null(u32_ty()), raw_mut(u32_ty()), u32_ty()),
        ("non_null_new_raw_dst", opt(raw_mut(u32_ty())), raw_mut(u32_ty()), u32_ty()),
        ("non_null_new_const_arg", opt(non_null(u32_ty())), raw_const(u32_ty()), u32_ty()),
        ("non_null_new_arg_pointee", opt(non_null(u32_ty())), raw_mut(u8_ty()), u32_ty()),
        ("non_null_new_dst_pointee", opt(non_null(u8_ty())), raw_mut(u32_ty()), u32_ty()),
    ] {
        assert_invalid_call(label, dst_ty, vec![arg_ty], CoreCallOp::NonNullNew { pointee });
    }
    // `NonNull<dyn Trait>` is not a Profile v2 local type at all.
    let dyn_ty = Ty::DynTrait { trait_id: 0 };
    let err = call_body(
        opt(non_null(dyn_ty.clone())),
        vec![raw_mut(dyn_ty.clone())],
        CoreCallOp::NonNullNew { pointee: dyn_ty },
    )
    .expect_err("non_null_new_dyn_pointee: expected rejection");
    assert!(err.contains("outside the Profile v2 type fragment"), "{err}");

    // `NonNull::add(self, count: usize) -> NonNull<T>`.
    let nn_add = CoreCallOp::PtrAdd { mutability: Mutability::Mut, pointee: u32_ty() };
    assert!(
        call_body(non_null(u32_ty()), vec![non_null(u32_ty()), usize_ty()], nn_add.clone()).is_ok()
    );
    for (label, dst_ty, arg_tys, op) in [
        (
            "non_null_add_raw_dst",
            raw_mut(u32_ty()),
            vec![non_null(u32_ty()), usize_ty()],
            nn_add.clone(),
        ),
        (
            "non_null_add_count_ty",
            non_null(u32_ty()),
            vec![non_null(u32_ty()), u32_ty()],
            nn_add.clone(),
        ),
        (
            "non_null_add_pointee",
            non_null(u8_ty()),
            vec![non_null(u8_ty()), usize_ty()],
            nn_add.clone(),
        ),
        (
            "non_null_add_shared_op",
            non_null(u32_ty()),
            vec![non_null(u32_ty()), usize_ty()],
            CoreCallOp::PtrAdd { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            "non_null_add_unsized",
            non_null(u16_slice.clone()),
            vec![non_null(u16_slice.clone()), usize_ty()],
            CoreCallOp::PtrAdd { mutability: Mutability::Mut, pointee: u16_slice.clone() },
        ),
    ] {
        assert_invalid_call(label, dst_ty, arg_tys, op);
    }

    // `NonNull::<[T]>::slice_from_raw_parts(data: NonNull<T>, len: usize)`.
    let nn_sfrp =
        CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Mut, elem: u16_ty.clone() };
    assert!(
        call_body(
            non_null(u16_slice.clone()),
            vec![non_null(u16_ty.clone()), usize_ty()],
            nn_sfrp.clone(),
        )
        .is_ok()
    );
    for (label, dst_ty, arg_tys, op) in [
        (
            "non_null_sfrp_raw_dst",
            raw_mut(u16_slice.clone()),
            vec![non_null(u16_ty.clone()), usize_ty()],
            nn_sfrp.clone(),
        ),
        (
            "non_null_sfrp_elem",
            non_null(Ty::Slice { elem: Box::new(u8_ty()) }),
            vec![non_null(u16_ty.clone()), usize_ty()],
            nn_sfrp.clone(),
        ),
        (
            "non_null_sfrp_len_ty",
            non_null(u16_slice.clone()),
            vec![non_null(u16_ty.clone()), u32_ty()],
            nn_sfrp.clone(),
        ),
        (
            "non_null_sfrp_shared_op",
            non_null(u16_slice.clone()),
            vec![non_null(u16_ty.clone()), usize_ty()],
            CoreCallOp::PtrSliceFromRawParts {
                mutability: Mutability::Shared,
                elem: u16_ty.clone(),
            },
        ),
    ] {
        assert_invalid_call(label, dst_ty, arg_tys, op);
    }

    // `NonNull::as_ptr(self) -> *mut T` (same thin or wide pointee) and
    // `NonNull::cast::<U>(self) -> NonNull<U>` (sized `U`, dropping any
    // metadata), both `PtrCast { mutability: Mut }`.
    let nn_cast = CoreCallOp::PtrCast { mutability: Mutability::Mut };
    for (dst_ty, arg_ty) in [
        (raw_mut(u32_ty()), non_null(u32_ty())),
        (raw_mut(u16_slice.clone()), non_null(u16_slice.clone())),
        (raw_mut(Ty::Str), non_null(Ty::Str)),
        (non_null(u8_ty()), non_null(u32_ty())),
        (non_null(u8_ty()), non_null(u16_slice.clone())),
        (non_null(u8_ty()), non_null(Ty::Str)),
    ] {
        assert!(
            call_body(dst_ty.clone(), vec![arg_ty.clone()], nn_cast.clone()).is_ok(),
            "{arg_ty:?} -> {dst_ty:?}"
        );
    }
    for (label, dst_ty, arg_ty, op) in [
        ("non_null_as_ptr_pointee", raw_mut(u8_ty()), non_null(u32_ty()), nn_cast.clone()),
        ("non_null_as_ptr_const_dst", raw_const(u32_ty()), non_null(u32_ty()), nn_cast.clone()),
        (
            "non_null_cast_unsized_dst",
            non_null(u16_slice.clone()),
            non_null(u16_slice.clone()),
            nn_cast.clone(),
        ),
        (
            "non_null_cast_shared_op",
            non_null(u8_ty()),
            non_null(u32_ty()),
            CoreCallOp::PtrCast { mutability: Mutability::Shared },
        ),
        // A raw pointer cannot be cast into a `NonNull` (that is
        // `new_unchecked`).
        ("raw_ptr_cast_to_non_null", non_null(u8_ty()), raw_mut(u32_ty()), nn_cast.clone()),
    ] {
        assert_invalid_call(label, dst_ty, vec![arg_ty], op);
    }

    let u32_ity = IntTy { width: IntWidth::I32, signed: false };
    let u32_bytes = Ty::Array { elem: Box::new(u8_ty()), len: 4 };
    assert!(
        call_body(
            u32_bytes.clone(),
            vec![u32_ty()],
            CoreCallOp::IntToBeBytes { int_ty: u32_ity },
        )
        .is_ok()
    );
    assert!(
        call_body(
            u32_ty(),
            vec![u32_bytes.clone()],
            CoreCallOp::IntFromBeBytes { int_ty: u32_ity },
        )
        .is_ok()
    );
    assert!(
        call_body(
            u32_bytes.clone(),
            vec![u32_ty()],
            CoreCallOp::IntToNeBytes { int_ty: u32_ity },
        )
        .is_ok()
    );
    assert!(
        call_body(
            u32_ty(),
            vec![u32_bytes],
            CoreCallOp::IntFromNeBytes { int_ty: u32_ity },
        )
        .is_ok()
    );

    // `<int as Ord>::cmp(&int, &int) -> Ordering`.
    let i32_ity = IntTy { width: IntWidth::I32, signed: true };
    let i32_ty = Ty::Int(i32_ity);
    let shared_ref = |pointee: Ty| Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(pointee),
    };
    let mut_ref = |pointee: Ty| Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(pointee),
    };
    assert!(
        call_body(
            Ty::Ordering,
            vec![shared_ref(i32_ty.clone()), shared_ref(i32_ty.clone())],
            CoreCallOp::RefIntOrdCmp { int_ty: i32_ity },
        )
        .is_ok()
    );
    for (label, dst_ty, args, op) in [
        (
            "ref_int_ord_cmp_mut_ref_arg",
            Ty::Ordering,
            vec![mut_ref(i32_ty.clone()), shared_ref(i32_ty.clone())],
            CoreCallOp::RefIntOrdCmp { int_ty: i32_ity },
        ),
        (
            "ref_int_ord_cmp_pointee_mismatch",
            Ty::Ordering,
            vec![shared_ref(i32_ty.clone()), shared_ref(u32_ty())],
            CoreCallOp::RefIntOrdCmp { int_ty: i32_ity },
        ),
        (
            "ref_int_ord_cmp_wrong_dst",
            Ty::Bool,
            vec![shared_ref(i32_ty.clone()), shared_ref(i32_ty.clone())],
            CoreCallOp::RefIntOrdCmp { int_ty: i32_ity },
        ),
    ] {
        assert_invalid_call(label, dst_ty, args, op);
    }

    // `<int>::{rotate_left, rotate_right}(self: int, n: u32) -> int`.
    let i16_ity = IntTy { width: IntWidth::I16, signed: true };
    let i16_ty = Ty::Int(i16_ity);
    let u128_ity = IntTy { width: IntWidth::I128, signed: false };
    let u128_ty = Ty::Int(u128_ity);
    let isize_ity = IntTy { width: IntWidth::Isize, signed: true };
    let isize_ty = Ty::Int(isize_ity);
    for (ty, ity) in [
        (u8_ty(), IntTy { width: IntWidth::I8, signed: false }),
        (u32_ty(), u32_ity),
        (u128_ty.clone(), u128_ity),
        (i16_ty.clone(), i16_ity),
        (usize_ty(), IntTy { width: IntWidth::Isize, signed: false }),
        (isize_ty, isize_ity),
    ] {
        assert!(
            call_body(ty.clone(), vec![ty.clone(), u32_ty()], CoreCallOp::NumRotateLeft(ity))
                .is_ok()
        );
        assert!(
            call_body(ty.clone(), vec![ty, u32_ty()], CoreCallOp::NumRotateRight(ity)).is_ok()
        );
    }
    for (label, dst_ty, args, op) in [
        (
            "num_rotate_left_wrong_shift_ty",
            i16_ty.clone(),
            vec![i16_ty.clone(), i16_ty.clone()],
            CoreCallOp::NumRotateLeft(i16_ity),
        ),
        (
            "num_rotate_left_signed_shift_ty",
            u32_ty(),
            vec![u32_ty(), Ty::Int(i32_ity)],
            CoreCallOp::NumRotateLeft(u32_ity),
        ),
        (
            "num_rotate_right_receiver_mismatch",
            i16_ty.clone(),
            vec![u32_ty(), u32_ty()],
            CoreCallOp::NumRotateRight(i16_ity),
        ),
        (
            "num_rotate_right_wrong_dst",
            u32_ty(),
            vec![i16_ty.clone(), u32_ty()],
            CoreCallOp::NumRotateRight(i16_ity),
        ),
        (
            "num_rotate_left_wrong_arity",
            u128_ty.clone(),
            vec![u128_ty.clone()],
            CoreCallOp::NumRotateLeft(u128_ity),
        ),
    ] {
        assert_invalid_call(label, dst_ty, args, op);
    }

    // `<int>::{saturating_sub, saturating_mul}(self: int, rhs: int) -> int`,
    // `<int>::count_zeros(self: int) -> u32`, and
    // `<int>::{swap_bytes, reverse_bits, to_le, from_le, to_be, from_be}(self: int) -> int`.
    for (ty, ity) in [
        (u8_ty(), IntTy { width: IntWidth::I8, signed: false }),
        (u32_ty(), u32_ity),
        (u128_ty.clone(), u128_ity),
        (i16_ty.clone(), i16_ity),
        (usize_ty(), IntTy { width: IntWidth::Isize, signed: false }),
        (Ty::Int(isize_ity), isize_ity),
    ] {
        for op in [CoreCallOp::NumSaturatingSub(ity), CoreCallOp::NumSaturatingMul(ity)] {
            assert!(call_body(ty.clone(), vec![ty.clone(), ty.clone()], op).is_ok());
        }
        assert!(call_body(u32_ty(), vec![ty.clone()], CoreCallOp::NumCountZeros(ity)).is_ok());
        for op in [
            CoreCallOp::NumSwapBytes(ity),
            CoreCallOp::NumReverseBits(ity),
            CoreCallOp::NumToLe(ity),
            CoreCallOp::NumFromLe(ity),
            CoreCallOp::NumToBe(ity),
            CoreCallOp::NumFromBe(ity),
        ] {
            assert!(call_body(ty.clone(), vec![ty.clone()], op).is_ok());
        }
    }
    for (label, dst_ty, args, op) in [
        (
            "num_saturating_sub_rhs_mismatch",
            i16_ty.clone(),
            vec![i16_ty.clone(), u32_ty()],
            CoreCallOp::NumSaturatingSub(i16_ity),
        ),
        (
            "num_saturating_mul_wrong_dst",
            u32_ty(),
            vec![i16_ty.clone(), i16_ty.clone()],
            CoreCallOp::NumSaturatingMul(i16_ity),
        ),
        (
            "num_saturating_mul_wrong_arity",
            u128_ty.clone(),
            vec![u128_ty.clone()],
            CoreCallOp::NumSaturatingMul(u128_ity),
        ),
        (
            "num_count_zeros_wrong_dst",
            i16_ty.clone(),
            vec![i16_ty.clone()],
            CoreCallOp::NumCountZeros(i16_ity),
        ),
        (
            "num_count_zeros_signed_dst",
            Ty::Int(i32_ity),
            vec![i16_ty.clone()],
            CoreCallOp::NumCountZeros(i16_ity),
        ),
        (
            "num_swap_bytes_wrong_dst",
            u32_ty(),
            vec![i16_ty.clone()],
            CoreCallOp::NumSwapBytes(i16_ity),
        ),
        (
            "num_reverse_bits_wrong_arg",
            i16_ty.clone(),
            vec![u32_ty()],
            CoreCallOp::NumReverseBits(i16_ity),
        ),
        (
            "num_to_le_wrong_arity",
            u128_ty.clone(),
            vec![u128_ty.clone(), u128_ty.clone()],
            CoreCallOp::NumToLe(u128_ity),
        ),
        ("num_from_be_wrong_dst", u32_ty(), vec![u128_ty], CoreCallOp::NumFromBe(u128_ity)),
    ] {
        assert_invalid_call(label, dst_ty, args, op);
    }
    // `core::ptr::{null, null_mut}` -> `*const/*mut T` for sized pointees.
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let u32_slice = Ty::Slice { elem: Box::new(u32_ty()) };
    assert!(
        call_body(
            raw_const(u32_ty()),
            vec![],
            CoreCallOp::PtrNull { mutability: Mutability::Shared, pointee: u32_ty() },
        )
        .is_ok()
    );
    assert!(
        call_body(
            raw_mut(Ty::Unit),
            vec![],
            CoreCallOp::PtrNull { mutability: Mutability::Mut, pointee: Ty::Unit },
        )
        .is_ok()
    );
    for (label, dst_ty, args, op) in [
        (
            "ptr_null_mut_dst_mismatch",
            raw_mut(u32_ty()),
            vec![],
            CoreCallOp::PtrNull { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            "ptr_null_pointee_mismatch",
            raw_const(u8_ty()),
            vec![],
            CoreCallOp::PtrNull { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            "ptr_null_unsized_slice",
            raw_const(u32_slice.clone()),
            vec![],
            CoreCallOp::PtrNull { mutability: Mutability::Shared, pointee: u32_slice.clone() },
        ),
        (
            "ptr_null_extra_arg",
            raw_const(u32_ty()),
            vec![usize_ty.clone()],
            CoreCallOp::PtrNull { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
    ] {
        assert_invalid_call(label, dst_ty, args, op);
    }

    // `core::ptr::{slice_from_raw_parts, slice_from_raw_parts_mut}`:
    // `(*const/*mut T, usize) -> *const/*mut [T]` for `is_sized_no_ref` `T`.
    assert!(
        call_body(
            raw_const(u32_slice.clone()),
            vec![raw_const(u32_ty()), usize_ty.clone()],
            CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Shared, elem: u32_ty() },
        )
        .is_ok()
    );
    assert!(
        call_body(
            raw_mut(u32_slice.clone()),
            vec![raw_mut(u32_ty()), usize_ty.clone()],
            CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Mut, elem: u32_ty() },
        )
        .is_ok()
    );
    let u8_arr2 = Ty::Array { elem: Box::new(u8_ty()), len: 2 };
    for (label, dst_ty, args, op) in [
        (
            "ptr_slice_from_raw_parts_const_to_mut_dst",
            raw_mut(u32_slice.clone()),
            vec![raw_const(u32_ty()), usize_ty.clone()],
            CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Shared, elem: u32_ty() },
        ),
        (
            "ptr_slice_from_raw_parts_const_arg_for_mut_op",
            raw_mut(u32_slice.clone()),
            vec![raw_const(u32_ty()), usize_ty.clone()],
            CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Mut, elem: u32_ty() },
        ),
        (
            "ptr_slice_from_raw_parts_elem_mismatch",
            raw_const(u32_slice.clone()),
            vec![raw_const(u8_ty()), usize_ty.clone()],
            CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Shared, elem: u32_ty() },
        ),
        (
            "ptr_slice_from_raw_parts_wrong_len_ty",
            raw_const(u32_slice.clone()),
            vec![raw_const(u32_ty()), u32_ty()],
            CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Shared, elem: u32_ty() },
        ),
    ] {
        assert_invalid_call(label, dst_ty, args, op);
    }
    let arr_slice_err = call_body(
        raw_const(Ty::Slice { elem: Box::new(u8_arr2.clone()) }),
        vec![raw_const(u8_arr2.clone()), usize_ty],
        CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Shared, elem: u8_arr2 },
    )
    .expect_err("ptr_slice_from_raw_parts_non_sized_no_ref_array_elem: expected rejection");
    assert!(
        arr_slice_err.contains("outside the Profile v2 type fragment")
            || arr_slice_err.contains("invalid CoreCall"),
        "ptr_slice_from_raw_parts_non_sized_no_ref_array_elem: unexpected error `{arr_slice_err}`"
    );

    // Raw-pointer arithmetic (`offset`, `sub`, `wrapping_*`, `byte_*`).
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let isize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
    let raw_const_u32 =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty()) };
    let raw_mut_u32 = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u32_ty()) };
    let slice_u8 = Ty::Slice { elem: Box::new(u8_ty()) };
    let raw_const_slice =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(slice_u8.clone()) };
    let raw_mut_str = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Str) };
    for (dst, args, op) in [
        (
            raw_const_u32.clone(),
            vec![raw_const_u32.clone(), isize_ty.clone()],
            CoreCallOp::PtrOffset { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            raw_mut_u32.clone(),
            vec![raw_mut_u32.clone(), usize_ty.clone()],
            CoreCallOp::PtrSub { mutability: Mutability::Mut, pointee: u32_ty() },
        ),
        (
            raw_const_u32.clone(),
            vec![raw_const_u32.clone(), isize_ty.clone()],
            CoreCallOp::PtrWrappingOffset { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            raw_const_u32.clone(),
            vec![raw_const_u32.clone(), usize_ty.clone()],
            CoreCallOp::PtrWrappingAdd { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            raw_mut_u32.clone(),
            vec![raw_mut_u32.clone(), usize_ty.clone()],
            CoreCallOp::PtrWrappingSub { mutability: Mutability::Mut, pointee: u32_ty() },
        ),
        (
            raw_const_slice.clone(),
            vec![raw_const_slice.clone(), isize_ty.clone()],
            CoreCallOp::PtrByteOffset {
                mutability: Mutability::Shared,
                pointee: slice_u8.clone(),
            },
        ),
        (
            raw_mut_str.clone(),
            vec![raw_mut_str.clone(), usize_ty.clone()],
            CoreCallOp::PtrByteAdd { mutability: Mutability::Mut, pointee: Ty::Str },
        ),
        (
            raw_const_u32.clone(),
            vec![raw_const_u32.clone(), usize_ty.clone()],
            CoreCallOp::PtrByteSub { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            raw_mut_str.clone(),
            vec![raw_mut_str.clone(), isize_ty.clone()],
            CoreCallOp::PtrWrappingByteOffset { mutability: Mutability::Mut, pointee: Ty::Str },
        ),
        (
            raw_const_slice.clone(),
            vec![raw_const_slice.clone(), usize_ty.clone()],
            CoreCallOp::PtrWrappingByteAdd {
                mutability: Mutability::Shared,
                pointee: slice_u8.clone(),
            },
        ),
        (
            raw_const_u32.clone(),
            vec![raw_const_u32.clone(), usize_ty.clone()],
            CoreCallOp::PtrWrappingByteSub { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
    ] {
        assert!(call_body(dst, args, op).is_ok());
    }
    for (label, dst_ty, args, op) in [
        (
            "ptr_offset_usize_count",
            raw_const_u32.clone(),
            vec![raw_const_u32.clone(), usize_ty.clone()],
            CoreCallOp::PtrOffset { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            "ptr_sub_isize_count",
            raw_const_u32.clone(),
            vec![raw_const_u32.clone(), isize_ty.clone()],
            CoreCallOp::PtrSub { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            "ptr_wrapping_offset_unsized",
            raw_const_slice.clone(),
            vec![raw_const_slice.clone(), isize_ty.clone()],
            CoreCallOp::PtrWrappingOffset {
                mutability: Mutability::Shared,
                pointee: slice_u8.clone(),
            },
        ),
        (
            "ptr_byte_add_mut_mismatch",
            raw_mut_u32.clone(),
            vec![raw_const_u32.clone(), usize_ty],
            CoreCallOp::PtrByteAdd { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
        (
            "ptr_wrapping_byte_sub_isize_count",
            raw_const_u32.clone(),
            vec![raw_const_u32, isize_ty],
            CoreCallOp::PtrWrappingByteSub { mutability: Mutability::Shared, pointee: u32_ty() },
        ),
    ] {
        assert_invalid_call(label, dst_ty, args, op);
    }

    // `<int as Ord>::clamp(int, int, int) -> int`.
    assert!(
        call_body(
            i32_ty.clone(),
            vec![i32_ty.clone(), i32_ty.clone(), i32_ty.clone()],
            CoreCallOp::CmpClamp(i32_ity),
        )
        .is_ok()
    );
    for (label, dst_ty, args, op) in [
        (
            "cmp_clamp_too_few_args",
            i32_ty.clone(),
            vec![i32_ty.clone(), i32_ty.clone()],
            CoreCallOp::CmpClamp(i32_ity),
        ),
        (
            "cmp_clamp_arg_mismatch",
            i32_ty.clone(),
            vec![i32_ty.clone(), i32_ty.clone(), u32_ty()],
            CoreCallOp::CmpClamp(i32_ity),
        ),
        (
            "cmp_clamp_wrong_dst",
            Ty::Bool,
            vec![i32_ty.clone(), i32_ty.clone(), i32_ty.clone()],
            CoreCallOp::CmpClamp(i32_ity),
        ),
    ] {
        assert_invalid_call(label, dst_ty, args, op);
    }

    // `core::mem::swap::<T>(&mut T, &mut T) -> ()` for sized-no-ref /
    // owned-data `T`.
    let box_u8 = Ty::Box { pointee: Box::new(u8_ty()) };
    assert!(
        call_body(
            Ty::Unit,
            vec![mut_ref(i32_ty.clone()), mut_ref(i32_ty.clone())],
            CoreCallOp::MemSwap { ty: i32_ty.clone() },
        )
        .is_ok()
    );
    assert!(
        call_body(
            Ty::Unit,
            vec![mut_ref(box_u8.clone()), mut_ref(box_u8.clone())],
            CoreCallOp::MemSwap { ty: box_u8 },
        )
        .is_ok()
    );
    let ref_u8 = shared_ref(u8_ty());
    for (label, dst_ty, args, op) in [
        (
            "mem_swap_shared_ref_arg",
            Ty::Unit,
            vec![shared_ref(i32_ty.clone()), mut_ref(i32_ty.clone())],
            CoreCallOp::MemSwap { ty: i32_ty.clone() },
        ),
        (
            "mem_swap_pointee_mismatch",
            Ty::Unit,
            vec![mut_ref(i32_ty.clone()), mut_ref(u32_ty())],
            CoreCallOp::MemSwap { ty: i32_ty.clone() },
        ),
        (
            "mem_swap_wrong_dst",
            i32_ty.clone(),
            vec![mut_ref(i32_ty.clone()), mut_ref(i32_ty.clone())],
            CoreCallOp::MemSwap { ty: i32_ty.clone() },
        ),
    ] {
        assert_invalid_call(label, dst_ty, args, op);
    }
    let mem_swap_ref_err = call_body(
        Ty::Unit,
        vec![mut_ref(ref_u8.clone()), mut_ref(ref_u8.clone())],
        CoreCallOp::MemSwap { ty: ref_u8 },
    )
    .expect_err("mem_swap_ref_ty_unsupported: expected rejection");
    assert!(
        mem_swap_ref_err.contains("outside the Profile v2 type fragment")
            || mem_swap_ref_err.contains("invalid CoreCall"),
        "mem_swap_ref_ty_unsupported: unexpected error `{mem_swap_ref_err}`"
    );

    // `core::mem::ManuallyDrop::<T>::{new, into_inner}` and `Deref`/`DerefMut`.
    let md_i32 = Ty::Struct(
        StructTy::try_new_synthetic_ptr_or_ref(
            "anneal:adt:v1:core::mem::manually_drop::ManuallyDrop<i32>".into(),
            4,
            2,
            vec![0],
            vec![i32_ty.clone()],
        )
        .expect("transparent ManuallyDrop<i32>"),
    );
    let md_i32_padded = Ty::Struct(
        StructTy::try_new_synthetic_ptr_or_ref(
            "anneal:adt:v1:padded".into(),
            8,
            2,
            vec![0],
            vec![i32_ty.clone()],
        )
        .expect("padded struct"),
    );
    let md_ref_i32 = Ty::Struct(
        StructTy::try_new_synthetic_ptr_or_ref(
            "anneal:adt:v1:core::mem::manually_drop::ManuallyDrop<&i32>".into(),
            8,
            3,
            vec![0],
            vec![shared_ref(i32_ty.clone())],
        )
        .expect("transparent ManuallyDrop<&i32>"),
    );
    assert!(
        call_body(
            md_i32.clone(),
            vec![i32_ty.clone()],
            CoreCallOp::ManuallyDropNew { ty: i32_ty.clone() },
        )
        .is_ok()
    );
    assert!(
        call_body(
            md_ref_i32.clone(),
            vec![shared_ref(i32_ty.clone())],
            CoreCallOp::ManuallyDropNew { ty: shared_ref(i32_ty.clone()) },
        )
        .is_ok()
    );
    assert!(
        call_body(
            i32_ty.clone(),
            vec![md_i32.clone()],
            CoreCallOp::ManuallyDropIntoInner { ty: i32_ty.clone() },
        )
        .is_ok()
    );
    assert!(
        call_body(
            shared_ref(i32_ty.clone()),
            vec![shared_ref(md_i32.clone())],
            CoreCallOp::ManuallyDropDeref {
                mutability: Mutability::Shared,
                ty: i32_ty.clone(),
            },
        )
        .is_ok()
    );
    assert!(
        call_body(
            mut_ref(i32_ty.clone()),
            vec![mut_ref(md_i32.clone())],
            CoreCallOp::ManuallyDropDeref {
                mutability: Mutability::Mut,
                ty: i32_ty.clone(),
            },
        )
        .is_ok()
    );
    for (label, dst_ty, args, op) in [
        (
            "manually_drop_new_padded_dst",
            md_i32_padded.clone(),
            vec![i32_ty.clone()],
            CoreCallOp::ManuallyDropNew { ty: i32_ty.clone() },
        ),
        (
            "manually_drop_new_arg_mismatch",
            md_i32.clone(),
            vec![u32_ty()],
            CoreCallOp::ManuallyDropNew { ty: i32_ty.clone() },
        ),
        (
            "manually_drop_into_inner_padded_arg",
            i32_ty.clone(),
            vec![md_i32_padded],
            CoreCallOp::ManuallyDropIntoInner { ty: i32_ty.clone() },
        ),
        (
            "manually_drop_into_inner_dst_mismatch",
            u32_ty(),
            vec![md_i32.clone()],
            CoreCallOp::ManuallyDropIntoInner { ty: i32_ty.clone() },
        ),
        (
            "manually_drop_deref_mut_mismatch",
            mut_ref(i32_ty.clone()),
            vec![shared_ref(md_i32.clone())],
            CoreCallOp::ManuallyDropDeref {
                mutability: Mutability::Mut,
                ty: i32_ty.clone(),
            },
        ),
        (
            "manually_drop_deref_shared_to_mut",
            mut_ref(i32_ty.clone()),
            vec![shared_ref(md_i32)],
            CoreCallOp::ManuallyDropDeref {
                mutability: Mutability::Shared,
                ty: i32_ty.clone(),
            },
        ),
    ] {
        assert_invalid_call(label, dst_ty, args, op);
    }
    // `ManuallyDropNew` on a heap-owning type refuses a copied operand.
    let box_u32 = Ty::Box { pointee: Box::new(u32_ty()) };
    let md_box_u32 = Ty::Struct(
        StructTy::try_new_synthetic_ptr_or_ref(
            "anneal:adt:v1:core::mem::manually_drop::ManuallyDrop<Box<u32>>".into(),
            8,
            3,
            vec![0],
            vec![box_u32.clone()],
        )
        .expect("transparent ManuallyDrop<Box<u32>>"),
    );
    assert!(
        Body::try_new(
            1,
            true,
            vec![md_box_u32, box_u32.clone()],
            vec![
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::CoreCall {
                        op: CoreCallOp::ManuallyDropNew { ty: box_u32 },
                        args: vec![Operand::Copy { local: 1 }],
                        dst: Place { local: 0, projection: Vec::new() },
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
            ],
            "demo::md_box_copy".into(),
        )
        .is_err()
    );
}

#[test]
fn raw_ptr_core_calls_enforce_move_definitely_disjoint() {
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let raw_const_u32 =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty.clone()) };
    let raw_mut_u32 =
        Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u32_ty.clone()) };
    let pair_ptr_ty = Ty::Tuple { fields: vec![raw_const_u32.clone()] };
    let mk_body = |local_tys: Vec<Ty>, op: CoreCallOp, args: Vec<Operand>, dst_local: u32| {
        Body::try_new(
            1,
            true,
            local_tys,
            vec![
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::CoreCall {
                        op,
                        args,
                        dst: Place { local: dst_local, projection: Vec::new() },
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
            ],
            "demo::ptr_move_disjoint".into(),
        )
    };

    // 1. Projected `CopyPlace` is accepted (matches
    //    `moveDefinitelyDisjoint`).
    assert!(
        mk_body(
            vec![u32_ty.clone(), pair_ptr_ty.clone()],
            CoreCallOp::PtrReadUnaligned {
                mutability: Mutability::Shared,
                ty: u32_ty.clone(),
            },
            vec![Operand::CopyPlace {
                place: Place {
                    local: 1,
                    projection: vec![PlaceElem::Field {
                        index: 0,
                        ty: raw_const_u32.clone(),
                    }],
                },
            }],
            0,
        )
        .is_ok()
    );

    // 2. Projected `MovePlace` is rejected fail-closed.
    let err_mp = mk_body(
        vec![u32_ty.clone(), pair_ptr_ty],
        CoreCallOp::PtrReadUnaligned {
            mutability: Mutability::Shared,
            ty: u32_ty.clone(),
        },
        vec![Operand::MovePlace {
            place: Place {
                local: 1,
                projection: vec![PlaceElem::Field { index: 0, ty: raw_const_u32 }],
            },
        }],
        0,
    )
    .unwrap_err();
    assert!(err_mp.contains("projected MovePlace"), "{err_mp}");

    // 3. `dst.local` aliasing a `Move` operand is rejected fail-closed.
    let raw_mut_unit =
        Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Unit) };
    let err_alias = mk_body(
        vec![Ty::Unit, raw_mut_unit],
        CoreCallOp::PtrWriteUnaligned { ty: Ty::Unit },
        vec![Operand::Copy { local: 1 }, Operand::Move { local: 0 }],
        0,
    )
    .unwrap_err();
    assert!(err_alias.contains("aliases a Move operand"), "{err_alias}");

    // 4. Duplicate `Move` operand local is rejected fail-closed.
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let err_dup = mk_body(
        vec![Ty::Unit, raw_mut_u32.clone(), usize_ty],
        CoreCallOp::PtrCopyNonoverlapping {
            src_mutability: Mutability::Mut,
            elem: u32_ty.clone(),
        },
        vec![
            Operand::Move { local: 1 },
            Operand::Move { local: 1 },
            Operand::Copy { local: 2 },
        ],
        0,
    )
    .unwrap_err();
    assert!(err_dup.contains("duplicate Move operand"), "{err_dup}");

    // 5. `CoreCallOp::PtrCast` enforces `check_move_definitely_disjoint`:
    //    aliased move/dst and projected `MovePlace` fail closed, while
    //    `Copy` and disjoint `Move` pass.
    let raw_mut_u8 = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Int(IntTy { width: IntWidth::I8, signed: false })),
    };
    let pair_mut_ptr_ty = Ty::Tuple { fields: vec![raw_mut_u32.clone()] };
    let err_cast_alias = mk_body(
        vec![raw_mut_u8.clone(), raw_mut_u32.clone()],
        CoreCallOp::PtrCast { mutability: Mutability::Mut },
        vec![Operand::Move { local: 0 }],
        0,
    )
    .unwrap_err();
    assert!(err_cast_alias.contains("aliases a Move operand"), "{err_cast_alias}");

    let err_cast_proj = mk_body(
        vec![raw_mut_u8.clone(), pair_mut_ptr_ty],
        CoreCallOp::PtrCast { mutability: Mutability::Mut },
        vec![Operand::MovePlace {
            place: Place {
                local: 1,
                projection: vec![PlaceElem::Field { index: 0, ty: raw_mut_u32.clone() }],
            },
        }],
        0,
    )
    .unwrap_err();
    assert!(err_cast_proj.contains("projected MovePlace"), "{err_cast_proj}");

    assert!(
        mk_body(
            vec![raw_mut_u8.clone(), raw_mut_u32.clone()],
            CoreCallOp::PtrCast { mutability: Mutability::Mut },
            vec![Operand::Copy { local: 0 }],
            0,
        )
        .is_ok()
    );
    assert!(
        mk_body(
            vec![raw_mut_u8, raw_mut_u32.clone()],
            CoreCallOp::PtrCast { mutability: Mutability::Mut },
            vec![Operand::Move { local: 1 }],
            0,
        )
        .is_ok()
    );

    // 6. `CoreCallOp::PtrSliceFromRawParts` enforces
    //    `check_move_definitely_disjoint`: projected `MovePlace` fails closed,
    //    while disjoint `Move` passes.
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let raw_mut_u32_slice = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Slice { elem: Box::new(u32_ty.clone()) }),
    };
    let pair_mut_u32 = Ty::Tuple { fields: vec![raw_mut_u32.clone()] };
    let err_sfrp_proj = mk_body(
        vec![raw_mut_u32_slice.clone(), pair_mut_u32, usize_ty.clone()],
        CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Mut, elem: u32_ty.clone() },
        vec![
            Operand::MovePlace {
                place: Place {
                    local: 1,
                    projection: vec![PlaceElem::Field { index: 0, ty: raw_mut_u32.clone() }],
                },
            },
            Operand::Copy { local: 2 },
        ],
        0,
    )
    .unwrap_err();
    assert!(err_sfrp_proj.contains("projected MovePlace"), "{err_sfrp_proj}");

    assert!(
        mk_body(
            vec![raw_mut_u32_slice, raw_mut_u32, usize_ty],
            CoreCallOp::PtrSliceFromRawParts { mutability: Mutability::Mut, elem: u32_ty },
            vec![Operand::Move { local: 1 }, Operand::Move { local: 2 }],
            0,
        )
        .is_ok()
    );
}

#[test]
fn ptr_read_write_copy_swap_ir_validation_and_move_disjoint() {
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let raw_const_u32 =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty.clone()) };
    let raw_mut_u32 =
        Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u32_ty.clone()) };
    let raw_const_u8 =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
    let raw_mut_u8 =
        Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u8_ty.clone()) };

    let mk_body = |local_tys: Vec<Ty>, op: CoreCallOp, args: Vec<Operand>| {
        Body::try_new(
            local_tys.len() - 1,
            false,
            local_tys,
            vec![
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::CoreCall {
                        op,
                        args,
                        dst: Place { local: 0, projection: Vec::new() },
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
            ],
            "demo::ptr_rw_copy_swap".into(),
        )
    };

    // Valid signatures for all five ops.
    assert!(
        mk_body(
            vec![u32_ty.clone(), raw_const_u32.clone()],
            CoreCallOp::PtrRead { mutability: Mutability::Shared, ty: u32_ty.clone() },
            vec![Operand::Copy { local: 1 }],
        )
        .is_ok()
    );
    assert!(
        mk_body(
            vec![u32_ty.clone(), raw_mut_u32.clone()],
            CoreCallOp::PtrRead { mutability: Mutability::Mut, ty: u32_ty.clone() },
            vec![Operand::Copy { local: 1 }],
        )
        .is_ok()
    );
    assert!(
        mk_body(
            vec![Ty::Unit, raw_mut_u32.clone(), u32_ty.clone()],
            CoreCallOp::PtrWrite { ty: u32_ty.clone() },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    assert!(
        mk_body(
            vec![Ty::Unit, raw_const_u32.clone(), raw_mut_u32.clone(), usize_ty.clone()],
            CoreCallOp::PtrCopy {
                src_mutability: Mutability::Shared,
                elem: u32_ty.clone(),
            },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }, Operand::Copy { local: 3 }],
        )
        .is_ok()
    );
    assert!(
        mk_body(
            vec![Ty::Unit, raw_mut_u32.clone(), raw_const_u32.clone(), usize_ty.clone()],
            CoreCallOp::PtrCopyFrom { elem: u32_ty.clone() },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }, Operand::Copy { local: 3 }],
        )
        .is_ok()
    );
    assert!(
        mk_body(
            vec![Ty::Unit, raw_mut_u32.clone(), raw_mut_u32.clone()],
            CoreCallOp::PtrSwap { ty: u32_ty.clone() },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );

    // Reject mutability / return / pointee mismatches fail-closed.
    assert!(
        mk_body(
            vec![Ty::Unit, raw_const_u32.clone(), u32_ty.clone()],
            CoreCallOp::PtrWrite { ty: u32_ty.clone() },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_err()
    );
    assert!(
        mk_body(
            vec![u8_ty.clone(), raw_const_u32.clone()],
            CoreCallOp::PtrRead { mutability: Mutability::Shared, ty: u32_ty.clone() },
            vec![Operand::Copy { local: 1 }],
        )
        .is_err()
    );
    assert!(
        mk_body(
            vec![Ty::Unit, raw_const_u32.clone(), raw_const_u32.clone(), usize_ty.clone()],
            CoreCallOp::PtrCopy {
                src_mutability: Mutability::Shared,
                elem: u32_ty.clone(),
            },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }, Operand::Copy { local: 3 }],
        )
        .is_err()
    );
    assert!(
        mk_body(
            vec![Ty::Unit, raw_const_u8, raw_mut_u8],
            CoreCallOp::PtrSwap { ty: u8_ty },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_err()
    );

    // Reject duplicate Move operands via `check_move_definitely_disjoint`.
    let err_dup = mk_body(
        vec![Ty::Unit, raw_mut_u32],
        CoreCallOp::PtrSwap { ty: u32_ty },
        vec![Operand::Move { local: 1 }, Operand::Move { local: 1 }],
    )
    .unwrap_err();
    assert!(err_dup.contains("duplicate Move operand"), "{err_dup}");
}

#[test]
fn slice_as_ptr_and_from_raw_parts_ir_validation() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let slice_u8 = Ty::Slice { elem: Box::new(u8_ty.clone()) };
    let ref_slice = |m| Ty::Ref { mutability: m, pointee: Box::new(slice_u8.clone()) };
    let raw_u8 = |m| Ty::RawPtr { mutability: m, pointee: Box::new(u8_ty.clone()) };

    let mk_tb = |arg_count: usize, local_tys: Vec<Ty>, op: CoreCallOp, args: Vec<Operand>| {
        Body::try_new_with_mode(
            arg_count,
            true,
            local_tys,
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args,
                        dst: Place { local: 0, projection: vec![] },
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
            ],
            "test::slice_raw_parts".into(),
            BTreeSet::new(),
            AbiKind::Rust,
            AliasingMode::TreeBorrowsV3,
        )
    };

    assert!(
        mk_tb(
            1,
            vec![raw_u8(Mutability::Shared), ref_slice(Mutability::Shared)],
            CoreCallOp::SliceAsPtr { elem: u8_ty.clone() },
            vec![Operand::Copy { local: 1 }],
        )
        .is_ok()
    );
    assert!(
        mk_tb(
            1,
            vec![raw_u8(Mutability::Mut), ref_slice(Mutability::Mut)],
            CoreCallOp::SliceAsMutPtr { elem: u8_ty.clone() },
            vec![Operand::Move { local: 1 }],
        )
        .is_ok()
    );
    assert!(
        mk_tb(
            2,
            vec![ref_slice(Mutability::Shared), raw_u8(Mutability::Shared), usize_ty.clone()],
            CoreCallOp::SliceFromRawParts { elem: u8_ty.clone() },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    assert!(
        mk_tb(
            2,
            vec![ref_slice(Mutability::Mut), raw_u8(Mutability::Mut), usize_ty.clone()],
            CoreCallOp::SliceFromRawPartsMut { elem: u8_ty.clone() },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );

    assert!(
        mk_tb(
            1,
            vec![raw_u8(Mutability::Mut), ref_slice(Mutability::Shared)],
            CoreCallOp::SliceAsMutPtr { elem: u8_ty.clone() },
            vec![Operand::Copy { local: 1 }],
        )
        .is_err()
    );
    assert!(
        mk_tb(
            2,
            vec![ref_slice(Mutability::Mut), raw_u8(Mutability::Shared), usize_ty],
            CoreCallOp::SliceFromRawPartsMut { elem: u8_ty.clone() },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_err()
    );

    let v2_err = Body::try_new(
        1,
        false,
        vec![raw_u8(Mutability::Shared), ref_slice(Mutability::Shared)],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::SliceAsPtr { elem: u8_ty },
                    args: vec![Operand::Copy { local: 1 }],
                    dst: Place { local: 0, projection: vec![] },
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
        ],
        "test::slice_as_ptr_v2_refused".into(),
    )
    .unwrap_err();
    assert!(v2_err.contains("mixes reference and raw-pointer locals"), "{v2_err}");
}

#[test]
fn fmt_write_str_ir_validation_matrix() {
    let mut_fmt = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::FmtFormatter),
    };
    let shared_fmt = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::FmtFormatter),
    };
    let shared_str = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Str),
    };
    let zst_err = Ty::Struct(
        StructTy::try_new_synthetic("anneal:adt:v1:core::fmt::Error".into(), 0, 0, vec![], vec![])
            .unwrap(),
    );
    let ok_v = Ty::Struct(StructTy::try_new(981, 1, 0, vec![0], vec![Ty::Unit]).unwrap());
    let err_v = Ty::Struct(StructTy::try_new(982, 1, 0, vec![0], vec![zst_err]).unwrap());
    let fmt_result = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            980,
            false,
            1,
            0,
            IntTy { width: IntWidth::Isize, signed: true },
            vec![0, 1],
            0,
            IntTy { width: IntWidth::I8, signed: false },
            (0, 1),
            AdtTagEncoding::Direct,
            vec![ok_v, err_v],
        )
        .unwrap(),
    ));
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let bad_err_v = Ty::Struct(StructTy::try_new(984, 2, 0, vec![1], vec![u8_ty.clone()]).unwrap());
    let bad_ok_v = Ty::Struct(StructTy::try_new(983, 2, 0, vec![1], vec![Ty::Unit]).unwrap());
    let non_zst_err_result = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            985,
            false,
            2,
            0,
            IntTy { width: IntWidth::Isize, signed: true },
            vec![0, 1],
            0,
            IntTy { width: IntWidth::I8, signed: false },
            (0, 1),
            AdtTagEncoding::Direct,
            vec![bad_ok_v, bad_err_v],
        )
        .unwrap(),
    ));

    let mk = |dst: Ty, args: Vec<Ty>| {
        let mut locals = vec![dst];
        let ops: Vec<_> = (1..=args.len() as u32).map(|i| Operand::Move { local: i }).collect();
        locals.extend(args);
        Body::try_new(
            locals.len() - 1,
            false,
            locals,
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op: CoreCallOp::FmtWriteStr,
                        args: ops,
                        dst: Place { local: 0, projection: vec![] },
                        target: Some(1),
                        unwind: UnwindAction::Unreachable,
                    },
                    cleanup: false,
                },
                Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
            ],
            "test::fmt_write_str".into(),
        )
    };

    assert!(mk(fmt_result.clone(), vec![mut_fmt.clone(), shared_str.clone()]).is_ok());

    for (label, dst, args) in [
        ("shared_fmt", fmt_result.clone(), vec![shared_fmt, shared_str.clone()]),
        ("wrong_arity_one", fmt_result.clone(), vec![mut_fmt.clone()]),
        (
            "wrong_second_arg",
            fmt_result.clone(),
            vec![
                mut_fmt.clone(),
                Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty) },
            ],
        ),
        ("unit_dst", Ty::Unit, vec![mut_fmt.clone(), shared_str.clone()]),
        ("non_zst_err_dst", non_zst_err_result, vec![mut_fmt, shared_str]),
    ] {
        assert!(mk(dst, args).is_err(), "FmtWriteStr must reject {label}");
    }
}

#[test]
fn simd_core_call_ops_validate_signatures() {
    let u32_elem = SimdElemTy::Int(IntTy { width: IntWidth::I32, signed: false });
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let i32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: true });
    let simd4 = Ty::Simd { elem: u32_elem, lanes: 4, align_log2: 4 };
    let arr4 = Ty::Array { elem: Box::new(u32_ty.clone()), len: 4 };
    let arr3 = Ty::Array { elem: Box::new(u32_ty.clone()), len: 3 };
    let bad_simd = Ty::Simd { elem: u32_elem, lanes: 3, align_log2: 4 };

    let mk = |dst: Ty, args: Vec<Ty>, op: CoreCallOp| {
        let mut locals = vec![dst];
        let ops: Vec<_> = (1..=args.len() as u32).map(|i| Operand::Move { local: i }).collect();
        locals.extend(args);
        Body::try_new(
            locals.len() - 1,
            false,
            locals,
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args: ops,
                        dst: Place { local: 0, projection: vec![] },
                        target: Some(1),
                        unwind: UnwindAction::Unreachable,
                    },
                    cleanup: false,
                },
                Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
            ],
            "test::simd_core_call".into(),
        )
    };

    assert!(mk(simd4.clone(), vec![u32_ty.clone()], CoreCallOp::SimdSplat { ty: simd4.clone() }).is_ok());
    assert!(
        mk(simd4.clone(), vec![arr4.clone()], CoreCallOp::SimdFromArray { ty: simd4.clone() })
            .is_ok()
    );
    assert!(
        mk(arr4.clone(), vec![simd4.clone()], CoreCallOp::SimdToArray { ty: simd4.clone() }).is_ok()
    );

    for (label, dst, args, op) in [
        (
            "splat_wrong_lane_signedness",
            simd4.clone(),
            vec![i32_ty],
            CoreCallOp::SimdSplat { ty: simd4.clone() },
        ),
        (
            "splat_unadmitted_simd",
            bad_simd.clone(),
            vec![u32_ty],
            CoreCallOp::SimdSplat { ty: bad_simd },
        ),
        (
            "from_array_wrong_len",
            simd4.clone(),
            vec![arr3.clone()],
            CoreCallOp::SimdFromArray { ty: simd4.clone() },
        ),
        (
            "to_array_wrong_dst_len",
            arr3,
            vec![simd4.clone()],
            CoreCallOp::SimdToArray { ty: simd4 },
        ),
    ] {
        assert!(mk(dst, args, op).is_err(), "SIMD CoreCallOp must reject {label}");
    }
}

#[test]
fn non_null_and_ptr_as_ref_core_calls_require_tree_borrows() {
    let non_null = |pointee: Ty| Ty::NonNull { pointee: Box::new(pointee) };
    let rf = |m: Mutability, pointee: Ty| Ty::Ref { mutability: m, pointee: Box::new(pointee) };
    let raw = |m: Mutability, pointee: Ty| Ty::RawPtr { mutability: m, pointee: Box::new(pointee) };
    let opt = |elem: Ty| Ty::Option { elem: Box::new(elem) };
    let call = |mode: AliasingMode, dst_ty: Ty, arg_tys: Vec<Ty>, op: CoreCallOp| {
        let arg_count = arg_tys.len();
        let args = (0..arg_count).map(|i| Operand::Copy { local: (i + 1) as u32 }).collect();
        let mut locals = vec![dst_ty];
        locals.extend(arg_tys);
        Body::try_new_with_mode(
            arg_count,
            false,
            locals,
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args,
                        dst: place(0, vec![]),
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
            ],
            "rust-path-v1::non_null_tb_sig_guard".into(),
            BTreeSet::new(),
            AbiKind::Rust,
            mode,
        )
    };
    let tb = AliasingMode::TreeBorrowsV3;
    let (shared, mutable) = (Mutability::Shared, Mutability::Mut);

    // Accepted under Profile v3 Tree Borrows.
    let accepted = [
        // `NonNull::as_ref(&self) -> &T` and
        // `NonNull::as_mut(&mut self) -> &mut T`.
        (
            rf(shared, u32_ty()),
            vec![rf(shared, non_null(u32_ty()))],
            CoreCallOp::NonNullAsRef { mutability: shared, pointee: u32_ty() },
        ),
        (
            rf(mutable, u32_ty()),
            vec![rf(mutable, non_null(u32_ty()))],
            CoreCallOp::NonNullAsRef { mutability: mutable, pointee: u32_ty() },
        ),
        // `<NonNull<T> as PartialEq>::eq(&self, &Self) -> bool`.
        (
            Ty::Bool,
            vec![rf(shared, non_null(u32_ty())), rf(shared, non_null(u32_ty()))],
            CoreCallOp::NonNullEq { pointee: u32_ty() },
        ),
        // `<*const T>::as_ref`, `<*mut T>::as_ref`, `<*mut T>::as_mut`.
        (
            opt(rf(shared, u32_ty())),
            vec![raw(shared, u32_ty())],
            CoreCallOp::PtrAsRef {
                ptr_mutability: shared,
                ref_mutability: shared,
                pointee: u32_ty(),
            },
        ),
        (
            opt(rf(shared, u32_ty())),
            vec![raw(mutable, u32_ty())],
            CoreCallOp::PtrAsRef {
                ptr_mutability: mutable,
                ref_mutability: shared,
                pointee: u32_ty(),
            },
        ),
        (
            opt(rf(mutable, u32_ty())),
            vec![raw(mutable, u32_ty())],
            CoreCallOp::PtrAsRef {
                ptr_mutability: mutable,
                ref_mutability: mutable,
                pointee: u32_ty(),
            },
        ),
    ];
    for (dst_ty, arg_tys, op) in accepted {
        assert!(
            call(tb, dst_ty.clone(), arg_tys.clone(), op.clone()).is_ok(),
            "TB must accept {op:?}"
        );
        // Profile v2 refuses every one: each body mixes a reference with a
        // raw pointer or `NonNull`.
        let err = call(AliasingMode::NoAliasingV2, dst_ty, arg_tys, op.clone())
            .expect_err(&format!("Profile v2 must refuse {op:?}"));
        assert!(!err.is_empty());
    }

    // Signature mismatches are refused even under Tree Borrows.
    let rejected = [
        (
            "non_null_as_ref_mutability_mismatch",
            rf(mutable, u32_ty()),
            vec![rf(shared, non_null(u32_ty()))],
            CoreCallOp::NonNullAsRef { mutability: mutable, pointee: u32_ty() },
        ),
        (
            "non_null_as_ref_dst_mutability",
            rf(mutable, u32_ty()),
            vec![rf(shared, non_null(u32_ty()))],
            CoreCallOp::NonNullAsRef { mutability: shared, pointee: u32_ty() },
        ),
        (
            "non_null_as_ref_pointee",
            rf(shared, u8_ty()),
            vec![rf(shared, non_null(u32_ty()))],
            CoreCallOp::NonNullAsRef { mutability: shared, pointee: u32_ty() },
        ),
        (
            "non_null_as_ref_by_value_recv",
            rf(shared, u32_ty()),
            vec![non_null(u32_ty())],
            CoreCallOp::NonNullAsRef { mutability: shared, pointee: u32_ty() },
        ),
        (
            "non_null_eq_dst",
            u32_ty(),
            vec![rf(shared, non_null(u32_ty())), rf(shared, non_null(u32_ty()))],
            CoreCallOp::NonNullEq { pointee: u32_ty() },
        ),
        (
            "non_null_eq_rhs_pointee",
            Ty::Bool,
            vec![rf(shared, non_null(u32_ty())), rf(shared, non_null(u8_ty()))],
            CoreCallOp::NonNullEq { pointee: u32_ty() },
        ),
        (
            "non_null_eq_mut_ref",
            Ty::Bool,
            vec![rf(mutable, non_null(u32_ty())), rf(shared, non_null(u32_ty()))],
            CoreCallOp::NonNullEq { pointee: u32_ty() },
        ),
        (
            "non_null_eq_by_value",
            Ty::Bool,
            vec![non_null(u32_ty()), non_null(u32_ty())],
            CoreCallOp::NonNullEq { pointee: u32_ty() },
        ),
        (
            "ptr_as_ref_const_to_mut",
            opt(rf(mutable, u32_ty())),
            vec![raw(shared, u32_ty())],
            CoreCallOp::PtrAsRef {
                ptr_mutability: shared,
                ref_mutability: mutable,
                pointee: u32_ty(),
            },
        ),
        (
            "ptr_as_ref_arg_mutability",
            opt(rf(shared, u32_ty())),
            vec![raw(shared, u32_ty())],
            CoreCallOp::PtrAsRef {
                ptr_mutability: mutable,
                ref_mutability: shared,
                pointee: u32_ty(),
            },
        ),
        (
            "ptr_as_ref_bare_ref_dst",
            rf(shared, u32_ty()),
            vec![raw(shared, u32_ty())],
            CoreCallOp::PtrAsRef {
                ptr_mutability: shared,
                ref_mutability: shared,
                pointee: u32_ty(),
            },
        ),
        (
            "ptr_as_ref_non_null_arg",
            opt(rf(shared, u32_ty())),
            vec![non_null(u32_ty())],
            CoreCallOp::PtrAsRef {
                ptr_mutability: mutable,
                ref_mutability: shared,
                pointee: u32_ty(),
            },
        ),
        (
            "ptr_as_ref_unsized",
            opt(rf(shared, Ty::Str)),
            vec![raw(shared, Ty::Str)],
            CoreCallOp::PtrAsRef {
                ptr_mutability: shared,
                ref_mutability: shared,
                pointee: Ty::Str,
            },
        ),
    ];
    for (label, dst_ty, arg_tys, op) in rejected {
        let err = call(tb, dst_ty, arg_tys, op)
            .expect_err(&format!("{label}: expected CoreCall rejection"));
        assert!(err.contains("invalid CoreCall"), "{label}: unexpected error `{err}`");
    }

    // `&*mut T` is a Tree Borrows local (`Ty::is_supported_tb_pointee`), so a
    // raw-pointer receiver for `NonNull::as_ref` reaches, and is refused by,
    // the signature check.
    let err = call(
        tb,
        rf(shared, u32_ty()),
        vec![rf(shared, raw(mutable, u32_ty()))],
        CoreCallOp::NonNullAsRef { mutability: shared, pointee: u32_ty() },
    )
    .expect_err("non_null_as_ref_raw_recv: expected rejection");
    assert!(err.contains("invalid CoreCall"), "{err}");
}
