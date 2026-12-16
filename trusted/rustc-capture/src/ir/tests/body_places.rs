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
fn float_unary_and_binary_type_checks() {
    let f32_ty = Ty::Float { width: FloatWidth::F32 };
    let f64_ty = Ty::Float { width: FloatWidth::F64 };
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });

    // `UnOp::Neg` admits `f32 -> f32` and `f64 -> f64`, rejects width/type
    // mismatches, and `UnOp::Not` stays refused on floats.
    assert!(check_unary_types(UnOp::Neg, &f32_ty, &f32_ty).is_ok());
    assert!(check_unary_types(UnOp::Neg, &f64_ty, &f64_ty).is_ok());
    assert!(check_unary_types(UnOp::Neg, &f32_ty, &f64_ty).is_err());
    assert!(check_unary_types(UnOp::Neg, &f32_ty, &u32_ty).is_err());
    assert!(check_unary_types(UnOp::Not, &f32_ty, &f32_ty).is_err());
    assert!(check_unary_types(UnOp::Not, &f64_ty, &f64_ty).is_err());

    // IEEE-754 comparisons admit same-width `f32`/`f64` into `bool` and reject
    // mixed widths, mixed float/int operands, and non-`bool` destinations.
    for op in [BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge] {
        assert!(check_binary_types(op, &f32_ty, &f32_ty, &Ty::Bool).is_ok());
        assert!(check_binary_types(op, &f64_ty, &f64_ty, &Ty::Bool).is_ok());
        assert!(check_binary_types(op, &f32_ty, &f64_ty, &Ty::Bool).is_err());
        assert!(check_binary_types(op, &f32_ty, &u32_ty, &Ty::Bool).is_err());
        assert!(check_binary_types(op, &f32_ty, &f32_ty, &f32_ty).is_err());
    }

    // Float arithmetic, `Cmp`, bitwise, and shift operators stay refused.
    for op in [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Rem,
        BinOp::BitAnd,
        BinOp::BitOr,
        BinOp::BitXor,
        BinOp::Shl,
        BinOp::Shr,
    ] {
        assert!(check_binary_types(op, &f32_ty, &f32_ty, &f32_ty).is_err());
        assert!(check_binary_types(op, &f64_ty, &f64_ty, &f64_ty).is_err());
    }
    assert!(check_binary_types(BinOp::Cmp, &f32_ty, &f32_ty, &Ty::Ordering).is_err());
}

#[test]
fn body_try_new_checks_box_as_ref_cast_mutability() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let box_u8 = Ty::Box { pointee: Box::new(u8_ty.clone()) };
    let shared_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
    let mut_ref = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(u8_ty) };
    assert!(
        Body::try_new(
            1,
            false,
            vec![shared_ref.clone(), box_u8.clone()],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Cast {
                        cast_kind: CastKind::BoxAsRef,
                        operand: Operand::Copy { local: 1 },
                        ty: shared_ref,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "box_as_ref_ok".into(),
        )
        .is_ok()
    );
    assert!(
        Body::try_new(
            1,
            false,
            vec![mut_ref.clone(), box_u8],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Cast {
                        cast_kind: CastKind::BoxAsRef,
                        operand: Operand::Copy { local: 1 },
                        ty: mut_ref,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "box_as_ref_mut_err".into(),
        )
        .is_err()
    );
}

#[test]
fn transmute_casts_admit_plain_data_raw_ptrs_and_same_extent_shared_refs_and_refuse_others() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let u16_ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let i32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: true });
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let f32_ty = Ty::Float { width: FloatWidth::F32 };
    let f64_ty = Ty::Float { width: FloatWidth::F64 };
    let nz_u32 = Ty::NonZero(IntTy { width: IntWidth::I32, signed: false });
    let arr4_u8 = Ty::Array { elem: Box::new(u8_ty.clone()), len: 4 };
    let arr24_u8 = Ty::Array { elem: Box::new(u8_ty.clone()), len: 24 };
    let opt_bool = Ty::Option { elem: Box::new(Ty::Bool) };
    let vec_u8 = Ty::Vec { elem: Box::new(u8_ty.clone()) };
    let box_u8 = Ty::Box { pointee: Box::new(u8_ty.clone()) };
    let raw = |mutability, pointee: &Ty| Ty::RawPtr {
        mutability,
        pointee: Box::new(pointee.clone()),
    };
    let sref = |mutability, pointee: &Ty| Ty::Ref {
        mutability,
        pointee: Box::new(pointee.clone()),
    };
    let u8_slice = Ty::Slice { elem: Box::new(u8_ty.clone()) };
    let u16_slice = Ty::Slice { elem: Box::new(u16_ty.clone()) };

    // Admitted plain-data transmutes of equal byte size.
    for (src, dst) in [
        (&u32_ty, &i32_ty),
        (&u32_ty, &f32_ty),
        (&usize_ty, &f64_ty),
        (&arr4_u8, &f32_ty),
        (&arr4_u8, &u32_ty),
        (&u8_ty, &Ty::Bool),
        (&u32_ty, &Ty::Char),
        (&u32_ty, &nz_u32),
        (&u8_ty, &Ty::Ordering),
        (&u8_ty, &opt_bool),
        (&Ty::Unit, &Ty::Never),
    ] {
        check_cast_types(CastKind::Transmute, src, dst, dst)
            .unwrap_or_else(|e| panic!("expected {src:?} -> {dst:?} admitted: {e}"));
    }

    // Admitted same-width raw pointer transmutes (no `*const -> *mut`).
    for (src, dst) in [
        (raw(Mutability::Shared, &u8_ty), raw(Mutability::Shared, &u32_ty)),
        (raw(Mutability::Mut, &u8_ty), raw(Mutability::Shared, &u32_ty)),
        (raw(Mutability::Mut, &u8_slice), raw(Mutability::Shared, &Ty::Str)),
        (raw(Mutability::Shared, &Ty::Str), raw(Mutability::Shared, &u16_slice)),
    ] {
        check_cast_types(CastKind::Transmute, &src, &dst, &dst)
            .unwrap_or_else(|e| panic!("expected {src:?} -> {dst:?} admitted: {e}"));
    }

    // Admitted same-extent shared reference transmutes.
    for (src, dst) in [
        (sref(Mutability::Shared, &u32_ty), sref(Mutability::Shared, &arr4_u8)),
        (sref(Mutability::Shared, &u8_slice), sref(Mutability::Shared, &Ty::Str)),
        (sref(Mutability::Shared, &Ty::Str), sref(Mutability::Shared, &u8_slice)),
    ] {
        check_cast_types(CastKind::Transmute, &src, &dst, &dst)
            .unwrap_or_else(|e| panic!("expected {src:?} -> {dst:?} admitted: {e}"));
    }

    // Refused transmutes: size mismatch, ptr<->int, `*const -> *mut`,
    // wide<->thin, `&mut`, mismatched ref extent, heap handles, and
    // `OverflowPair`.
    let ov_u8 = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    for (src, dst) in [
        (u8_ty.clone(), u16_ty.clone()),
        (raw(Mutability::Shared, &u8_ty), usize_ty.clone()),
        (usize_ty.clone(), raw(Mutability::Shared, &u8_ty)),
        (raw(Mutability::Shared, &u8_ty), raw(Mutability::Mut, &u8_ty)),
        (raw(Mutability::Shared, &u8_slice), raw(Mutability::Shared, &u8_ty)),
        (sref(Mutability::Shared, &u8_ty), sref(Mutability::Mut, &u8_ty)),
        (sref(Mutability::Mut, &u32_ty), sref(Mutability::Mut, &arr4_u8)),
        (sref(Mutability::Shared, &u8_ty), sref(Mutability::Shared, &u16_ty)),
        (sref(Mutability::Shared, &u8_slice), sref(Mutability::Shared, &u16_slice)),
        (sref(Mutability::Shared, &box_u8), sref(Mutability::Shared, &usize_ty)),
        (vec_u8, arr24_u8),
        (box_u8, usize_ty),
        (ov_u8, u16_ty),
    ] {
        assert!(
            check_cast_types(CastKind::Transmute, &src, &dst, &dst).is_err(),
            "expected transmute {src:?} -> {dst:?} to fail closed"
        );
    }
}

#[test]
fn coerce_shared_struct_transmutes_admit_mut_to_shared_and_refuse_upgrades_or_mismatches() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let u16_ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let u8_slice = Ty::Slice { elem: Box::new(u8_ty.clone()) };
    let rref = |mutability, pointee: &Ty| Ty::Ref {
        mutability,
        pointee: Box::new(pointee.clone()),
    };
    let raw = |mutability, pointee: &Ty| Ty::RawPtr {
        mutability,
        pointee: Box::new(pointee.clone()),
    };

    let mut_u32_wrap = Ty::Struct(
        StructTy::try_new_ptr_or_ref(101, 8, 3, vec![0], vec![rref(Mutability::Mut, &u32_ty)])
            .unwrap(),
    );
    let shr_u32_wrap = Ty::Struct(
        StructTy::try_new_ptr_or_ref(102, 8, 3, vec![0], vec![rref(Mutability::Shared, &u32_ty)])
            .unwrap(),
    );
    let shr_u16_wrap = Ty::Struct(
        StructTy::try_new_ptr_or_ref(103, 8, 3, vec![0], vec![rref(Mutability::Shared, &u16_ty)])
            .unwrap(),
    );
    let mut_slice_wrap = Ty::Struct(
        StructTy::try_new_ptr_or_ref(104, 16, 3, vec![0], vec![rref(Mutability::Mut, &u8_slice)])
            .unwrap(),
    );
    let shr_slice_wrap = Ty::Struct(
        StructTy::try_new_ptr_or_ref(
            105,
            16,
            3,
            vec![0],
            vec![rref(Mutability::Shared, &u8_slice)],
        )
        .unwrap(),
    );
    let outer_mut = Ty::Struct(
        StructTy::try_new_ptr_or_ref(106, 8, 3, vec![0], vec![mut_u32_wrap.clone()]).unwrap(),
    );
    let outer_shr = Ty::Struct(
        StructTy::try_new_ptr_or_ref(107, 8, 3, vec![0], vec![shr_u32_wrap.clone()]).unwrap(),
    );
    let pair_mut = Ty::Struct(
        StructTy::try_new_ptr_or_ref(
            108,
            16,
            3,
            vec![0, 8],
            vec![rref(Mutability::Mut, &u32_ty), u32_ty.clone()],
        )
        .unwrap(),
    );
    let pair_shr = Ty::Struct(
        StructTy::try_new_ptr_or_ref(
            109,
            16,
            3,
            vec![0, 8],
            vec![rref(Mutability::Shared, &u32_ty), u32_ty.clone()],
        )
        .unwrap(),
    );
    let pair_shr_swapped = Ty::Struct(
        StructTy::try_new_ptr_or_ref(
            110,
            16,
            3,
            vec![8, 0],
            vec![rref(Mutability::Shared, &u32_ty), u32_ty.clone()],
        )
        .unwrap(),
    );
    let raw_mut_wrap = Ty::Struct(
        StructTy::try_new_ptr_or_ref(111, 8, 3, vec![0], vec![raw(Mutability::Mut, &u32_ty)])
            .unwrap(),
    );

    // Admitted `CoerceShared` struct reference-downgrade pairs.
    for (src, dst) in [
        (&mut_u32_wrap, &shr_u32_wrap),
        (&mut_slice_wrap, &shr_slice_wrap),
        (&outer_mut, &outer_shr),
        (&pair_mut, &pair_shr),
    ] {
        check_cast_types(CastKind::Transmute, src, dst, dst)
            .unwrap_or_else(|e| panic!("expected CoerceShared {src:?} -> {dst:?} admitted: {e}"));
    }

    // Refused: `& -> &mut` upgrade, pointee mismatch, swapped field offsets,
    // raw-pointer struct, and `&mut -> &mut` distinct struct transmute.
    let mut_u32_wrap_b = Ty::Struct(
        StructTy::try_new_ptr_or_ref(112, 8, 3, vec![0], vec![rref(Mutability::Mut, &u32_ty)])
            .unwrap(),
    );
    for (src, dst) in [
        (&shr_u32_wrap, &mut_u32_wrap),
        (&mut_u32_wrap, &shr_u16_wrap),
        (&pair_mut, &pair_shr_swapped),
        (&raw_mut_wrap, &shr_u32_wrap),
        (&mut_u32_wrap, &mut_u32_wrap_b),
    ] {
        assert!(
            check_cast_types(CastKind::Transmute, src, dst, dst).is_err(),
            "expected CoerceShared {src:?} -> {dst:?} to fail closed"
        );
    }
}

#[test]
fn ptr_to_ptr_casts_admit_raw_sources_and_refuse_reference_and_const_to_mut() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let raw =
        |mutability, pointee: &Ty| Ty::RawPtr { mutability, pointee: Box::new(pointee.clone()) };
    let const_u8 = raw(Mutability::Shared, &u8_ty);
    let mut_u8 = raw(Mutability::Mut, &u8_ty);
    check_cast_types(CastKind::PtrToPtr, &mut_u8, &const_u8, &const_u8).unwrap();
    check_cast_types(CastKind::PtrToPtr, &mut_u8, &mut_u8, &mut_u8).unwrap();
    check_cast_types(CastKind::PtrToPtr, &const_u8, &const_u8, &const_u8).unwrap();
    let err = check_cast_types(CastKind::PtrToPtr, &const_u8, &mut_u8, &mut_u8).unwrap_err();
    assert!(err.contains("`*const T` to `*mut T`"), "{err}");
    let u8_slice = Ty::Slice { elem: Box::new(u8_ty.clone()) };
    let u16_ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
    let u16_slice = Ty::Slice { elem: Box::new(u16_ty.clone()) };
    let slice = |mutability| raw(mutability, &u8_slice);
    let slice16 = |mutability| raw(mutability, &u16_slice);
    for (src, dst) in [
        (Mutability::Mut, Mutability::Shared),
        (Mutability::Mut, Mutability::Mut),
        (Mutability::Shared, Mutability::Shared),
    ] {
        check_cast_types(CastKind::PtrToPtr, &slice(src), &slice(dst), &slice(dst)).unwrap();
        check_cast_types(CastKind::PtrToPtr, &slice(src), &slice16(dst), &slice16(dst)).unwrap();
        check_cast_types(CastKind::PtrToPtr, &slice16(src), &slice(dst), &slice(dst)).unwrap();
    }
    let err = check_cast_types(
        CastKind::PtrToPtr,
        &slice(Mutability::Shared),
        &slice(Mutability::Mut),
        &slice(Mutability::Mut),
    )
    .unwrap_err();
    assert!(err.contains("`*const T` to `*mut T`"), "{err}");
    let err = check_cast_types(
        CastKind::PtrToPtr,
        &slice(Mutability::Shared),
        &slice16(Mutability::Mut),
        &slice16(Mutability::Mut),
    )
    .unwrap_err();
    assert!(err.contains("`*const T` to `*mut T`"), "{err}");
    // Unsized slice element (`[str]`) and `OverflowPair` slice element stay
    // refused.
    let unsized_slice = raw(Mutability::Shared, &Ty::Slice { elem: Box::new(Ty::Str) });
    assert!(
        check_cast_types(
            CastKind::PtrToPtr,
            &unsized_slice,
            &slice(Mutability::Shared),
            &slice(Mutability::Shared),
        )
        .is_err()
    );
    assert!(
        check_cast_types(
            CastKind::PtrToPtr,
            &slice(Mutability::Shared),
            &unsized_slice,
            &unsized_slice,
        )
        .is_err()
    );
    assert!(check_cast_types(CastKind::PtrToPtr, &unsized_slice, &const_u8, &const_u8).is_err());
    let overflow_slice = raw(
        Mutability::Shared,
        &Ty::Slice {
            elem: Box::new(Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false })),
        },
    );
    let err = check_cast_types(
        CastKind::PtrToPtr,
        &slice(Mutability::Shared),
        &overflow_slice,
        &overflow_slice,
    )
    .unwrap_err();
    assert!(err.contains("overflow pair"), "{err}");
    // Wide-to-thin metadata drop (`*const/*mut [T]` -> sized thin ptr).
    check_cast_types(CastKind::PtrToPtr, &slice(Mutability::Shared), &const_u8, &const_u8).unwrap();
    check_cast_types(CastKind::PtrToPtr, &slice(Mutability::Mut), &const_u8, &const_u8).unwrap();
    check_cast_types(CastKind::PtrToPtr, &slice(Mutability::Mut), &mut_u8, &mut_u8).unwrap();
    let err = check_cast_types(CastKind::PtrToPtr, &slice(Mutability::Shared), &mut_u8, &mut_u8)
        .unwrap_err();
    assert!(err.contains("`*const T` to `*mut T`"), "{err}");
    for mutability in [Mutability::Shared, Mutability::Mut] {
        let reference = Ty::Ref { mutability, pointee: Box::new(u8_ty.clone()) };
        let err =
            check_cast_types(CastKind::PtrToPtr, &reference, &const_u8, &const_u8).unwrap_err();
        assert!(err.contains("PtrToPtr cast from reference"), "{err}");
    }
    // `PtrToInt` (`PointerExposeProvenance`) and `IntToPtr`
    // (`PointerWithExposedProvenance`) admit thin raw pointers to/from any
    // integer type and refuse unsized pointees or reference sources.
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let i64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: true });
    let i8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
    check_cast_types(CastKind::PtrToInt, &const_u8, &usize_ty, &usize_ty).unwrap();
    check_cast_types(CastKind::PtrToInt, &mut_u8, &i64_ty, &i64_ty).unwrap();
    check_cast_types(CastKind::PtrToInt, &const_u8, &i8_ty, &i8_ty).unwrap();
    assert!(
        check_cast_types(CastKind::PtrToInt, &slice(Mutability::Shared), &usize_ty, &usize_ty)
            .is_err()
    );
    assert!(check_cast_types(CastKind::PtrToInt, &const_u8, &Ty::Bool, &Ty::Bool).is_err());
    check_cast_types(CastKind::IntToPtr, &usize_ty, &const_u8, &const_u8).unwrap();
    check_cast_types(CastKind::IntToPtr, &i64_ty, &mut_u8, &mut_u8).unwrap();
    assert!(
        check_cast_types(
            CastKind::IntToPtr,
            &usize_ty,
            &slice(Mutability::Shared),
            &slice(Mutability::Shared),
        )
        .is_err()
    );
    assert!(check_cast_types(CastKind::IntToPtr, &Ty::Bool, &const_u8, &const_u8).is_err());
}

#[test]
fn binop_offset_and_unchecked_shift_type_checks() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let i8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
    let isize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let const_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
    let mut_u8 = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u8_ty.clone()) };
    let const_slice = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty.clone()) }),
    };

    // `BinOp::Offset` admits both `isize` and `usize` RHS on sized raw pointers
    // and validates cleanly through `Body::try_new` as a Profile v2 body.
    check_binary_types(BinOp::Offset, &const_u8, &isize_ty, &const_u8).unwrap();
    check_binary_types(BinOp::Offset, &const_u8, &usize_ty, &const_u8).unwrap();
    check_binary_types(BinOp::Offset, &mut_u8, &usize_ty, &mut_u8).unwrap();
    let offset_usize_body = Body::try_new(
        2,
        true,
        vec![const_u8.clone(), const_u8.clone(), usize_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Binary {
                    op: BinOp::Offset,
                    left: Operand::Copy { local: 1 },
                    right: Operand::Copy { local: 2 },
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::offset_usize_body".into(),
    )
    .expect("BinOp::Offset with usize RHS must validate in Body::try_new");
    assert!(offset_usize_body.profile_v2_trigger().is_some());
    assert!(check_binary_types(BinOp::Offset, &const_u8, &u32_ty, &const_u8).is_err());
    assert!(
        check_binary_types(
            BinOp::Offset,
            &const_u8,
            &Ty::NonZero(IntTy { width: IntWidth::Isize, signed: false }),
            &const_u8,
        )
        .is_err()
    );
    assert!(check_binary_types(BinOp::Offset, &const_slice, &usize_ty, &const_slice).is_err());
    assert!(check_binary_types(BinOp::Offset, &const_u8, &usize_ty, &mut_u8).is_err());

    // `BinOp::ShlUnchecked` / `ShrUnchecked` admit any integer RHS width and
    // require destination type to equal LHS integer type.
    for op in [BinOp::ShlUnchecked, BinOp::ShrUnchecked] {
        check_binary_types(op, &u32_ty, &u32_ty, &u32_ty).unwrap();
        check_binary_types(op, &u32_ty, &u8_ty, &u32_ty).unwrap();
        check_binary_types(op, &u32_ty, &i8_ty, &u32_ty).unwrap();
        assert!(check_binary_types(op, &u32_ty, &Ty::Bool, &u32_ty).is_err());
        assert!(check_binary_types(op, &u32_ty, &u8_ty, &u8_ty).is_err());
        assert!(check_binary_types(op, &Ty::Bool, &u8_ty, &Ty::Bool).is_err());
    }
}

#[test]
fn body_try_new_rejects_mismatched_use_and_discriminant_destination_types() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let unit_into_u8 = Body::try_new(
        0,
        false,
        vec![u8_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::unit_into_u8".into(),
    )
    .unwrap_err();
    assert!(unit_into_u8.contains("disagrees with destination local"));

    let copy_mismatch = Body::try_new(
        1,
        false,
        vec![Ty::Unit, u8_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use { operand: Operand::Copy { local: 1 }, with_retag: false },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::copy_mismatch".into(),
    )
    .unwrap_err();
    assert!(copy_mismatch.contains("disagrees with destination local"));

    assert!(
        Body::try_new(
            0,
            false,
            vec![Ty::Unit],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::unit_into_unit".into(),
        )
        .is_ok()
    );

    let ety = EnumTy::try_new(
        1,
        IntTy { width: IntWidth::Isize, signed: true },
        EnumTagRepr::ZeroSized,
        vec![42],
    )
    .unwrap();
    let discr_mismatch = Body::try_new(
        1,
        false,
        vec![u8_ty, Ty::Enum(ety.clone())],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Discriminant { place: Place { local: 1, projection: vec![] } },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::discr_mismatch".into(),
    )
    .unwrap_err();
    assert!(discr_mismatch.contains("disagrees with enum discriminant"));

    assert!(
        Body::try_new(
            0,
            false,
            vec![Ty::Enum(ety.clone())],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::Constant { ty: Ty::Enum(ety), lit: ConstLit::ZeroSized },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::zst_enum_ok".into(),
        )
        .is_ok()
    );
}

/// A fieldless enum variant aggregate mirrors
/// `Trusted.MirSemantics.evalFieldlessEnumAggregateV2`: no operands, the
/// enum as destination, and an in-range variant.
#[test]
fn body_try_new_checks_fieldless_enum_aggregates() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let ety = EnumTy::try_new(
        1,
        IntTy { width: IntWidth::I8, signed: false },
        EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
        vec![3, 7],
    )
    .unwrap();
    let body = |dst: Ty, variant_idx: usize, fields: Vec<Operand>| {
        Body::try_new(
            0,
            false,
            vec![dst],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::AggregateAdtEnum {
                        ty: Ty::Enum(ety.clone()),
                        variant_idx,
                        fields,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::make".into(),
        )
    };
    assert!(body(Ty::Enum(ety.clone()), 1, vec![]).is_ok());
    let dst = body(u8_ty.clone(), 1, vec![]).unwrap_err();
    assert!(dst.contains("disagrees with destination"), "{dst}");
    let range = body(Ty::Enum(ety.clone()), 2, vec![]).unwrap_err();
    assert!(range.contains("out of range"), "{range}");
    let field = Operand::Constant { ty: u8_ty, lit: ConstLit::Scalar { bits: 0 } };
    let fields = body(Ty::Enum(ety.clone()), 1, vec![field]).unwrap_err();
    assert!(fields.contains("has fields"), "{fields}");
}

#[test]
fn body_try_new_refuses_raw_borrow_mut_through_const_pointer() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let raw = |mutability| Ty::RawPtr { mutability, pointee: Box::new(u8_ty.clone()) };
    let body = |mutability: Mutability, dst: Ty| {
        Body::try_new(
            1,
            true,
            vec![dst, raw(Mutability::Shared)],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::AddressOf {
                        mutability,
                        place: Place { local: 1, projection: vec![PlaceElem::Deref] },
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::raw_borrow_through_const".into(),
        )
    };
    let err = body(Mutability::Mut, raw(Mutability::Mut)).unwrap_err();
    assert!(err.contains("`&raw mut` through a `*const`"), "{err}");
    body(Mutability::Shared, raw(Mutability::Shared)).unwrap();
}

#[test]
fn body_try_new_admits_only_local_field_chain_moves() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let range_from = Ty::RangeFrom { elem: Box::new(usize_ty.clone()) };
    let body = |locals: Vec<Ty>, operand: Operand| {
        Body::try_new(
            1,
            true,
            locals,
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use { operand, with_retag: false },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::projected_move".into(),
        )
    };
    // `move (_1.0)` out of a `(RangeFrom<usize>, usize)` tuple local is
    // admitted: Profile v2 deinitializes just that field.
    let tuple_locals =
        vec![range_from.clone(), Ty::Tuple { fields: vec![range_from.clone(), usize_ty.clone()] }];
    let field =
        Place { local: 1, projection: vec![PlaceElem::Field { index: 0, ty: range_from.clone() }] };
    body(tuple_locals.clone(), Operand::MovePlace { place: field.clone() }).unwrap();
    // `move ((_1 as Some).0)` out of an immediate `Option<Box<u8>>` local
    // is admitted, while the same move on an `Option` local whose address
    // is taken in the body is refused.
    let box_u8 = Ty::Box { pointee: Box::new(u8_ty.clone()) };
    let opt_box_u8 = Ty::Option { elem: Box::new(box_u8.clone()) };
    let opt_downcast = Place {
        local: 1,
        projection: vec![
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field { index: 0, ty: box_u8.clone() },
        ],
    };
    body(
        vec![box_u8.clone(), opt_box_u8.clone()],
        Operand::MovePlace { place: opt_downcast.clone() },
    )
    .unwrap();
    let promoted_opt_err = Body::try_new(
        1,
        false,
        vec![
            box_u8,
            opt_box_u8.clone(),
            Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(opt_box_u8) },
        ],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    value: Rvalue::Ref {
                        mutability: Mutability::Shared,
                        place: Place { local: 1, projection: vec![] },
                    },
                },
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::MovePlace { place: opt_downcast },
                        with_retag: false,
                    },
                },
            ],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::promoted_opt_move".into(),
    )
    .unwrap_err();
    assert!(promoted_opt_err.contains("projected move operands"), "{promoted_opt_err}");
    // `move ((_1.1).0)` out of a struct local nested in a struct local is
    // admitted: it runs in the local's stack allocation.
    let inner_struct =
        Ty::Struct(StructTy::try_new(81, 8, 3, vec![0], vec![usize_ty.clone()]).unwrap());
    let outer_struct = Ty::Struct(
        StructTy::try_new(82, 16, 3, vec![8, 0], vec![u8_ty.clone(), inner_struct.clone()])
            .unwrap(),
    );
    let struct_field = Place {
        local: 1,
        projection: vec![
            PlaceElem::Field { index: 1, ty: inner_struct },
            PlaceElem::Field { index: 0, ty: usize_ty.clone() },
        ],
    };
    body(vec![usize_ty.clone(), outer_struct], Operand::MovePlace { place: struct_field }).unwrap();
    // Refused: `move (*_1)` through a `*const u8`, a nested non-downcast
    // field move `move ((_1.0).0)` out of a tuple, and a nested move
    // `move ((_1.0)[0])` out of a tuple through a constant index, which
    // `moveTuplePathV2` does not model. Admitted: a nested variant field
    // move `move ((_1.1 as Some).0)` out of a tuple (`moveTuplePathV2`),
    // and a field move out of a non-tuple `RangeFrom<usize>` local, which
    // runs in its stack allocation.
    let ptr_locals = vec![
        u8_ty.clone(),
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) },
    ];
    let deref = Place { local: 1, projection: vec![PlaceElem::Deref] };
    let inner = Ty::Tuple { fields: vec![usize_ty.clone(), usize_ty.clone()] };
    let nested_locals =
        vec![usize_ty.clone(), Ty::Tuple { fields: vec![inner.clone(), usize_ty.clone()] }];
    let nested = Place {
        local: 1,
        projection: vec![
            PlaceElem::Field { index: 0, ty: inner },
            PlaceElem::Field { index: 0, ty: usize_ty.clone() },
        ],
    };
    let range_locals = vec![usize_ty.clone(), range_from.clone()];
    let range_field =
        Place { local: 1, projection: vec![PlaceElem::Field { index: 0, ty: usize_ty.clone() }] };
    let err = body(ptr_locals.clone(), Operand::MovePlace { place: deref.clone() }).unwrap_err();
    assert!(err.contains("projected move operands"), "{err}");
    let err =
        body(nested_locals.clone(), Operand::MovePlace { place: nested.clone() }).unwrap_err();
    assert!(err.contains("projected move operands"), "{err}");
    // `move ((_1.1 as Some).0)` out of a `(usize, Option<usize>)` tuple,
    // the shape of a `match` on a tuple temporary, is admitted too.
    let opt_usize = Ty::Option { elem: Box::new(usize_ty.clone()) };
    let opt_locals =
        vec![usize_ty.clone(), Ty::Tuple { fields: vec![usize_ty.clone(), opt_usize.clone()] }];
    let payload = Place {
        local: 1,
        projection: vec![
            PlaceElem::Field { index: 1, ty: opt_usize },
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field { index: 0, ty: usize_ty.clone() },
        ],
    };
    body(opt_locals, Operand::MovePlace { place: payload }).unwrap();
    let arr = Ty::Array { elem: Box::new(usize_ty.clone()), len: 2 };
    let arr_locals =
        vec![usize_ty.clone(), Ty::Tuple { fields: vec![arr.clone(), usize_ty.clone()] }];
    let arr_elem = Place {
        local: 1,
        projection: vec![
            PlaceElem::Field { index: 0, ty: arr },
            PlaceElem::ConstantIndex { offset: 0, min_length: 2, from_end: false },
        ],
    };
    let err = body(arr_locals, Operand::MovePlace { place: arr_elem }).unwrap_err();
    assert!(err.contains("projected move operands"), "{err}");
    body(range_locals.clone(), Operand::MovePlace { place: range_field.clone() }).unwrap();
    // Copying the same places stays admitted.
    body(tuple_locals, Operand::CopyPlace { place: field }).unwrap();
    body(ptr_locals, Operand::CopyPlace { place: deref }).unwrap();
    body(nested_locals, Operand::CopyPlace { place: nested }).unwrap();
    body(range_locals, Operand::CopyPlace { place: range_field }).unwrap();
}

pub(super) fn check_retag_guard_refuses_erasing_an_effective_retag() {
    let refusal = admit_retag(false, true).unwrap_err();
    assert!(
        refusal.contains("retagging Use rvalues on reference-bearing types are unsupported"),
        "{refusal}"
    );
    assert!(admit_retag(false, false).is_ok());
    assert!(admit_retag(true, true).is_ok());
    assert!(admit_retag(true, false).is_ok());
    for ref_ty in [
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Bool) },
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) },
        Ty::Tuple {
            fields: vec![
                Ty::Bool,
                Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) },
            ],
        },
    ] {
        assert!(!ref_ty.is_retag_noop(), "{ref_ty:?}");
        assert!(check_use_retag(&ref_ty, true).is_err(), "{ref_ty:?}");
        assert!(check_use_retag(&ref_ty, false).is_ok(), "{ref_ty:?}");
    }
    for ty in [
        Ty::Bool,
        Ty::Char,
        Ty::Str,
        Ty::Ordering,
        Ty::Unit,
        Ty::Never,
        Ty::Int(IntTy { width: IntWidth::Isize, signed: true }),
        Ty::Int(IntTy { width: IntWidth::I128, signed: false }),
        Ty::OverflowPair(IntTy { width: IntWidth::I64, signed: false }),
    ] {
        assert!(ty.is_retag_noop(), "{ty:?}");
        assert!(check_use_retag(&ty, true).is_ok(), "{ty:?}");
    }
}

#[test]
fn body_try_new_enforces_operator_cast_discriminant_and_switch_typing() {
    let u8_ity = IntTy { width: IntWidth::I8, signed: false };
    let i8_ity = IntTy { width: IntWidth::I8, signed: true };
    let u32_ity = IntTy { width: IntWidth::I32, signed: false };
    let i128_ity = IntTy { width: IntWidth::I128, signed: true };
    let u8_ty = Ty::Int(u8_ity);
    let i8_ty = Ty::Int(i8_ity);
    let u32_ty = Ty::Int(u32_ity);
    let i128_ty = Ty::Int(i128_ity);
    let ovf_u32 = Ty::OverflowPair(u32_ity);

    let one_stmt_body = |locals: Vec<Ty>, value: Rvalue| {
        Body::try_new(
            locals.len() - 1,
            false,
            locals,
            vec![Block {
                statements: vec![Statement::Assign { local: 0, value }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::stmt_check".into(),
        )
    };

    // Overflowing arithmetic requires matching `Int` operands and
    // `OverflowPair(ity)` destination.
    assert!(
        one_stmt_body(
            vec![ovf_u32.clone(), u32_ty.clone(), u32_ty.clone()],
            Rvalue::Binary {
                op: BinOp::AddWithOverflow,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![u32_ty.clone(), u32_ty.clone(), u32_ty.clone()],
            Rvalue::Binary {
                op: BinOp::AddWithOverflow,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_err()
    );

    // `Cmp` admits `Int` and `Char` -> `Ordering`, rejecting `Bool` and
    // `Ordering`; relational ops admit `Char` and reject `Ordering`.
    assert!(
        one_stmt_body(
            vec![Ty::Ordering, Ty::Char, Ty::Char],
            Rvalue::Binary {
                op: BinOp::Cmp,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Ordering, Ty::Bool, Ty::Bool],
            Rvalue::Binary {
                op: BinOp::Cmp,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_err()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Bool, Ty::Char, Ty::Char],
            Rvalue::Binary {
                op: BinOp::Lt,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Bool, Ty::Ordering, Ty::Ordering],
            Rvalue::Binary {
                op: BinOp::Eq,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_err()
    );

    // `Unary`: `Not` admits `Bool` and `Int` (rejects `Char`), `Neg` admits
    // signed `Int` (rejects unsigned `Int` and `Bool`).
    assert!(
        one_stmt_body(
            vec![i128_ty.clone(), i128_ty.clone()],
            Rvalue::Unary { op: UnOp::Neg, operand: Operand::Copy { local: 1 } },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![u32_ty.clone(), u32_ty.clone()],
            Rvalue::Unary { op: UnOp::Neg, operand: Operand::Copy { local: 1 } },
        )
        .is_err()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Char, Ty::Char],
            Rvalue::Unary { op: UnOp::Not, operand: Operand::Copy { local: 1 } },
        )
        .is_err()
    );

    // `Cast(IntToInt)`: `{int, bool, char} -> int` and `u8 -> char` only,
    // with `cast_ty == dst_ty`.
    assert!(
        one_stmt_body(
            vec![Ty::Char, u8_ty.clone()],
            Rvalue::Cast {
                cast_kind: CastKind::IntToInt,
                operand: Operand::Copy { local: 1 },
                ty: Ty::Char,
            },
        )
        .is_ok()
    );
    for bad_src in [i8_ty.clone(), u32_ty.clone(), Ty::Bool, Ty::Char] {
        assert!(
            one_stmt_body(
                vec![Ty::Char, bad_src],
                Rvalue::Cast {
                    cast_kind: CastKind::IntToInt,
                    operand: Operand::Copy { local: 1 },
                    ty: Ty::Char,
                },
            )
            .is_err()
        );
    }
    assert!(
        one_stmt_body(
            vec![u32_ty.clone(), Ty::Char],
            Rvalue::Cast {
                cast_kind: CastKind::IntToInt,
                operand: Operand::Copy { local: 1 },
                ty: u8_ty.clone(),
            },
        )
        .is_err()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Bool, u8_ty.clone()],
            Rvalue::Cast {
                cast_kind: CastKind::IntToInt,
                operand: Operand::Copy { local: 1 },
                ty: Ty::Bool,
            },
        )
        .is_err()
    );

    // `Discriminant` on `Ordering` requires `i8` destination.
    assert!(
        one_stmt_body(
            vec![i8_ty.clone(), Ty::Ordering],
            Rvalue::Discriminant { place: Place { local: 1, projection: vec![] } },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![u8_ty.clone(), Ty::Ordering],
            Rvalue::Discriminant { place: Place { local: 1, projection: vec![] } },
        )
        .is_err()
    );

    // `SwitchInt` checks operand switchability and case bounds.
    let switch_body = |discr_ty: Ty, targets: Vec<(u128, u32)>| {
        Body::try_new(
            1,
            false,
            vec![Ty::Unit, discr_ty],
            vec![Block {
                statements: vec![],
                terminator: Terminator::SwitchInt {
                    operand: Operand::Copy { local: 1 },
                    targets,
                    otherwise: 0,
                },
                cleanup: false,
            }],
            "rust-path-v1::switch_check".into(),
        )
    };
    assert!(switch_body(i128_ty, vec![(u128::MAX, 0)]).is_ok());
    assert!(switch_body(u8_ty, vec![(256, 0)]).is_err());
    assert!(switch_body(Ty::Bool, vec![(0, 0), (1, 0)]).is_ok());
    assert!(switch_body(Ty::Bool, vec![(2, 0)]).is_err());
    assert!(switch_body(Ty::Char, vec![(0x1F600, 0)]).is_ok());
    assert!(switch_body(Ty::Char, vec![(0xD800, 0)]).is_err());
    assert!(switch_body(ovf_u32.clone(), vec![]).is_ok());
    assert!(switch_body(ovf_u32, vec![(0, 0)]).is_err());
    assert!(switch_body(Ty::Ordering, vec![]).is_err());

    // Decimal string serialization for 128-bit values round-trips via
    // standard `serde_json::Value` without `arbitrary_precision`.
    let i128_enum =
        EnumTy::try_new(9, i128_ity, EnumTagRepr::Scalar(i128_ity), vec![u128::MAX, 0, 1]).unwrap();
    let json_val = serde_json::to_value(&i128_enum).unwrap();
    assert_eq!(
        json_val["discriminants"],
        serde_json::json!(["340282366920938463463374607431768211455", "0", "1"])
    );
}

pub(super) fn check_place_mention_guard_checks_local_bounds_and_sizedness() {
    assert!(admit_place_mention(true).is_ok());
    assert!(
        admit_place_mention(false)
            .unwrap_err()
            .contains("PlaceMention on unsized locals is unsupported")
    );

    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    assert!(check_place_mention(&u64_ty).is_ok());
    assert!(check_place_mention(&Ty::Unit).is_ok());

    let valid = Body::try_new(
        1,
        false,
        vec![Ty::Unit, u64_ty.clone()],
        vec![Block {
            statements: vec![Statement::PlaceMention { local: 1 }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::place_mention_ok".into(),
    )
    .unwrap();
    let json = serde_json::to_value(&valid).unwrap();
    assert_eq!(
        json["blocks"][0]["statements"][0],
        serde_json::json!({ "kind": "place_mention", "local": 1 })
    );

    let oob = Body::try_new(
        1,
        false,
        vec![Ty::Unit, u64_ty],
        vec![Block {
            statements: vec![Statement::PlaceMention { local: 9 }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::place_mention_oob".into(),
    )
    .unwrap_err();
    assert!(oob.contains("place mention local 9 out of bounds"), "{oob}");
}

#[test]
fn projected_place_mention_is_checked_as_a_read() {
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let mention = |local_ty: Ty, projection: Vec<PlaceElem>| {
        Body::try_new(
            1,
            false,
            vec![Ty::Unit, local_ty],
            vec![Block {
                statements: vec![Statement::PlaceMentionPlace {
                    place: Place { local: 1, projection },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::place_mention_place".into(),
        )
    };
    let shared_ref =
        |pointee: Ty| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pointee) };

    let valid = mention(shared_ref(u64_ty.clone()), vec![PlaceElem::Deref]).unwrap();
    assert!(valid.uses_profile_v2());
    let json = serde_json::to_value(&valid).unwrap();
    assert_eq!(json["blocks"][0]["statements"][0]["kind"], "place_mention_place");

    let unprojected = mention(u64_ty.clone(), vec![]).unwrap_err();
    assert!(unprojected.contains("requires a projected place"), "{unprojected}");

    let u64_slice = || Ty::Slice { elem: Box::new(u64_ty.clone()) };

    // `PlaceMention(*s)` of a slice or `str` pointer local is admitted
    // (`match *s { [a, b, c] => .. }` emits it): Lean's
    // `placeMentionCheckV2` reads only `s`.
    for local_ty in [
        shared_ref(u64_slice()),
        Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(u64_slice()) },
        shared_ref(Ty::Str),
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u64_slice()) },
    ] {
        let body = mention(local_ty.clone(), vec![PlaceElem::Deref])
            .unwrap_or_else(|e| panic!("{local_ty:?}: {e}"));
        assert!(body.uses_profile_v2());
    }

    // Any other unsized place is still refused: a subslice that no index
    // follows, and the deref of a raw `str` pointer, which
    // `placeMentionSliceDerefV2` does not admit.
    let subslice = mention(
        shared_ref(u64_slice()),
        vec![PlaceElem::Deref, PlaceElem::Subslice { from: 1, to: 0, from_end: true }],
    )
    .unwrap_err();
    assert!(subslice.contains("unsized deref"), "{subslice}");
    let raw_str = mention(
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) },
        vec![PlaceElem::Deref],
    )
    .unwrap_err();
    assert!(raw_str.contains("unsized deref"), "{raw_str}");

    let non_pointer = mention(u64_ty, vec![PlaceElem::Deref]).unwrap_err();
    assert!(non_pointer.contains("cannot deref non-pointer"), "{non_pointer}");
}

#[test]
fn intrinsic_statements_validate_operands_and_types() {
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let const_u32 = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u32_ty.clone()),
    };
    let mut_u32 = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u32_ty.clone()),
    };
    let const_u8 = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty.clone()),
    };

    // Valid `IntrinsicAssume` on bool clears validation and marks Profile v2.
    let assume_ok = Body::try_new(
        1,
        true,
        vec![Ty::Unit, Ty::Bool],
        vec![Block {
            statements: vec![Statement::IntrinsicAssume {
                cond: Operand::Copy { local: 1 },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::assume_ok".into(),
    )
    .unwrap();
    assert!(assume_ok.uses_profile_v2());
    let assume_json = serde_json::to_value(&assume_ok).unwrap();
    assert_eq!(assume_json["blocks"][0]["statements"][0]["kind"], "intrinsic_assume");

    // Non-bool condition is rejected.
    let assume_bad = Body::try_new(
        1,
        true,
        vec![Ty::Unit, u32_ty.clone()],
        vec![Block {
            statements: vec![Statement::IntrinsicAssume {
                cond: Operand::Copy { local: 1 },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::assume_bad".into(),
    )
    .unwrap_err();
    assert!(assume_bad.contains("IntrinsicAssume condition must be bool"), "{assume_bad}");

    // Valid `IntrinsicCopyNonoverlapping` clears validation (Profile v2).
    let cno_ok = Body::try_new(
        3,
        true,
        vec![Ty::Unit, const_u32.clone(), mut_u32.clone(), usize_ty.clone()],
        vec![Block {
            statements: vec![Statement::IntrinsicCopyNonoverlapping {
                elem: u32_ty.clone(),
                src: Operand::Copy { local: 1 },
                dst: Operand::Copy { local: 2 },
                count: Operand::Copy { local: 3 },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::cno_ok".into(),
    )
    .unwrap();
    assert!(cno_ok.uses_profile_v2());
    let cno_json = serde_json::to_value(&cno_ok).unwrap();
    assert_eq!(
        cno_json["blocks"][0]["statements"][0]["kind"],
        "intrinsic_copy_nonoverlapping"
    );

    // Mismatched elem/pointee, swapped mutability, non-usize count, and
    // unsized elem fail closed.
    for (label, local_tys, elem) in [
        (
            "mismatched-elem",
            vec![Ty::Unit, const_u32.clone(), mut_u32.clone(), usize_ty.clone()],
            u8_ty.clone(),
        ),
        (
            "mismatched-src-pointee",
            vec![Ty::Unit, const_u8.clone(), mut_u32.clone(), usize_ty.clone()],
            u32_ty.clone(),
        ),
        (
            "mut-src",
            vec![Ty::Unit, mut_u32.clone(), mut_u32.clone(), usize_ty.clone()],
            u32_ty.clone(),
        ),
        (
            "shared-dst",
            vec![Ty::Unit, const_u32.clone(), const_u32.clone(), usize_ty.clone()],
            u32_ty.clone(),
        ),
        (
            "u32-count",
            vec![Ty::Unit, const_u32.clone(), mut_u32.clone(), u32_ty.clone()],
            u32_ty.clone(),
        ),
        (
            "unsized-slice-elem",
            vec![
                Ty::Unit,
                Ty::RawPtr {
                    mutability: Mutability::Shared,
                    pointee: Box::new(Ty::Slice {
                        elem: Box::new(u8_ty.clone()),
                    }),
                },
                Ty::RawPtr {
                    mutability: Mutability::Mut,
                    pointee: Box::new(Ty::Slice {
                        elem: Box::new(u8_ty.clone()),
                    }),
                },
                usize_ty.clone(),
            ],
            Ty::Slice {
                elem: Box::new(u8_ty),
            },
        ),
    ] {
        let err = Body::try_new(
            3,
            true,
            local_tys,
            vec![Block {
                statements: vec![Statement::IntrinsicCopyNonoverlapping {
                    elem,
                    src: Operand::Copy { local: 1 },
                    dst: Operand::Copy { local: 2 },
                    count: Operand::Copy { local: 3 },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            format!("rust-path-v1::cno_{label}"),
        )
        .unwrap_err();
        assert!(
            err.contains("invalid IntrinsicCopyNonoverlapping operand types"),
            "{label}: {err}"
        );
    }
}

#[test]
fn set_discriminant_validates_enum_types_and_variant_bounds() {
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let isize_ty = IntTy { width: IntWidth::Isize, signed: true };
    let fieldless = Ty::Enum(
        EnumTy::try_new(
            901,
            IntTy { width: IntWidth::I8, signed: false },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
            vec![0, 1],
        )
        .unwrap(),
    );
    let payload_enum = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            902,
            false,
            8,
            2,
            IntTy { width: IntWidth::I8, signed: false },
            vec![0, 1],
            0,
            IntTy { width: IntWidth::I8, signed: false },
            (0, 1),
            AdtTagEncoding::Direct,
            vec![
                Ty::Struct(StructTy::try_new(903, 8, 2, vec![4], vec![u32_ty.clone()]).unwrap()),
                Ty::Struct(StructTy::try_new(904, 8, 2, vec![4], vec![u32_ty.clone()]).unwrap()),
            ],
        )
        .unwrap(),
    ));

    // Valid SetDiscriminant on payload enum local and `*mut` deref passes and
    // marks Profile v2.
    let body = Body::try_new(
        1,
        true,
        vec![
            Ty::Unit,
            Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(payload_enum.clone()) },
            payload_enum.clone(),
            fieldless.clone(),
            Ty::Ordering,
            Ty::Option { elem: Box::new(Ty::Bool) },
        ],
        vec![Block {
            statements: vec![
                Statement::SetDiscriminant {
                    place: Place { local: 1, projection: vec![PlaceElem::Deref] },
                    variant_idx: 1,
                },
                Statement::SetDiscriminant {
                    place: Place { local: 2, projection: vec![] },
                    variant_idx: 0,
                },
                Statement::SetDiscriminant {
                    place: Place { local: 3, projection: vec![] },
                    variant_idx: 1,
                },
                Statement::SetDiscriminant {
                    place: Place { local: 4, projection: vec![] },
                    variant_idx: 2,
                },
                Statement::SetDiscriminant {
                    place: Place { local: 5, projection: vec![] },
                    variant_idx: 0,
                },
            ],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::set_discriminant_valid".into(),
    )
    .expect("valid SetDiscriminant statements must pass");
    let program = Program::try_new(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        vec![body],
    )
    .expect("valid SetDiscriminant program");
    assert_eq!(program.mir_profile_version(), 2);

    // Out-of-bounds variant_idx on payload enum is rejected.
    let oob_err = Body::try_new(
        0,
        false,
        vec![Ty::Unit, payload_enum.clone()],
        vec![Block {
            statements: vec![Statement::SetDiscriminant {
                place: Place { local: 1, projection: vec![] },
                variant_idx: 2,
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::set_discriminant_oob".into(),
    )
    .unwrap_err();
    assert!(oob_err.contains("out of bounds"), "{oob_err}");

    // SetDiscriminant on non-enum type (u8) is rejected.
    let non_enum_err = Body::try_new(
        0,
        false,
        vec![Ty::Unit, u8_ty],
        vec![Block {
            statements: vec![Statement::SetDiscriminant {
                place: Place { local: 1, projection: vec![] },
                variant_idx: 0,
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::set_discriminant_non_enum".into(),
    )
    .unwrap_err();
    assert!(non_enum_err.contains("non-enum type"), "{non_enum_err}");

    // SetDiscriminant through `*const` is rejected.
    let const_ptr_err = Body::try_new(
        1,
        true,
        vec![
            Ty::Unit,
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(payload_enum) },
        ],
        vec![Block {
            statements: vec![Statement::SetDiscriminant {
                place: Place { local: 1, projection: vec![PlaceElem::Deref] },
                variant_idx: 0,
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::set_discriminant_const_ptr".into(),
    )
    .unwrap_err();
    assert!(const_ptr_err.contains("shared") || const_ptr_err.contains("mutable"), "{const_ptr_err}");
    let _ = isize_ty;
}

#[test]
fn body_collect_enum_ids_visits_locals_and_constant_operands() {
    let isize_discr = IntTy { width: IntWidth::Isize, signed: true };
    let enum_a = EnumTy::try_new(101, isize_discr, EnumTagRepr::ZeroSized, vec![0]).unwrap();
    let enum_b = EnumTy::try_new(
        202,
        isize_discr,
        EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
        vec![0, 1],
    )
    .unwrap();
    let body = Body::try_new(
        0,
        false,
        vec![Ty::Enum(enum_a.clone()), Ty::Enum(enum_b.clone())],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::Constant {
                            ty: Ty::Enum(enum_a),
                            lit: ConstLit::ZeroSized,
                        },
                        with_retag: false,
                    },
                },
                Statement::Assign {
                    local: 1,
                    value: Rvalue::Use {
                        operand: Operand::Constant {
                            ty: Ty::Enum(enum_b),
                            lit: ConstLit::Scalar { bits: 1 },
                        },
                        with_retag: false,
                    },
                },
            ],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::enum_ids_body".into(),
    )
    .unwrap();
    let mut ids = BTreeSet::new();
    body.collect_enum_ids(&mut ids);
    assert_eq!(ids, BTreeSet::from([101, 202]));

    // `size_of::<E>()` lowers to a `CoreCall` with no local or constant
    // of type `E`, so the `MemSizeOf` type operand must register `E`'s id.
    let enum_c = EnumTy::try_new(303, isize_discr, EnumTagRepr::ZeroSized, vec![0]).unwrap();
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let size_of_body = Body::try_new(
        0,
        false,
        vec![usize_ty],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::MemSizeOf { ty: Ty::Enum(enum_c) },
                    args: vec![],
                    dst: Place { local: 0, projection: vec![] },
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
        ],
        "rust-path-v1::size_of_enum_ids_body".into(),
    )
    .unwrap();
    let mut size_of_ids = BTreeSet::new();
    size_of_body.collect_enum_ids(&mut size_of_ids);
    assert_eq!(size_of_ids, BTreeSet::from([303]));

    let unsupported_term = Body::try_new(
        0,
        false,
        vec![Ty::Never],
        vec![Block { statements: vec![], terminator: Terminator::Unsupported, cleanup: false }],
        "rust-path-v1::diverging_call".into(),
    )
    .unwrap();
    let term_json = serde_json::to_value(&unsupported_term).unwrap();
    assert_eq!(term_json["blocks"][0]["terminator"], serde_json::json!({ "kind": "unsupported" }));
}

#[test]
fn constant_index_honors_from_end_matching_lean_semantics() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    for len in 0..=4usize {
        let arr_ty = Ty::Array { elem: Box::new(u8_ty.clone()), len };
        for min_length in 0..=5usize {
            for offset in 0..=5usize {
                for from_end in [false, true] {
                    let expected_ok = len >= min_length
                        && if from_end { offset >= 1 && offset <= len } else { offset < len };
                    let res = Body::try_new(
                        1,
                        false,
                        vec![u8_ty.clone(), arr_ty.clone()],
                        vec![Block {
                            statements: vec![Statement::Assign {
                                local: 0,
                                value: Rvalue::Use {
                                    operand: Operand::CopyPlace {
                                        place: Place {
                                            local: 1,
                                            projection: vec![PlaceElem::ConstantIndex {
                                                offset,
                                                min_length,
                                                from_end,
                                            }],
                                        },
                                    },
                                    with_retag: false,
                                },
                            }],
                            terminator: Terminator::Ret,
                            cleanup: false,
                        }],
                        "rust-path-v1::const_idx_bounds".into(),
                    );
                    assert_eq!(
                        res.is_ok(),
                        expected_ok,
                        "len={len} min_length={min_length} offset={offset} from_end={from_end}: {res:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn is_sized_and_place_projection_guards_cover_unsized_downcast_and_range() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let slice_u8 = Ty::Slice { elem: Box::new(u8_ty.clone()) };
    let ref_slice_u8 =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(slice_u8.clone()) };
    let ptr_slice_u8 =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(slice_u8.clone()) };
    let opt_u64 = Ty::Option { elem: Box::new(u64_ty.clone()) };
    let range_usize = Ty::Range { elem: Box::new(usize_ty.clone()) };
    let range_u32 = Ty::Range { elem: Box::new(u32_ty.clone()) };

    // Ty::is_sized must return false on unsized slices and unsized
    // composite tuples, and true on sized references/pointers.
    assert!(!slice_u8.is_sized());
    assert!(!Ty::Tuple { fields: vec![u8_ty.clone(), slice_u8.clone()] }.is_sized());
    assert!(u8_ty.is_sized());
    assert!(ref_slice_u8.is_sized());
    assert!(ptr_slice_u8.is_sized());
    assert!(opt_u64.is_sized());
    assert!(range_usize.is_sized());

    // Unsized deref in a non-PtrMetadata place must fail closed via
    // is_sized.
    let unsized_deref = Body::try_new(
        1,
        false,
        vec![u8_ty.clone(), ref_slice_u8.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place { local: 1, projection: vec![PlaceElem::Deref] },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::unsized_deref".into(),
    )
    .unwrap_err();
    assert!(unsized_deref.contains("unsized deref"), "{unsized_deref}");

    // PtrAdd on an unsized slice pointee must fail closed via is_sized.
    let unsized_ptr_add = Body::try_new(
        2,
        false,
        vec![ptr_slice_u8.clone(), ptr_slice_u8.clone(), usize_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::PtrAdd {
                        mutability: Mutability::Shared,
                        pointee: slice_u8.clone(),
                    },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                    dst: Place { local: 0, projection: vec![] },
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
        ],
        "rust-path-v1::unsized_ptr_add".into(),
    )
    .unwrap_err();
    assert!(unsized_ptr_add.contains("invalid CoreCall PtrAdd"), "{unsized_ptr_add}");

    // Downcast(1) on a non-Option type must fail closed.
    let non_opt_downcast = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), u64_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Downcast { variant_idx: 1 },
                                PlaceElem::Field { index: 0, ty: u64_ty.clone() },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::non_opt_downcast".into(),
    )
    .unwrap_err();
    assert!(non_opt_downcast.contains("unsupported downcast variant"), "{non_opt_downcast}");

    // Downcast(0) (None) on Option must fail closed.
    let none_downcast = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), opt_u64.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Downcast { variant_idx: 0 },
                                PlaceElem::Field { index: 0, ty: u64_ty.clone() },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::none_downcast".into(),
    )
    .unwrap_err();
    assert!(none_downcast.contains("unsupported downcast variant"), "{none_downcast}");

    // [Downcast(1), Field(1)] on Option must fail closed.
    let bad_downcast_field = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), opt_u64.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Downcast { variant_idx: 1 },
                                PlaceElem::Field { index: 1, ty: u64_ty.clone() },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::bad_downcast_field".into(),
    )
    .unwrap_err();
    assert!(bad_downcast_field.contains("unsupported downcast field"), "{bad_downcast_field}");

    // Positive Range<usize> .start (0) and .end (1) projections.
    for field_idx in [0usize, 1usize] {
        let ok_range = Body::try_new(
            1,
            false,
            vec![usize_ty.clone(), range_usize.clone()],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::CopyPlace {
                            place: Place {
                                local: 1,
                                projection: vec![PlaceElem::Field {
                                    index: field_idx,
                                    ty: usize_ty.clone(),
                                }],
                            },
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            format!("rust-path-v1::range_field_{field_idx}"),
        );
        assert!(ok_range.is_ok(), "field {field_idx}: {ok_range:?}");
    }

    // Out-of-bounds field 2 on Range<usize> must fail closed.
    let bad_range_idx = Body::try_new(
        1,
        false,
        vec![usize_ty.clone(), range_usize],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Field { index: 2, ty: usize_ty.clone() }],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::bad_range_idx".into(),
    )
    .unwrap_err();
    assert!(bad_range_idx.contains("unsupported field 2"), "{bad_range_idx}");

    // Field 0 on non-usize Range<u32> must fail closed.
    let bad_range_elem = Body::try_new(
        1,
        false,
        vec![u32_ty.clone(), range_u32],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Field { index: 0, ty: u32_ty.clone() }],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::bad_range_elem".into(),
    )
    .unwrap_err();
    assert!(bad_range_elem.contains("outside the Profile v2 type fragment"), "{bad_range_elem}");
}

#[test]
fn struct_aggregates_fields_and_index_projections_are_typed() {
    let pair = pair_ty();
    let aggregate = |ty: Ty, fields: Vec<Operand>| {
        single_block_body(
            2,
            vec![pair.clone(), u8_ty(), u32_ty()],
            vec![Statement::Assign { local: 0, value: Rvalue::AggregateStruct { ty, fields } }],
            Terminator::Ret,
            "rust-path-v1::make_pair",
        )
    };
    let good =
        aggregate(pair.clone(), vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }])
            .unwrap();
    assert!(good.uses_profile_v2());
    let mut ids = BTreeSet::new();
    good.collect_struct_ids(&mut ids);
    assert_eq!(ids, BTreeSet::from([77]));
    assert!(
        aggregate(pair.clone(), vec![Operand::Copy { local: 2 }, Operand::Copy { local: 1 }])
            .unwrap_err()
            .contains("AggregateStruct field type")
    );
    assert!(
        aggregate(pair.clone(), vec![Operand::Copy { local: 1 }]).unwrap_err().contains("arity")
    );
    assert!(
        aggregate(u8_ty(), vec![Operand::Copy { local: 1 }])
            .unwrap_err()
            .contains("requires a struct type")
    );

    // A recursive struct aggregate takes the fields of its one-step
    // unfolding.
    let node = rec_node(vec![0, 8]);
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let Some(Ty::Struct(unfolded)) = node.unfold_rec() else { panic!("unfold") };
    let parent = unfolded.fields()[1].clone();
    let rec_aggregate = |fields: Vec<Operand>| {
        single_block_body(
            2,
            vec![node.clone(), u64_ty.clone(), parent.clone()],
            vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateStruct { ty: node.clone(), fields },
            }],
            Terminator::Ret,
            "rust-path-v1::make_node",
        )
    };
    rec_aggregate(vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }]).unwrap();
    assert!(
        rec_aggregate(vec![Operand::Copy { local: 2 }, Operand::Copy { local: 1 }])
            .unwrap_err()
            .contains("AggregateStruct field type")
    );

    // `_0 = copy (_1.1)` reads the declaration-order field `b: u32`.
    let field_read = |index: usize, ty: Ty, dst: Ty| {
        single_block_body(
            1,
            vec![dst, pair.clone()],
            vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: place(1, vec![PlaceElem::Field { index, ty }]),
                    },
                    with_retag: true,
                },
            }],
            Terminator::Ret,
            "rust-path-v1::get_b",
        )
    };
    assert!(field_read(1, u32_ty(), u32_ty()).is_ok());
    assert!(field_read(0, u32_ty(), u32_ty()).is_err());
    assert!(field_read(2, u32_ty(), u32_ty()).is_err());

    // `(*_1)[_2].0` through `&[Pair; 2]`, and `(*_1)[_2]` through `&[u8]`.
    let array_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array { elem: Box::new(pair.clone()), len: 2 }),
    };
    let slice_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
    };
    let indexed = |base: Ty, index_ty: Ty, index_local: u32, tail: Vec<PlaceElem>, dst: Ty| {
        let mut projection = vec![PlaceElem::Deref, PlaceElem::Index { local: index_local }];
        projection.extend(tail);
        single_block_body(
            2,
            vec![dst, base, index_ty],
            vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace { place: place(1, projection) },
                    with_retag: true,
                },
            }],
            Terminator::Ret,
            "rust-path-v1::index",
        )
    };
    let field_a = vec![PlaceElem::Field { index: 0, ty: u8_ty() }];
    let ok = indexed(array_ref.clone(), usize_ty(), 2, field_a.clone(), u8_ty()).unwrap();
    let program =
        Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![ok]).unwrap();
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("Trusted.MirAst.ProjectionElem.index 2"), "{rendered}");
    assert!(
        rendered.contains(
            "(Trusted.MirAst.MirTy.struct_ (Trusted.MirAst.StructLayout.mk 77 8 2 [4, 0])"
        ),
        "{rendered}"
    );
    assert!(indexed(slice_ref.clone(), usize_ty(), 2, vec![], u8_ty()).is_ok());
    assert!(
        indexed(array_ref.clone(), u32_ty(), 2, field_a.clone(), u8_ty())
            .unwrap_err()
            .contains("not usize")
    );
    assert!(
        indexed(array_ref, usize_ty(), 9, field_a, u8_ty())
            .unwrap_err()
            .contains("index local 9 out of bounds")
    );
    // An unsized slice deref without a following `Index` stays refused.
    let bare_slice = single_block_body(
        1,
        vec![u8_ty(), slice_ref],
        vec![Statement::Assign {
            local: 0,
            value: Rvalue::Use {
                operand: Operand::CopyPlace { place: place(1, vec![PlaceElem::Deref]) },
                with_retag: true,
            },
        }],
        Terminator::Ret,
        "rust-path-v1::bare_slice",
    );
    assert!(bare_slice.unwrap_err().contains("unsized deref"));
}

#[test]
fn refs_to_projected_places_are_typed_and_respect_mutability() {
    let pair_ref = |mutability| Ty::Ref { mutability, pointee: Box::new(pair_ty()) };
    let field_ref = |base: Mutability, borrow: Mutability| {
        single_block_body(
            1,
            vec![Ty::Ref { mutability: borrow, pointee: Box::new(u32_ty()) }, pair_ref(base)],
            vec![Statement::Assign {
                local: 0,
                value: Rvalue::Ref {
                    mutability: borrow,
                    place: place(
                        1,
                        vec![PlaceElem::Deref, PlaceElem::Field { index: 1, ty: u32_ty() }],
                    ),
                },
            }],
            Terminator::Ret,
            "rust-path-v1::field_ref",
        )
    };
    // `&((*_1).1)` through `&Pair` and `&mut ((*_1).1)` through
    // `&mut Pair`.
    assert!(field_ref(Mutability::Shared, Mutability::Shared).is_ok());
    assert!(field_ref(Mutability::Mut, Mutability::Mut).is_ok());
    assert!(
        field_ref(Mutability::Shared, Mutability::Mut).unwrap_err().contains("cannot reborrow")
    );
}

#[test]
fn aggregate_tuple_unit_empty_and_arity_refusal() {
    let ok_body = Body::try_new(
        0,
        false,
        vec![Ty::Unit],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateTuple { fields: vec![] },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::unit_agg".into(),
    )
    .expect("empty AggregateTuple into Ty::Unit must be admitted");
    assert!(ok_body.uses_profile_v2());

    let bad_arity = Body::try_new(
        0,
        false,
        vec![Ty::Unit],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateTuple {
                    fields: vec![Operand::Constant {
                        ty: Ty::Bool,
                        lit: ConstLit::Scalar { bits: 1 },
                    }],
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::unit_agg_bad_arity".into(),
    )
    .unwrap_err();
    assert!(bad_arity.contains("AggregateTuple arity disagrees"), "{bad_arity}");
}

#[test]
fn union_and_raw_ptr_aggregates_are_validated() {
    let u32_t = u32_ty();
    let u64_t = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let usize_t = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

    let union_t = Ty::Union(
        UnionTy::try_new(91, 8, 3, vec![u32_t.clone(), u64_t.clone()])
            .expect("valid union { u32, u64 }"),
    );
    assert!(UnionTy::try_new(91, 8, 3, vec![]).unwrap_err().contains("zero-field"));
    assert!(UnionTy::try_new(91, 4, 2, vec![u32_t.clone(), u64_t.clone()]).is_err());
    assert!(UnionTy::try_new(91, 12, 3, vec![u32_t.clone()]).is_err());
    assert!(UnionTy::try_new(91, 8, 30, vec![u32_t.clone()]).is_err());
    let ref_t = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u32_t.clone()) };
    assert!(UnionTy::try_new(91, 8, 3, vec![ref_t]).is_err());

    let ok_union = single_block_body(
        1,
        vec![union_t.clone(), u32_t.clone()],
        vec![Statement::Assign {
            local: 0,
            value: Rvalue::AggregateUnion {
                union_ty: union_t.clone(),
                field_idx: 0,
                val: Operand::Copy { local: 1 },
            },
        }],
        Terminator::Ret,
        "rust-path-v1::make_union",
    )
    .expect("valid AggregateUnion");
    assert!(ok_union.uses_profile_v2());
    let mut ids = BTreeSet::new();
    ok_union.collect_struct_ids(&mut ids);
    assert_eq!(ids, BTreeSet::from([91]));

    let bad_union_field = single_block_body(
        1,
        vec![union_t.clone(), u32_t.clone()],
        vec![Statement::Assign {
            local: 0,
            value: Rvalue::AggregateUnion {
                union_ty: union_t.clone(),
                field_idx: 1,
                val: Operand::Copy { local: 1 },
            },
        }],
        Terminator::Ret,
        "rust-path-v1::bad_union_field",
    )
    .unwrap_err();
    assert!(bad_union_field.contains("AggregateUnion field type"), "{bad_union_field}");

    let raw_unit_const = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(Ty::Unit) };
    let raw_unit_mut = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Unit) };
    let raw_slice_u8_const = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
    };
    let raw_str_mut = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Str) };
    let raw_u32_const =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_t.clone()) };

    // Valid slice raw-ptr aggregate (*const () + usize -> *const [u8]).
    single_block_body(
        2,
        vec![raw_slice_u8_const, raw_unit_const.clone(), usize_t.clone()],
        vec![Statement::Assign {
            local: 0,
            value: Rvalue::AggregateRawPtr {
                pointee_ty: Ty::Slice { elem: Box::new(u8_ty()) },
                mutability: Mutability::Shared,
                data_ptr: Operand::Copy { local: 1 },
                meta: Operand::Copy { local: 2 },
            },
        }],
        Terminator::Ret,
        "rust-path-v1::make_raw_slice",
    )
    .expect("valid slice AggregateRawPtr");

    // Valid str raw-ptr aggregate (*mut () + usize -> *mut str).
    single_block_body(
        2,
        vec![raw_str_mut.clone(), raw_unit_mut.clone(), usize_t.clone()],
        vec![Statement::Assign {
            local: 0,
            value: Rvalue::AggregateRawPtr {
                pointee_ty: Ty::Str,
                mutability: Mutability::Mut,
                data_ptr: Operand::Copy { local: 1 },
                meta: Operand::Copy { local: 2 },
            },
        }],
        Terminator::Ret,
        "rust-path-v1::make_raw_str",
    )
    .expect("valid str AggregateRawPtr");

    // Valid thin raw-ptr aggregate (*mut () + () -> *const u32).
    single_block_body(
        2,
        vec![raw_u32_const, raw_unit_mut, Ty::Unit],
        vec![Statement::Assign {
            local: 0,
            value: Rvalue::AggregateRawPtr {
                pointee_ty: u32_t,
                mutability: Mutability::Shared,
                data_ptr: Operand::Copy { local: 1 },
                meta: Operand::Copy { local: 2 },
            },
        }],
        Terminator::Ret,
        "rust-path-v1::make_raw_thin",
    )
    .expect("valid thin AggregateRawPtr");

    // Refuses fabricating *mut from *const.
    let bad_upgrade = single_block_body(
        2,
        vec![raw_str_mut, raw_unit_const, usize_t],
        vec![Statement::Assign {
            local: 0,
            value: Rvalue::AggregateRawPtr {
                pointee_ty: Ty::Str,
                mutability: Mutability::Mut,
                data_ptr: Operand::Copy { local: 1 },
                meta: Operand::Copy { local: 2 },
            },
        }],
        Terminator::Ret,
        "rust-path-v1::bad_raw_upgrade",
    )
    .unwrap_err();
    assert!(bad_upgrade.contains("fabricate *mut from *const"), "{bad_upgrade}");
}

#[test]
fn subslice_place_validation_and_bounds_refusal() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let arr5 = Ty::Array { elem: Box::new(u8_ty.clone()), len: 5 };
    let arr3 = Ty::Array { elem: Box::new(u8_ty.clone()), len: 3 };
    let slice_u8 = Ty::Slice { elem: Box::new(u8_ty.clone()) };
    let ref_slice =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(slice_u8.clone()) };
    let mut_slice = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(slice_u8) };

    let arr_ok = Body::try_new(
        1,
        false,
        vec![arr3.clone(), arr5.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: place(
                            1,
                            vec![PlaceElem::Subslice { from: 1, to: 4, from_end: false }],
                        ),
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::arr_subslice_ok".into(),
    );
    assert!(arr_ok.is_ok(), "{arr_ok:?}");

    let arr_oob = Body::try_new(
        1,
        false,
        vec![arr3, arr5],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: place(
                            1,
                            vec![PlaceElem::Subslice { from: 1, to: 6, from_end: false }],
                        ),
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::arr_subslice_oob".into(),
    )
    .unwrap_err();
    assert!(arr_oob.contains("out of bounds"), "{arr_oob}");

    let slice_ok = Body::try_new(
        1,
        false,
        vec![ref_slice.clone(), ref_slice.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Ref {
                    mutability: Mutability::Shared,
                    place: place(
                        1,
                        vec![
                            PlaceElem::Deref,
                            PlaceElem::Subslice { from: 1, to: 1, from_end: true },
                        ],
                    ),
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::slice_subslice_ok".into(),
    );
    assert!(slice_ok.is_ok(), "{slice_ok:?}");

    let slice_esc = Body::try_new(
        1,
        false,
        vec![mut_slice, ref_slice],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Ref {
                    mutability: Mutability::Mut,
                    place: place(
                        1,
                        vec![
                            PlaceElem::Deref,
                            PlaceElem::Subslice { from: 1, to: 1, from_end: true },
                        ],
                    ),
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::slice_subslice_esc".into(),
    )
    .unwrap_err();
    assert!(slice_esc.contains("cannot reborrow"), "{slice_esc}");

    let bad_ty = Body::try_new(
        1,
        false,
        vec![u8_ty.clone(), u8_ty],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: place(
                            1,
                            vec![PlaceElem::Subslice { from: 0, to: 0, from_end: false }],
                        ),
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::scalar_subslice_bad".into(),
    )
    .unwrap_err();
    assert!(bad_ty.contains("Subslice projection requires"), "{bad_ty}");
}

#[test]
fn constant_index_after_slice_deref_is_admitted_within_min_length() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let slice_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty.clone()) }),
    };
    let body = |locals: Vec<Ty>, projection: Vec<PlaceElem>| {
        Body::try_new(
            1,
            true,
            locals,
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::CopyPlace { place: Place { local: 1, projection } },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::slice_constant_index".into(),
        )
    };
    let ci = |offset: usize, min_length: usize, from_end: bool| PlaceElem::ConstantIndex {
        offset,
        min_length,
        from_end,
    };
    let locals = vec![u8_ty.clone(), slice_ref.clone()];
    // `(*_1)[2 of 3]` and `(*_1)[-1 of 2]` (`[a, b, c]` and
    // `[first, .., last]`).
    body(locals.clone(), vec![PlaceElem::Deref, ci(2, 3, false)]).unwrap();
    body(locals.clone(), vec![PlaceElem::Deref, ci(1, 2, true)]).unwrap();
    // After a `Subslice` of the dereferenced slice.
    body(
        locals.clone(),
        vec![PlaceElem::Deref, PlaceElem::Subslice { from: 1, to: 0, from_end: true }, ci(0, 1, false)],
    )
    .unwrap();
    // Offsets outside the guaranteed minimum length are refused.
    for (offset, min_length, from_end) in [(3, 3, false), (0, 2, true), (3, 2, true)] {
        let err = body(locals.clone(), vec![PlaceElem::Deref, ci(offset, min_length, from_end)])
            .unwrap_err();
        assert!(err.contains("out of bounds"), "{err}");
    }
    // The unsized slice itself (without a deref) is never a `ConstantIndex`
    // base, and the element type must match the destination.
    let err = body(vec![u8_ty.clone(), Ty::Slice { elem: Box::new(u8_ty.clone()) }], vec![ci(0, 1, false)])
        .unwrap_err();
    assert!(!err.is_empty());
    let u16_ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
    assert!(body(vec![u16_ty, slice_ref], vec![PlaceElem::Deref, ci(0, 1, false)]).is_err());
}
