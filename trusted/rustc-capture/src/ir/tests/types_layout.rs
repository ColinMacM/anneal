// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use super::*;

/// `AdtEnumTy::try_new` mirrors `Trusted.MirSemantics.adtEnumHeadWfV2`
/// and `adtVariantsWfV2`.
#[test]
fn adt_enum_try_new_mirrors_lean_well_formedness() {
    let u16_ty = IntTy { width: IntWidth::I16, signed: false };
    let isize_ty = IntTy { width: IntWidth::Isize, signed: true };
    let u32_field = |off: usize| {
        Ty::Struct(
            StructTy::try_new(9, 8, 2, vec![off], vec![Ty::Int(IntTy {
                width: IntWidth::I32,
                signed: false,
            })])
            .unwrap(),
        )
    };
    let unit_variant = || Ty::Struct(StructTy::try_new(8, 8, 2, vec![], vec![]).unwrap());
    // `enum { A(u32), B }` with a direct `u16` tag at 0.
    let direct = |variants: Vec<Ty>, discrs: Vec<u128>, tag_offset: usize| {
        AdtEnumTy::try_new(
            1,
            true,
            8,
            2,
            isize_ty,
            discrs,
            tag_offset,
            u16_ty,
            (0, 1),
            AdtTagEncoding::Direct,
            variants,
        )
    };
    assert!(direct(vec![u32_field(4), unit_variant()], vec![0, 1], 0).is_ok());
    // A tagged variant's field may not overlap the tag.
    assert!(direct(vec![u32_field(0), unit_variant()], vec![0, 1], 0).is_err());
    // The tag must lie inside the enum.
    assert!(direct(vec![u32_field(0), unit_variant()], vec![0, 1], 7).is_err());
    // One discriminant per variant, pairwise distinct.
    assert!(direct(vec![u32_field(4), unit_variant()], vec![0], 0).is_err());
    assert!(direct(vec![u32_field(4), unit_variant()], vec![1, 1], 0).is_err());
    // A direct discriminant must survive truncation to the tag.
    assert!(direct(vec![u32_field(4), unit_variant()], vec![0, 1 << 16], 0).is_err());
    // Variants must be struct payloads with the enum's layout.
    assert!(direct(vec![Ty::Bool, unit_variant()], vec![0, 1], 0).is_err());
    let niche = |discrs: Vec<u128>, untagged: u32| {
        AdtEnumTy::try_new(
            2,
            false,
            8,
            2,
            isize_ty,
            discrs,
            0,
            u16_ty,
            (65535, 2),
            AdtTagEncoding::Niche { untagged, first: 0, last: 0, start: 65535 },
            vec![unit_variant(), u32_field(4)],
        )
    };
    assert!(niche(vec![0, 1], 1).is_ok());
    // Niche discriminants are the variant indices.
    assert!(niche(vec![0, 7], 1).is_err());
    // The untagged variant must exist.
    assert!(niche(vec![0, 1], 2).is_err());
}

#[test]
fn vec_layout_check_accepts_only_the_model_word_order() {
    assert!(check_vec_layout(24, 3, 0, 8, 16, [8; 3]).is_ok());
    assert!(check_vec_layout(24, 3, 0, 8, 16, [8, 4, 8]).is_err());
    // The model's former `{ptr, cap, len}` order.
    assert!(check_vec_layout(24, 3, 8, 0, 16, [8; 3]).is_err());
    assert!(check_vec_layout(24, 3, 0, 16, 8, [8; 3]).is_err());
    assert!(check_vec_layout(32, 3, 0, 8, 16, [8; 3]).is_err());
    assert!(check_vec_layout(24, 2, 0, 8, 16, [8; 3]).is_err());
}

/// Mirrors of `recAdtHeadOkV2`, `adtVariantsV2`, and `recAdmitWalkV2` on
/// `enum T { Leaf(u8), Node(Box<T>) }`.
#[test]
fn recursive_payload_enum_mirrors_lean() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let defn = |layout_id: u32, back: u32| {
        Ty::AdtEnum(Box::new(
            AdtEnumTy::try_new(
                layout_id,
                true,
                16,
                3,
                IntTy { width: IntWidth::Isize, signed: true },
                vec![0, 1],
                0,
                IntTy { width: IntWidth::I8, signed: false },
                (0, 1),
                AdtTagEncoding::Direct,
                vec![
                    Ty::Struct(StructTy::try_new(51, 16, 3, vec![1], vec![u8_ty.clone()]).unwrap()),
                    Ty::Struct(
                        StructTy::try_new(
                            52,
                            16,
                            3,
                            vec![8],
                            vec![Ty::Box { pointee: Box::new(Ty::RecSelf { id: back }) }],
                        )
                        .unwrap(),
                    ),
                ],
            )
            .unwrap(),
        ))
    };
    let t = Ty::RecAdt { id: 5, defn: Box::new(defn(5, 5)) };
    assert!(t.rec_ty_wf(None));
    // The binder id must be the enum's layout id.
    assert!(!Ty::RecAdt { id: 6, defn: Box::new(defn(5, 6)) }.rec_ty_wf(None));
    // The variants are those of the unfolding: the back edge is closed.
    let aty = t.as_adt_enum().unwrap();
    let node = aty.variant(1).unwrap();
    assert_eq!(node.fields()[0], Ty::Box { pointee: Box::new(t.clone()) });
    assert!(defn(5, 5).as_adt_enum().is_some());
    assert!(u8_ty.as_adt_enum().is_none());
    assert!(check_rec_tys([&t]).is_ok());
    // A plain payload enum reusing the binder's id is incoherent.
    let plain = Ty::AdtEnum(Box::new(AdtEnumTy {
        layout: aty.layout().clone(),
        local: true,
        variants: vec![aty.variants()[0].clone(), aty.variants()[0].clone()],
        instance: None,
    }));
    assert!(check_rec_tys([&t, &plain]).is_err());
}

pub(super) fn check_niche_option_handle_layout_check_enforces_tag_niche_and_payload_offset() {
    // Valid Box<T>/Box<[T]> (null niche at offset 0) and Vec<T>
    // (exact VEC_NONE_NICHE = u64::MAX).
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Box,
            8,
            0,
            1,
            (0, 0),
            0,
            Some(0),
        )
        .is_ok()
    );
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            0,
            1,
            (0, 0),
            VEC_NONE_NICHE,
            Some(0),
        )
        .is_ok()
    );
    // Any other high-bit value (such as 2^63) disagrees with
    // vecNoneNicheV2 = u64::MAX and must be rejected.
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            0,
            1,
            (0, 0),
            1u128 << 63,
            Some(0),
        )
        .is_err()
    );
    // Wrong untagged/niche variants.
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Box,
            8,
            0,
            0,
            (1, 1),
            0,
            Some(0),
        )
        .is_err()
    );
    // Wrong tag size or offset.
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            4,
            0,
            1,
            (0, 0),
            u64::MAX as u128,
            Some(0),
        )
        .is_err()
    );
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            8,
            1,
            (0, 0),
            u64::MAX as u128,
            Some(0),
        )
        .is_err()
    );
    // Wrong niche_start (non-zero for Box; <= isize::MAX for Vec).
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Box,
            8,
            0,
            1,
            (0, 0),
            1,
            Some(0),
        )
        .is_err()
    );
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            0,
            1,
            (0, 0),
            (1u128 << 63) - 1,
            Some(0),
        )
        .is_err()
    );
    // Wrong Some payload offset (must be 0 to match optionSomeOffsetV2).
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Box,
            8,
            0,
            1,
            (0, 0),
            0,
            Some(8),
        )
        .is_err()
    );
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            0,
            1,
            (0, 0),
            u64::MAX as u128,
            None,
        )
        .is_err()
    );
}

#[test]
fn validate_local_tys_rejects_mixed_refs_and_raw_ptrs() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let shared_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty.clone()),
    };
    let raw_ptr = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty.clone()),
    };
    assert!(validate_local_tys(&[Ty::Unit, shared_ref.clone()]).is_ok());
    assert!(validate_local_tys(&[Ty::Unit, raw_ptr.clone()]).is_ok());
    let mixed = validate_local_tys(&[Ty::Unit, shared_ref.clone(), raw_ptr.clone()]);
    assert!(mixed.unwrap_err().contains("body mixes reference and raw-pointer locals"));
    let nested_array_ref = Ty::Array {
        elem: Box::new(shared_ref.clone()),
        len: 2,
    };
    let nested_array_raw = Ty::Array {
        elem: Box::new(raw_ptr.clone()),
        len: 2,
    };
    assert!(nested_array_ref.has_ref_v2());
    assert!(!nested_array_ref.has_raw_ptr_v2());
    assert!(nested_array_raw.has_raw_ptr_v2());
    assert!(!nested_array_raw.has_ref_v2());
    let nested = validate_local_tys(&[
        Ty::Tuple {
            fields: vec![shared_ref.clone(), u8_ty.clone()],
        },
        raw_ptr.clone(),
    ]);
    assert!(nested.unwrap_err().contains("body mixes reference and raw-pointer locals"));
    let opt_raw = validate_local_tys(&[
        shared_ref.clone(),
        Ty::Option {
            elem: Box::new(raw_ptr.clone()),
        },
    ]);
    assert!(opt_raw.unwrap_err().contains("body mixes reference and raw-pointer locals"));
    let opt_ref = validate_local_tys(&[
        Ty::Option { elem: Box::new(shared_ref.clone()) },
        raw_ptr.clone(),
    ]);
    assert!(opt_ref.unwrap_err().contains("body mixes reference and raw-pointer locals"));
    assert!(Ty::Vec { elem: Box::new(shared_ref.clone()) }.has_ref_v2());
    assert!(Ty::Box { pointee: Box::new(shared_ref) }.has_ref_v2());
    assert!(Ty::Vec { elem: Box::new(raw_ptr.clone()) }.has_raw_ptr_v2());
    assert!(Ty::Box { pointee: Box::new(raw_ptr.clone()) }.has_raw_ptr_v2());
    assert!(!Ty::Box { pointee: Box::new(u8_ty.clone()) }.has_raw_ptr_v2());
    // A `Vec` of scalars counts as a reference, like a `Box`.
    let scalar_vec = Ty::Vec { elem: Box::new(u8_ty) };
    assert!(scalar_vec.has_ref_v2());
    let vec_raw = validate_local_tys(&[scalar_vec, raw_ptr]);
    assert!(vec_raw.unwrap_err().contains("body mixes reference and raw-pointer locals"));
}

#[test]
fn validate_constant_checks_all_ty_and_lit_combinations() {
    let zst_enum = Ty::Enum(
        EnumTy::try_new(
            1,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            EnumTagRepr::ZeroSized,
            vec![0],
        )
        .unwrap(),
    );
    let scalar_enum = Ty::Enum(
        EnumTy::try_new(
            2,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            EnumTagRepr::Scalar(IntTy {
                width: IntWidth::I8,
                signed: true,
            }),
            vec![u128::from(u64::MAX), 1],
        )
        .unwrap(),
    );
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u128_ty = Ty::Int(IntTy {
        width: IntWidth::I128,
        signed: false,
    });
    let ovf_u8 = Ty::OverflowPair(IntTy {
        width: IntWidth::I8,
        signed: false,
    });

    assert_eq!(IntWidth::I128.bits(), 128);
    assert_eq!(IntWidth::I128.mask(), u128::MAX);
    assert_eq!(IntWidth::I128.lean_name(), "i128");

    assert!(validate_constant(&Ty::Unit, &ConstLit::ZeroSized).is_ok());
    assert!(validate_constant(&Ty::Unit, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&Ty::Never, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&Ty::Never, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&ovf_u8, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&ovf_u8, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&Ty::Bool, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&Ty::Bool, &ConstLit::Scalar { bits: 0 }).is_ok());
    assert!(validate_constant(&Ty::Bool, &ConstLit::Scalar { bits: 1 }).is_ok());
    assert!(validate_constant(&Ty::Bool, &ConstLit::Scalar { bits: 2 }).is_err());
    assert!(validate_constant(&Ty::Char, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0 }).is_ok());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0xD7FF }).is_ok());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0xD800 }).is_err());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0xDFFF }).is_err());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0xE000 }).is_ok());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0x10_FFFF }).is_ok());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0x11_0000 }).is_err());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 0 }).is_ok());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 1 }).is_ok());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 0xff }).is_ok());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 2 }).is_err());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 0x1ff }).is_err());
    assert!(validate_constant(&u8_ty, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&u8_ty, &ConstLit::Scalar { bits: 255 }).is_ok());
    assert!(validate_constant(&u8_ty, &ConstLit::Scalar { bits: 256 }).is_err());
    assert!(validate_constant(&u128_ty, &ConstLit::Scalar { bits: u128::MAX }).is_ok());
    assert!(validate_constant(&zst_enum, &ConstLit::ZeroSized).is_ok());
    assert!(validate_constant(&zst_enum, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&scalar_enum, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&scalar_enum, &ConstLit::Scalar { bits: 0xff }).is_ok());
    assert!(validate_constant(&scalar_enum, &ConstLit::Scalar { bits: 1 }).is_ok());
    assert!(validate_constant(&scalar_enum, &ConstLit::Scalar { bits: 2 }).is_err());

    // `Ty::AdtEnum`: non-ZST accepts `RodataBytes` of exact size, ZST
    // accepts `ZeroSized`, and heap-owning payload enums stay refused.
    let isize_ty = IntTy { width: IntWidth::Isize, signed: true };
    let u16_ty = IntTy { width: IntWidth::I16, signed: false };
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let plain_adt = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            10,
            true,
            8,
            2,
            isize_ty,
            vec![0, 1],
            0,
            u16_ty,
            (0, 1),
            AdtTagEncoding::Direct,
            vec![
                Ty::Struct(StructTy::try_new(11, 8, 2, vec![4], vec![u32_ty.clone()]).unwrap()),
                Ty::Struct(StructTy::try_new(12, 8, 2, vec![], vec![]).unwrap()),
            ],
        )
        .unwrap(),
    ));
    let zst_adt = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            13,
            true,
            0,
            0,
            isize_ty,
            vec![0],
            0,
            IntTy { width: IntWidth::I8, signed: false },
            (0, 0),
            AdtTagEncoding::Single,
            vec![Ty::Struct(StructTy::try_new(14, 0, 0, vec![0], vec![Ty::Unit]).unwrap())],
        )
        .unwrap(),
    ));
    let heap_adt = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            15,
            true,
            16,
            3,
            isize_ty,
            vec![0, 1],
            0,
            u16_ty,
            (0, 1),
            AdtTagEncoding::Direct,
            vec![
                Ty::Struct(
                    StructTy::try_new(
                        16,
                        16,
                        3,
                        vec![8],
                        vec![Ty::Box { pointee: Box::new(u32_ty.clone()) }],
                    )
                    .unwrap(),
                ),
                Ty::Struct(StructTy::try_new(17, 16, 3, vec![], vec![]).unwrap()),
            ],
        )
        .unwrap(),
    ));
    assert!(
        validate_constant(
            &plain_adt,
            &ConstLit::RodataBytes {
                bytes: vec![RodataByte::Init { byte: 0 }; 8],
            },
        )
        .is_ok()
    );
    assert!(
        validate_constant(
            &plain_adt,
            &ConstLit::RodataBytes {
                bytes: vec![RodataByte::Init { byte: 0 }; 4],
            },
        )
        .is_err()
    );
    assert!(validate_constant(&plain_adt, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&plain_adt, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&zst_adt, &ConstLit::ZeroSized).is_ok());
    assert!(validate_constant(&zst_adt, &ConstLit::RodataBytes { bytes: vec![] }).is_err());
    assert!(
        validate_constant(
            &heap_adt,
            &ConstLit::RodataBytes {
                bytes: vec![RodataByte::Init { byte: 0 }; 16],
            },
        )
        .is_err()
    );

    // `Body::try_new` refuses direct-local `AssignPlace` through a downcast
    // on `Ty::AdtEnum` and `Ty::Option` (matching `resolvePlaceDestV2`).
    for (label, local_ty, variant_idx) in [
        ("adt_enum_direct_downcast_assign", plain_adt, 0usize),
        (
            "option_direct_downcast_assign",
            Ty::Option { elem: Box::new(u32_ty.clone()) },
            1usize,
        ),
    ] {
        let err = Body::try_new(
            1,
            false,
            vec![Ty::Unit, local_ty],
            vec![Block {
                statements: vec![Statement::AssignPlace {
                    place: Place {
                        local: 1,
                        projection: vec![
                            PlaceElem::Downcast { variant_idx },
                            PlaceElem::Field {
                                index: 0,
                                ty: u32_ty.clone(),
                            },
                        ],
                    },
                    value: Rvalue::Use {
                        operand: Operand::Constant {
                            ty: u32_ty.clone(),
                            lit: ConstLit::Scalar { bits: 1 },
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::direct_downcast_assign".into(),
        )
        .unwrap_err();
        assert!(err.contains("write through a downcast"), "{label}: {err}");
    }
}

#[test]
fn v2_layout_covers_all_variants_and_rejects_non_zst_as_zero() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let u128_ty = Ty::Int(IntTy {
        width: IntWidth::I128,
        signed: false,
    });
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let isize_ty = IntTy {
        width: IntWidth::Isize,
        signed: true,
    };
    let zst_enum = Ty::Enum(
        EnumTy::try_new(11, isize_ty, EnumTagRepr::ZeroSized, vec![0]).unwrap(),
    );
    let u16_enum = Ty::Enum(
        EnumTy::try_new(
            12,
            isize_ty,
            EnumTagRepr::Scalar(IntTy {
                width: IntWidth::I16,
                signed: false,
            }),
            vec![0, 1],
        )
        .unwrap(),
    );

    assert_eq!(Ty::Bool.v2_layout(), Some((1, 0)));
    assert_eq!(Ty::Ordering.v2_layout(), Some((1, 0)));
    assert_eq!(u8_ty.v2_layout(), Some((1, 0)));
    assert_eq!(u16_ty.v2_layout(), Some((2, 1)));
    assert_eq!(u32_ty.v2_layout(), Some((4, 2)));
    assert_eq!(u64_ty.v2_layout(), Some((8, 3)));
    assert_eq!(usize_ty.v2_layout(), Some((8, 3)));
    assert_eq!(u128_ty.v2_layout(), Some((16, 4)));
    assert_eq!(Ty::Char.v2_layout(), Some((4, 2)));
    assert_eq!(Ty::Unit.v2_layout(), Some((0, 0)));
    assert_eq!(Ty::Never.v2_layout(), Some((0, 0)));
    assert_eq!(zst_enum.v2_layout(), Some((0, 0)));
    assert_eq!(u16_enum.v2_layout(), Some((2, 1)));
    assert_eq!(
        Ty::OverflowPair(IntTy {
            width: IntWidth::I32,
            signed: false
        })
        .v2_layout(),
        Some((8, 2))
    );
    assert_eq!(
        Ty::Array {
            elem: Box::new(u32_ty.clone()),
            len: 3
        }
        .v2_layout(),
        Some((12, 2))
    );
    assert_eq!(
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(u64_ty.clone())
        }
        .v2_layout(),
        Some((8, 3))
    );
    assert_eq!(
        Ty::Ref {
            mutability: Mutability::Mut,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        Some((16, 3))
    );
    assert_eq!(
        Ty::RawPtr {
            mutability: Mutability::Shared,
            pointee: Box::new(u64_ty.clone())
        }
        .v2_layout(),
        Some((8, 3))
    );
    assert_eq!(
        Ty::RawPtr {
            mutability: Mutability::Mut,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        Some((16, 3))
    );
    assert_eq!(
        Ty::RangeTo {
            elem: Box::new(usize_ty.clone())
        }
        .v2_layout(),
        Some((8, 3))
    );
    assert_eq!(
        Ty::RangeFrom {
            elem: Box::new(usize_ty.clone())
        }
        .v2_layout(),
        Some((8, 3))
    );
    assert_eq!(
        Ty::Range {
            elem: Box::new(usize_ty)
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Bool)
        }
        .v2_layout(),
        Some((1, 0))
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Unit)
        }
        .v2_layout(),
        Some((1, 0))
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(u64_ty.clone())
        }
        .v2_layout(),
        Some((16, 3))
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice {
                    elem: Box::new(u8_ty.clone())
                })
            })
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::RawPtr {
                mutability: Mutability::Shared,
                pointee: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Option {
                elem: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Tuple {
            fields: vec![u8_ty.clone(), u64_ty]
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Slice {
            elem: Box::new(u8_ty)
        }
        .v2_layout(),
        None
    );
}

#[test]
fn is_owned_data_admits_handles_and_refuses_pointers_and_overflow_pairs() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let boxed = || Box::new(u8_ty.clone());
    for ty in [
        u8_ty.clone(),
        Ty::Bool,
        Ty::Char,
        Ty::Unit,
        Ty::Array {
            elem: boxed(),
            len: 2,
        },
        Ty::Vec { elem: boxed() },
        Ty::Box { pointee: boxed() },
        Ty::Box {
            pointee: Box::new(Ty::Slice { elem: boxed() }),
        },
        Ty::Option {
            elem: Box::new(Ty::Box { pointee: boxed() }),
        },
        // `Option` of plain sized data has its `rustc` layout.
        Ty::Option { elem: boxed() },
    ] {
        assert!(ty.is_owned_data(), "{ty:?}");
    }
    for ty in [
        Ty::OverflowPair(IntTy {
            width: IntWidth::I8,
            signed: false,
        }),
        Ty::Tuple {
            fields: vec![u8_ty.clone(), Ty::Bool],
        },
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: boxed(),
        },
        Ty::RawPtr {
            mutability: Mutability::Mut,
            pointee: boxed(),
        },
        Ty::Slice { elem: boxed() },
        Ty::Option {
            elem: Box::new(Ty::Ref {
                mutability: Mutability::Shared,
                pointee: boxed(),
            }),
        },
        Ty::Vec {
            elem: Box::new(Ty::RawPtr {
                mutability: Mutability::Shared,
                pointee: boxed(),
            }),
        },
    ] {
        assert!(!ty.is_owned_data(), "{ty:?}");
    }
}

/// An array of owned data is owned data and a local type, mirroring
/// `Trusted.MirSemantics.isOwnedDataTyV2` and `isSupportedV2LocalTy`; an
/// array of references is neither.
#[test]
fn arrays_of_owned_data_are_owned_and_local() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let boxes = Ty::Array { elem: Box::new(Ty::Box { pointee: Box::new(u8_ty.clone()) }), len: 2 };
    assert!(boxes.is_owned_data());
    assert!(boxes.is_supported_v2_local());
    let nodes = Ty::Array { elem: Box::new(rec_node(vec![0, 8])), len: 10 };
    assert!(nodes.is_owned_data());
    assert!(nodes.is_supported_v2_local());
    let refs = Ty::Array {
        elem: Box::new(Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty) }),
        len: 2,
    };
    assert!(!refs.is_owned_data());
    assert!(!refs.is_supported_v2_local());
}

/// Only a dead local (neither the return place nor an argument, and
/// mentioned by nothing, not even a storage marker) whose type is outside
/// the local fragment or untranslatable gets `()`; a mentioned local, an
/// argument, the return place, and a dead local of a supported type keep
/// their translation, so validation still refuses the first three.
#[test]
fn dead_local_ty_erases_only_unmentioned_unsupported_locals() {
    let bool_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Bool) };
    // `&mut &bool` is outside the local fragment.
    let ref_ref = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(bool_ref.clone()) };
    assert!(!ref_ref.is_supported_v2_local());
    let bad = || Err::<Ty, String>("unsupported type: str".into());
    // Dead: erased whether the type is outside the fragment or fails.
    assert_eq!(dead_local_ty(3, 1, false, Ok(ref_ref.clone())), Ok(Ty::Unit));
    assert_eq!(dead_local_ty(3, 1, false, bad()), Ok(Ty::Unit));
    // Dead but supported: unchanged.
    assert_eq!(dead_local_ty(3, 1, false, Ok(bool_ref.clone())), Ok(bool_ref));
    // Mentioned (for example only by `StorageLive`): unchanged.
    assert_eq!(dead_local_ty(3, 1, true, Ok(ref_ref.clone())), Ok(ref_ref.clone()));
    assert_eq!(dead_local_ty(3, 1, true, bad()), bad());
    // The return place and arguments: unchanged even when unmentioned.
    assert_eq!(dead_local_ty(0, 1, false, Ok(ref_ref.clone())), Ok(ref_ref.clone()));
    assert_eq!(dead_local_ty(1, 1, false, Ok(ref_ref.clone())), Ok(ref_ref));
    assert_eq!(dead_local_ty(1, 1, false, bad()), bad());
}

/// Synthetic structs (tuples and monomorphized sysroot structs lowered to
/// `MirTy.struct_`) are keyed by canonical identity strings, skipped by
/// nominal `collect_struct_ids`, and checked by
/// `check_synthetic_struct_ids` against crate-local struct/enum ids and
/// against one another (including distinct synthetic types sharing a
/// layout and field list).
#[test]
fn synthetic_structs_are_keyed_and_checked_for_collisions() {
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let vec_u8 = Ty::Vec { elem: Box::new(u8_ty.clone()) };
    let a = StructTy::try_new_tuple(32, 3, vec![24, 0], vec![u64_ty.clone(), vec_u8.clone()])
        .unwrap();
    let a2 = StructTy::try_new_tuple(32, 3, vec![24, 0], vec![u64_ty.clone(), vec_u8.clone()])
        .unwrap();
    assert!(a.is_synthetic());
    assert_eq!(a, a2);
    let b = StructTy::try_new_tuple(32, 3, vec![0, 8], vec![u64_ty.clone(), vec_u8.clone()])
        .unwrap();
    assert_ne!(a.layout().id(), b.layout().id());
    let range_u64 = StructTy::try_new_synthetic(
        "anneal:adt:v1:core::ops::range::Range<u64>".into(),
        16,
        3,
        vec![0, 8],
        vec![u64_ty.clone(), u64_ty.clone()],
    )
    .unwrap();
    let range_to_u64 = StructTy::try_new_synthetic(
        "anneal:adt:v1:core::ops::range::RangeTo<u64>".into(),
        8,
        3,
        vec![0],
        vec![u64_ty.clone()],
    )
    .unwrap();
    let range_from_u64 = StructTy::try_new_synthetic(
        "anneal:adt:v1:core::ops::range::RangeFrom<u64>".into(),
        8,
        3,
        vec![0],
        vec![u64_ty.clone()],
    )
    .unwrap();
    assert!(range_u64.is_synthetic());
    assert_ne!(range_to_u64.layout().id(), range_from_u64.layout().id());
    assert!(
        StructTy::try_new_synthetic(String::new(), 8, 3, vec![0], vec![u64_ty.clone()])
            .unwrap_err()
            .contains("non-empty")
    );
    let none = BTreeSet::new();
    assert_eq!(
        check_synthetic_struct_ids(
            [&a, &a2, &b, &range_u64, &range_to_u64, &range_from_u64],
            &none,
            &none,
        ),
        Ok(())
    );
    // Synthetic structs are skipped by nominal `collect_struct_ids` and
    // collected by `collect_synthetic_structs`.
    let mut ids = BTreeSet::new();
    let mut synthetics = Vec::new();
    Ty::Struct(a.clone()).collect_struct_ids(&mut ids);
    Ty::Struct(range_u64.clone()).collect_struct_ids(&mut ids);
    assert!(ids.is_empty());
    Ty::Struct(a.clone()).collect_synthetic_structs(&mut synthetics);
    Ty::Struct(range_u64.clone()).collect_synthetic_structs(&mut synthetics);
    assert_eq!(synthetics, vec![a.clone(), range_u64.clone()]);
    // Injected collisions fail closed against local structs and enums.
    let id = a.layout().id();
    let clash = BTreeSet::from([id]);
    assert!(check_synthetic_struct_ids([&a], &clash, &none).unwrap_err().contains("collision"));
    assert!(check_synthetic_struct_ids([&a], &none, &clash).unwrap_err().contains("collision"));
    let range_clash = BTreeSet::from([range_u64.layout().id()]);
    assert!(
        check_synthetic_struct_ids([&range_u64], &range_clash, &none)
            .unwrap_err()
            .contains("collision")
    );
    assert!(
        check_synthetic_struct_ids([&range_u64], &none, &range_clash)
            .unwrap_err()
            .contains("collision")
    );
    // Distinct synthetic structs with different layouts sharing an id fail.
    let forged_diff_layout = StructTy {
        synthetic: Some("anneal:adt:v1:forged".into()),
        ..StructTy::try_new(id, 8, 3, vec![0], vec![u64_ty.clone()]).unwrap()
    };
    assert!(
        check_synthetic_struct_ids([&a, &forged_diff_layout], &none, &none)
            .unwrap_err()
            .contains("two synthetic struct types")
    );
    // Distinct synthetic structs with identical layout & fields (such as
    // `RangeTo<u64>` vs `RangeFrom<u64>`, or a 1-tuple vs a range) sharing
    // a 32-bit id still fail closed via their pre-hash keys.
    let forged_same_layout = StructTy {
        synthetic: Some("anneal:adt:v1:core::ops::range::RangeFrom<u64>".into()),
        ..StructTy::try_new(range_to_u64.layout().id(), 8, 3, vec![0], vec![u64_ty.clone()])
            .unwrap()
    };
    assert!(
        check_synthetic_struct_ids([&range_to_u64, &forged_same_layout], &none, &none)
            .unwrap_err()
            .contains("two synthetic struct types")
    );
    let tuple_vec = StructTy::try_new_tuple(24, 3, vec![0], vec![vec_u8.clone()]).unwrap();
    let forged_tuple_vs_range = StructTy {
        synthetic: Some("anneal:adt:v1:core::ops::range::RangeTo<alloc::vec::Vec<u8>>".into()),
        ..StructTy::try_new(tuple_vec.layout().id(), 24, 3, vec![0], vec![vec_u8]).unwrap()
    };
    assert!(
        check_synthetic_struct_ids([&tuple_vec, &forged_tuple_vs_range], &none, &none)
            .unwrap_err()
            .contains("two synthetic struct types")
    );
    // Passing a nominal (non-synthetic) struct fails closed.
    let nominal = StructTy::try_new(12345, 8, 3, vec![0], vec![u64_ty]).unwrap();
    assert!(
        check_synthetic_struct_ids([&nominal], &none, &none)
            .unwrap_err()
            .contains("non-synthetic struct")
    );
}

/// Generic crate-local enum instantiations carry their pre-hash key, from
/// which their id must derive; `collect_enum_ids` records their definition's
/// key instead of their id, and
/// `check_enum_instance_ids` refuses an instantiation id that is reserved
/// (a definition or synthetic struct key) or that a different
/// instantiation or sysroot payload enum shares.
#[test]
fn enum_instances_are_keyed_and_checked_for_collisions() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let make = |id: u32, local: bool, size: usize| {
        AdtEnumTy::try_new(
            id,
            local,
            size,
            0,
            IntTy { width: IntWidth::Isize, signed: true },
            vec![0, 1],
            0,
            IntTy { width: IntWidth::I8, signed: false },
            (0, 1),
            AdtTagEncoding::Direct,
            vec![
                Ty::Struct(StructTy::try_new(61, size, 0, vec![1], vec![u8_ty.clone()]).unwrap()),
                Ty::Struct(StructTy::try_new(62, size, 0, vec![], vec![]).unwrap()),
            ],
        )
        .unwrap()
    };
    let key_u8 = "anneal:enum-inst:v1:rust-path-v1::E<u8>".to_owned();
    let key_u32 = "anneal:enum-inst:v1:rust-path-v1::E<u32>".to_owned();
    let id_u8 = synthetic_struct_id(&key_u8);
    let id_u32 = synthetic_struct_id(&key_u32);
    assert_ne!(id_u8, id_u32);
    let e_u8 = make(id_u8, true, 2).with_instance_key(key_u8.clone(), 40).unwrap();
    let e_u32 = make(id_u32, true, 2).with_instance_key(key_u32.clone(), 40).unwrap();
    // The id must derive from the key, and only local enums take one key.
    for bad in [
        make(id_u32, true, 2).with_instance_key(key_u8.clone(), 40),
        make(id_u8, false, 2).with_instance_key(key_u8.clone(), 40),
        e_u8.clone().with_instance_key(key_u8.clone(), 40),
    ] {
        assert!(bad.unwrap_err().contains("does not derive"));
    }
    let mut ids = BTreeSet::new();
    let mut keyed = Vec::new();
    for aty in [&e_u8, &e_u32] {
        let ty = Ty::AdtEnum(Box::new(aty.clone()));
        ty.collect_enum_ids(&mut ids);
        ty.collect_keyed_enums(&mut keyed);
    }
    // Both instantiations record their definition's key instead.
    assert_eq!(ids, BTreeSet::from([40]));
    let sysroot = make(7, false, 2);
    Ty::AdtEnum(Box::new(sysroot.clone())).collect_keyed_enums(&mut keyed);
    let k_u8 = KeyedEnum::Payload(e_u8.clone());
    let k_u32 = KeyedEnum::Payload(e_u32.clone());
    let k_sysroot = KeyedEnum::Payload(sysroot.clone());
    assert_eq!(keyed, vec![k_u8.clone(), k_u32.clone(), k_sysroot.clone()]);
    let none = BTreeSet::new();
    assert_eq!(check_enum_instance_ids(&keyed, &none), Ok(()));
    // Repeated occurrences of one instantiation are fine.
    assert_eq!(
        check_enum_instance_ids([&k_u8, &k_u8, &k_sysroot, &k_sysroot], &none),
        Ok(())
    );
    // A reserved definition or synthetic struct key fails closed.
    assert!(
        check_enum_instance_ids([&k_u8], &BTreeSet::from([id_u8]))
            .unwrap_err()
            .contains("collision")
    );
    // A forced collision with a different instantiation (same id, other key
    // or layout) or a sysroot payload enum fails closed in either order.
    let forged_key =
        KeyedEnum::Payload(AdtEnumTy { instance: Some((key_u32.clone(), 40)), ..e_u8.clone() });
    let forged_layout =
        KeyedEnum::Payload(make(id_u8, true, 3).with_instance_key(key_u8.clone(), 40).unwrap());
    let forged_sysroot = KeyedEnum::Payload(make(id_u8, false, 2));
    for other in [&forged_key, &forged_layout, &forged_sysroot] {
        for pair in [[&k_u8, other], [other, &k_u8]] {
            assert!(check_enum_instance_ids(pair, &none).unwrap_err().contains("collision"));
        }
    }
    // Fieldless generic enum instantiations follow the same key/collision
    // rules, including cross-collisions with payload enum instances.
    let flag_key_1 = "anneal:enum-inst:v1:rust-path-v1::Flag<1>".to_owned();
    let flag_key_2 = "anneal:enum-inst:v1:rust-path-v1::Flag<2>".to_owned();
    let flag_id_1 = synthetic_struct_id(&flag_key_1);
    let flag_id_2 = synthetic_struct_id(&flag_key_2);
    assert_ne!(flag_id_1, flag_id_2);
    let make_fieldless = |id: u32| {
        EnumTy::try_new(
            id,
            IntTy { width: IntWidth::Isize, signed: true },
            EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
            vec![0, 1],
        )
        .unwrap()
    };
    let flag_1 = make_fieldless(flag_id_1).with_instance_key(flag_key_1.clone(), 42).unwrap();
    let flag_2 = make_fieldless(flag_id_2).with_instance_key(flag_key_2.clone(), 42).unwrap();
    assert!(make_fieldless(flag_id_2).with_instance_key(flag_key_1.clone(), 42).is_err());
    assert!(flag_1.clone().with_instance_key(flag_key_1.clone(), 42).is_err());
    let mut f_ids = BTreeSet::new();
    let mut f_keyed = Vec::new();
    for ety in [&flag_1, &flag_2] {
        let ty = Ty::Enum(ety.clone());
        ty.collect_enum_ids(&mut f_ids);
        ty.collect_keyed_enums(&mut f_keyed);
    }
    assert_eq!(f_ids, BTreeSet::from([42]));
    assert_eq!(check_enum_instance_ids(&f_keyed, &none), Ok(()));
    assert!(
        check_enum_instance_ids(&f_keyed, &BTreeSet::from([flag_id_1]))
            .unwrap_err()
            .contains("collision")
    );
    let forged_fieldless = KeyedEnum::Fieldless(
        make_fieldless(id_u8).with_instance_key(key_u8.clone(), 42).unwrap(),
    );
    for pair in [[&k_u8, &forged_fieldless], [&forged_fieldless, &k_u8]] {
        assert!(check_enum_instance_ids(pair, &none).unwrap_err().contains("collision"));
    }
    // A generic struct instantiation is a synthetic struct that records its
    // definition's key for the nominal collision check.
    let w_u8 = StructTy::try_new_synthetic(
        "anneal:struct-inst:v1:rust-path-v1::W<u8>".into(),
        1,
        0,
        vec![0],
        vec![u8_ty.clone()],
    )
    .unwrap();
    let mut ids = BTreeSet::new();
    Ty::Struct(w_u8.clone().with_instance_def(41).unwrap()).collect_struct_ids(&mut ids);
    assert_eq!(ids, BTreeSet::from([41]));
    let nominal = StructTy::try_new(41, 1, 0, vec![0], vec![u8_ty]).unwrap();
    assert!(nominal.with_instance_def(41).is_err());
    assert!(w_u8.with_instance_def(41).unwrap().with_instance_def(41).is_err());
}

#[test]
fn check_rec_tys_admits_closed_guarded_coherent_recursion() {
    let node = rec_node(vec![0, 8]);
    let shared = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(node.clone()) };
    assert_eq!(check_rec_tys([&node, &shared]), Ok(()));
    // A closed recursive struct nested as a field of another one.
    let outer = Ty::RecAdt {
        id: 8,
        defn: Box::new(raw_struct(
            8,
            24,
            vec![0, 16],
            vec![node.clone(), Ty::Box { pointee: Box::new(Ty::RecSelf { id: 8 }) }],
        )),
    };
    assert_eq!(check_rec_tys([&outer, &node]), Ok(()));
    // One unfolding closes the definition.
    let Some(Ty::Struct(unfolded)) = node.unfold_rec() else { panic!("unfold") };
    assert_eq!(
        unfolded.fields()[1],
        Ty::Option { elem: Box::new(Ty::Box { pointee: Box::new(node.clone()) }) }
    );
}

/// The recursive-struct and handle arms of `has_ref_v2`,
/// `has_raw_ptr_v2`, and `is_supported_v2_local` mirror Lean's
/// `tyHasRefV2`, `tyHasRawPtrV2`, and `isSupportedV2LocalTy`.
#[test]
fn rec_adt_local_predicates_mirror_lean() {
    let node = rec_node(vec![0, 8]);
    // `parent: Option<Box<Node>>` holds a `Box`, which counts as a
    // reference.
    assert!(node.has_ref_v2());
    assert!(!node.has_raw_ptr_v2());
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let raw = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty) };
    let with_raw = Ty::RecAdt {
        id: 9,
        defn: Box::new(raw_struct(
            9,
            16,
            vec![0, 8],
            vec![raw, Ty::Box { pointee: Box::new(Ty::RecSelf { id: 9 }) }],
        )),
    };
    assert!(with_raw.has_raw_ptr_v2());
    assert!(node.is_supported_v2_local());
    assert!(Ty::Box { pointee: Box::new(node.clone()) }.is_supported_v2_local());
    // A bare back edge is not a local type, even behind a handle.
    let back = Ty::Box { pointee: Box::new(Ty::RecSelf { id: 7 }) };
    assert!(!back.is_supported_v2_local());
    assert!(!Ty::Vec { elem: Box::new(Ty::RecSelf { id: 7 }) }.is_supported_v2_local());
    let shared_back = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(back) };
    assert!(!shared_back.is_supported_v2_local());
}

#[test]
fn check_rec_tys_refuses_ill_formed_or_incoherent_recursion() {
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let back = |id| Ty::Box { pointee: Box::new(Ty::RecSelf { id }) };
    let cases: [(&str, Vec<Ty>, &str); 9] = [
        (
            "inline back edge",
            vec![Ty::RecAdt {
                id: 7,
                defn: Box::new(raw_struct(7, 8, vec![0], vec![Ty::RecSelf { id: 7 }])),
            }],
            "ill-formed",
        ),
        ("unbound back edge", vec![back(7)], "ill-formed"),
        (
            "mutual recursion",
            vec![Ty::RecAdt {
                id: 7,
                defn: Box::new(raw_struct(
                    7,
                    8,
                    vec![0],
                    vec![Ty::Box {
                        pointee: Box::new(Ty::RecAdt {
                            id: 8,
                            defn: Box::new(raw_struct(8, 8, vec![0], vec![back(7)])),
                        }),
                    }],
                )),
            }],
            "ill-formed",
        ),
        (
            "rebinding",
            vec![Ty::RecAdt {
                id: 7,
                defn: Box::new(raw_struct(
                    7,
                    8,
                    vec![0],
                    vec![Ty::Box { pointee: Box::new(rec_node(vec![0, 8])) }],
                )),
            }],
            "two different definitions",
        ),
        (
            "head mismatch",
            vec![Ty::RecAdt { id: 7, defn: Box::new(raw_struct(8, 8, vec![0], vec![back(7)])) }],
            "ill-formed",
        ),
        (
            "two definitions",
            vec![rec_node(vec![0, 8]), rec_node(vec![8, 0])],
            "two different definitions",
        ),
        (
            "plain struct reuses the id",
            vec![rec_node(vec![0, 8]), raw_struct(7, 8, vec![0], vec![u64_ty.clone()])],
            "reused by a plain struct",
        ),
        (
            "binder reuses an earlier plain id",
            vec![raw_struct(7, 8, vec![0], vec![u64_ty]), rec_node(vec![0, 8])],
            "reused by a plain struct",
        ),
        (
            "conflicting definition nested under a repeated binder",
            vec![
                Ty::Box { pointee: Box::new(rec_node(vec![0, 8])) },
                Ty::Ref {
                    mutability: Mutability::Shared,
                    pointee: Box::new(rec_node(vec![0, 8])),
                },
                rec_node(vec![8, 0]),
            ],
            "two different definitions",
        ),
    ];
    for (name, tys, needle) in cases {
        let err = check_rec_tys(tys.iter()).expect_err(name);
        assert!(err.contains(needle), "{name}: {err}");
    }
}

/// The binder walk in `check_rec_tys` decides admission exactly as the
/// checks it replaced: every type is well-formed (`Ty::rec_ty_wf`), every
/// binder occurrence of an id has the same definition, and no plain
/// struct or payload enum reuses a binder id. Both are run on every
/// ordered triple drawn from a pool of coherent, conflicting, nested,
/// plain, and ill-formed types.
#[test]
fn check_rec_tys_walk_matches_wf_and_pairwise_coherence() {
    fn keys<'a>(ty: &'a Ty, binders: &mut Vec<(u32, &'a Ty)>, plain: &mut Vec<u32>) {
        match ty {
            Ty::RecAdt { id, defn } => {
                binders.push((*id, defn));
                match &**defn {
                    Ty::Struct(sty) => sty.fields().iter().for_each(|f| keys(f, binders, plain)),
                    Ty::AdtEnum(aty) => {
                        aty.variants().iter().for_each(|v| keys(v, binders, plain))
                    }
                    other => keys(other, binders, plain),
                }
            }
            Ty::Struct(sty) => {
                plain.push(sty.layout().id());
                sty.fields().iter().for_each(|f| keys(f, binders, plain));
            }
            Ty::AdtEnum(aty) => {
                plain.push(aty.layout().id());
                aty.variants().iter().for_each(|v| keys(v, binders, plain));
            }
            Ty::Ref { pointee, .. } | Ty::Box { pointee } => keys(pointee, binders, plain),
            Ty::Option { elem } | Ty::Vec { elem } => keys(elem, binders, plain),
            _ => {}
        }
    }
    fn pairwise(tys: &[&Ty]) -> bool {
        let (mut binders, mut plain) = (Vec::new(), Vec::new());
        tys.iter().for_each(|t| keys(t, &mut binders, &mut plain));
        binders.iter().all(|(i, d)| {
            binders.iter().all(|(j, e)| i != j || d == e) && !plain.contains(i)
        })
    }
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    // `enum E { A(u8), B(Box<E>) }` with layout id 5, its payload structs
    // having layout ids `a` and `a + 1`; `B`'s field is `back`.
    let adt = |a: u32, back: Ty| {
        let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
        Ty::AdtEnum(Box::new(
            AdtEnumTy::try_new(
                5,
                true,
                16,
                3,
                IntTy { width: IntWidth::Isize, signed: true },
                vec![0, 1],
                0,
                IntTy { width: IntWidth::I8, signed: false },
                (0, 1),
                AdtTagEncoding::Direct,
                vec![
                    Ty::Struct(StructTy::try_new(a, 16, 3, vec![1], vec![u8_ty]).unwrap()),
                    Ty::Struct(StructTy::try_new(a + 1, 16, 3, vec![8], vec![back]).unwrap()),
                ],
            )
            .unwrap(),
        ))
    };
    let back5 = || Ty::Box { pointee: Box::new(Ty::RecSelf { id: 5 }) };
    let node = rec_node(vec![0, 8]);
    let swapped = rec_node(vec![8, 0]);
    let other = Ty::RecAdt {
        id: 8,
        defn: Box::new(raw_struct(
            8,
            24,
            vec![0, 16],
            vec![node.clone(), Ty::Box { pointee: Box::new(Ty::RecSelf { id: 8 }) }],
        )),
    };
    let other_swapped = Ty::RecAdt {
        id: 8,
        defn: Box::new(raw_struct(
            8,
            24,
            vec![0, 16],
            vec![swapped.clone(), Ty::Box { pointee: Box::new(Ty::RecSelf { id: 8 }) }],
        )),
    };
    let pool = [
        node.clone(),
        swapped,
        other,
        other_swapped,
        Ty::Box { pointee: Box::new(node.clone()) },
        raw_struct(7, 8, vec![0], vec![u64_ty.clone()]),
        raw_struct(8, 8, vec![0], vec![u64_ty.clone()]),
        raw_struct(9, 16, vec![0, 8], vec![u64_ty, Ty::Vec { elem: Box::new(node.clone()) }]),
        // Rebinds id 7 inside its own definition.
        Ty::RecAdt {
            id: 7,
            defn: Box::new(raw_struct(
                7,
                8,
                vec![0],
                vec![Ty::Box { pointee: Box::new(node.clone()) }],
            )),
        },
        // Head mismatch: binder 7 defines the struct with layout id 9.
        Ty::RecAdt {
            id: 7,
            defn: Box::new(raw_struct(9, 8, vec![0], vec![Ty::Box {
                pointee: Box::new(Ty::RecSelf { id: 7 }),
            }])),
        },
        // A back edge naming another binder, nested under a binder.
        Ty::RecAdt {
            id: 9,
            defn: Box::new(raw_struct(9, 8, vec![0], vec![Ty::Vec {
                elem: Box::new(Ty::RecSelf { id: 8 }),
            }])),
        },
        Ty::Vec { elem: Box::new(Ty::RecSelf { id: 7 }) },
        // A recursive payload enum, a conflicting definition of it, and a
        // plain payload enum reusing its layout id.
        Ty::RecAdt { id: 5, defn: Box::new(adt(61, back5())) },
        Ty::Box { pointee: Box::new(Ty::RecAdt { id: 5, defn: Box::new(adt(63, back5())) }) },
        adt(65, Ty::Box { pointee: Box::new(Ty::Unit) }),
    ];
    for a in &pool {
        for b in &pool {
            for c in &pool {
                let tys = [a, b, c];
                assert_eq!(
                    check_rec_tys(tys).is_ok(),
                    tys.iter().all(|t| t.rec_ty_wf(None)) && pairwise(&tys),
                    "{a:?}\n{b:?}\n{c:?}"
                );
            }
        }
    }
}

/// `niche_field_untagged` mirrors
/// `Trusted.MirSemantics.adtNicheFieldUntaggedV2` on the cases of
/// `refute_step_v2_ref_mut_niche_field`.
#[test]
fn niche_field_untagged_mirrors_lean() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let opt_u8 = Ty::Option { elem: Box::new(u8_ty.clone()) };
    let niche = |id: u32, size: usize, align: u32, tag: IntWidth, valid: (u128, u128),
                 start: u128, payload: StructTy| {
        AdtEnumTy::try_new(
            id,
            true,
            size,
            align,
            IntTy { width: IntWidth::Isize, signed: true },
            vec![0, 1],
            0,
            IntTy { width: tag, signed: false },
            valid,
            AdtTagEncoding::Niche { untagged: 1, first: 0, last: 0, start },
            vec![
                Ty::Struct(StructTy::try_new(id * 10 + 1, size, align, vec![], vec![]).unwrap()),
                Ty::Struct(payload),
            ],
        )
        .unwrap()
    };
    // `enum O { None, Some(Option<u8>, u8) }`, niche `start`.
    let o = |start: u128, valid_end: u128| {
        niche(6, 3, 0, IntWidth::I8, (0, valid_end), start,
            StructTy::try_new(62, 3, 0, vec![0, 2], vec![opt_u8.clone(), u8_ty.clone()])
                .unwrap())
    };
    assert!(niche_field_untagged(&o(2, 2), 1, 0, &opt_u8));
    assert!(niche_field_untagged(&o(2, 2), 1, 1, &u8_ty));
    assert!(!niche_field_untagged(&o(2, 2), 1, 1, &opt_u8));
    assert!(!niche_field_untagged(&o(1, 2), 1, 0, &opt_u8));
    assert!(!niche_field_untagged(&o(2, 0), 1, 0, &opt_u8));
    // The tagged variant `None` has no fields.
    assert!(!niche_field_untagged(&o(2, 2), 0, 0, &u8_ty));
    // `Option<W>` for `struct W { v: Vec<u8> }`: `None` is the capacity
    // niche `u64::MAX`.
    let w = Ty::Struct(
        StructTy::try_new(73, 24, 3, vec![0], vec![Ty::Vec { elem: Box::new(u8_ty.clone()) }])
            .unwrap(),
    );
    let vec_opt = niche(7, 24, 3, IntWidth::I64, (u64::MAX as u128, i64::MAX as u128),
        u64::MAX as u128, StructTy::try_new(72, 24, 3, vec![0], vec![w.clone()]).unwrap());
    assert!(niche_field_untagged(&vec_opt, 1, 0, &w));
    // A tag in the padding of the field's struct.
    let pad = Ty::Struct(StructTy::try_new(83, 3, 0, vec![1], vec![u8_ty.clone()]).unwrap());
    let pad_opt = niche(8, 3, 0, IntWidth::I8, (0, 2), 2,
        StructTy::try_new(82, 3, 0, vec![0], vec![pad.clone()]).unwrap());
    assert!(!niche_field_untagged(&pad_opt, 1, 0, &pad));
    // A `char` (an unmodeled valid range) holding the tag.
    let ch = niche(9, 4, 2, IntWidth::I32, (0, 0x110000), 0x110000,
        StructTy::try_new(92, 4, 2, vec![0], vec![Ty::Char]).unwrap());
    assert!(!niche_field_untagged(&ch, 1, 0, &Ty::Char));
    // `Option<&mut u64>` lowered to a null-niche payload enum: the reference
    // is the whole `isize` tag, and a valid reference is never null.
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let ref_u64 = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(u64_ty) };
    let ref_opt = |start: u128| {
        niche(10, 8, 3, IntWidth::Isize, (0, u64::MAX as u128), start,
            StructTy::try_new_variant_tb(102, 8, 3, vec![0], vec![ref_u64.clone()]).unwrap())
    };
    assert!(niche_field_untagged(&ref_opt(0), 1, 0, &ref_u64));
    // A niche other than null is not one a valid reference avoids.
    assert!(!niche_field_untagged(&ref_opt(1), 1, 0, &ref_u64));
    assert!(!niche_field_untagged(&ref_opt(0), 0, 0, &ref_u64));
}

#[test]
fn struct_ty_try_new_mirrors_struct_layout_valid() {
    assert!(StructTy::try_new(1, 0, 0, vec![], vec![]).is_ok());
    let pair = pair_ty();
    assert_eq!(pair.v2_layout(), Some((8, 2)));
    assert!(pair.is_supported_v2_data());
    assert!(pair.is_supported_v2_local());
    assert!(pair.is_retag_noop());
    assert!(pair.is_sized());
    assert!(pair.is_profile_v2());
    assert!(!pair.is_array_eq_elem_supported());
    assert!(!pair.has_ref_v2() && !pair.has_raw_ptr_v2());

    let err = |r: Result<StructTy, String>| r.unwrap_err();
    assert!(
        err(StructTy::try_new(1, 8, 2, vec![0], vec![u8_ty(), u32_ty()])).contains("offsets")
    );
    assert!(
        err(StructTy::try_new(1, 8, 2, vec![0, 1], vec![u8_ty(), u32_ty()]))
            .contains("misaligned")
    );
    assert!(
        err(StructTy::try_new(1, 8, 2, vec![0, 0], vec![u32_ty(), u32_ty()]))
            .contains("overlaps")
    );
    assert!(
        err(StructTy::try_new(1, 4, 2, vec![0, 4], vec![u32_ty(), u8_ty()]))
            .contains("exceeds the struct size")
    );
    assert!(
        err(StructTy::try_new(1, 6, 2, vec![0, 4], vec![u32_ty(), u8_ty()]))
            .contains("not a multiple")
    );
    // `#[repr(packed)]` (`align_log2 = 0`) and `#[repr(packed(2))]`
    // (`align_log2 = 1`) cap each field's required alignment at `align_log2`,
    // while still enforcing alignment modulo
    // `2^(min(field_align, struct_align))`.
    let packed1 =
        Ty::Struct(StructTy::try_new(1, 5, 0, vec![0, 1], vec![u8_ty(), u32_ty()]).unwrap());
    assert!(
        Ty::RawPtr {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Slice { elem: Box::new(packed1.clone()) }),
        }
        .is_supported_v2_local()
    );
    assert!(
        !Ty::RawPtr {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(Ty::Vec { elem: Box::new(u8_ty()) }),
            }),
        }
        .is_supported_v2_local()
    );
    assert!(
        !Ty::RawPtr {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(Ty::Tuple { fields: vec![u8_ty(), Ty::Bool] }),
            }),
        }
        .is_supported_v2_local()
    );
    assert!(StructTy::try_new(1, 6, 1, vec![0, 2], vec![u8_ty(), u32_ty()]).is_ok());
    assert!(
        err(StructTy::try_new(1, 6, 1, vec![0, 1], vec![u8_ty(), u32_ty()]))
            .contains("misaligned")
    );
    assert!(err(StructTy::try_new(1, 1 << 61, 0, vec![], vec![])).contains("2^61"));
    let shared_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) };
    assert!(
        err(StructTy::try_new(1, 8, 3, vec![0], vec![shared_ref]))
            .contains("Profile v2 owned data")
    );
    // Owned `Box<[T]>` and `Vec<T>` fields of data elements are admitted,
    // but a `Box` of a reference is not.
    let boxed_slice = Ty::Box { pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }) };
    let vec_u8 = Ty::Vec { elem: Box::new(u8_ty()) };
    assert!(StructTy::try_new(1, 40, 3, vec![0, 16], vec![boxed_slice, vec_u8]).is_ok());
    let box_ref = Ty::Box {
        pointee: Box::new(Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) }),
    };
    assert!(err(StructTy::try_new(1, 8, 3, vec![0], vec![box_ref])).contains("owned data"));
    // Zero-sized fields may share offsets with other fields.
    assert!(StructTy::try_new(1, 4, 2, vec![0, 0], vec![u32_ty(), Ty::Unit]).is_ok());
    // Nested structs and arrays of structs are data types.
    let nested = Ty::Struct(
        StructTy::try_new(
            2,
            24,
            2,
            vec![0, 8],
            vec![pair_ty(), Ty::Array { elem: Box::new(pair_ty()), len: 2 }],
        )
        .unwrap(),
    );
    let mut ids = BTreeSet::new();
    nested.collect_struct_ids(&mut ids);
    assert_eq!(ids, BTreeSet::from([2, 77]));
}

#[test]
fn struct_constants_require_zero_sized_or_full_layout_bytes() {
    let unit_struct = Ty::Struct(StructTy::try_new(3, 0, 0, vec![], vec![]).unwrap());
    assert!(validate_constant(&unit_struct, &ConstLit::ZeroSized).is_ok());
    assert!(validate_constant(&unit_struct, &ConstLit::RodataBytes { bytes: vec![] }).is_err());
    let pair = pair_ty();
    assert!(validate_constant(&pair, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&pair, &ConstLit::Scalar { bits: 0 }).is_err());
    let bytes = |n| ConstLit::RodataBytes { bytes: vec![RodataByte::Uninit; n] };
    assert!(validate_constant(&pair, &bytes(8)).is_ok());
    assert!(validate_constant(&pair, &bytes(7)).is_err());
}

#[test]
fn option_box_str_v2_layout_matches_wide_box_str() {
    let box_str = Ty::Box { pointee: Box::new(Ty::Str) };
    let opt_box_str = Ty::Option { elem: Box::new(box_str.clone()) };
    assert_eq!(box_str.v2_layout(), Some((16, 3)));
    assert_eq!(opt_box_str.v2_layout(), Some((16, 3)));
}

#[test]
fn str_and_slice_refs_admitted_in_nested_ref_locals_and_rejected_in_ref_enum_v2() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let shared_str = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Str),
    };
    let mut_str = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Str),
    };
    let shared_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    let mut_slice = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    assert!(shared_str.is_supported_v2_local());
    assert!(mut_str.is_supported_v2_local());
    assert!(!shared_str.is_ref_enum_field_v2());
    assert!(!mut_str.is_ref_enum_field_v2());
    assert!(!shared_slice.is_ref_enum_field_v2());

    // Intra-body `&&str`, `& &mut str`, `&&[T]`, and `& &mut [T]` are admitted
    // locals (and still flagged by `has_nested_ref_v2` so signatures refuse
    // them).
    for inner in [&shared_str, &mut_str, &shared_slice, &mut_slice] {
        let nested = Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(inner.clone()),
        };
        assert!(nested.is_supported_v2_local(), "{nested:?}");
        assert!(nested.has_nested_ref_v2(), "{nested:?}");
        assert_eq!(nested.v2_layout(), Some((8, 3)));
    }

    // `&mut &mut str`, `&mut &str`, `&mut &[T]`, `&mut &mut [T]`, `&&[&u8]`,
    // and `&&&str` remain rejected fail-closed.
    let bad_nested = [
        Ty::Ref {
            mutability: Mutability::Mut,
            pointee: Box::new(mut_str),
        },
        Ty::Ref {
            mutability: Mutability::Mut,
            pointee: Box::new(shared_str.clone()),
        },
        Ty::Ref {
            mutability: Mutability::Mut,
            pointee: Box::new(shared_slice.clone()),
        },
        Ty::Ref {
            mutability: Mutability::Mut,
            pointee: Box::new(mut_slice),
        },
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice {
                    elem: Box::new(Ty::Ref {
                        mutability: Mutability::Shared,
                        pointee: Box::new(u8_ty),
                    }),
                }),
            }),
        },
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(shared_str),
            }),
        },
    ];
    for ty in &bad_nested {
        assert!(!ty.is_supported_v2_local(), "unexpectedly admitted {ty:?}");
    }
}

#[test]
fn validate_constant_admits_heap_free_rec_adt_variant_and_refuses_heap_variant() {
    let v_empty = Ty::Struct(StructTy::try_new(901, 16, 3, vec![], vec![]).unwrap());
    let v_rec = Ty::Struct(
        StructTy::try_new(
            902,
            16,
            3,
            vec![8],
            vec![Ty::Box { pointee: Box::new(Ty::RecSelf { id: 900 }) }],
        )
        .unwrap(),
    );
    let adt = AdtEnumTy::try_new(
        900,
        true,
        16,
        3,
        IntTy { width: IntWidth::Isize, signed: true },
        vec![0, 1],
        0,
        IntTy { width: IntWidth::I8, signed: false },
        (0, 1),
        AdtTagEncoding::Direct,
        vec![v_empty, v_rec],
    )
    .unwrap();
    let rec_ty = Ty::RecAdt { id: 900, defn: Box::new(Ty::AdtEnum(Box::new(adt))) };
    let mut empty_bytes = vec![RodataByte::Uninit; 16];
    empty_bytes[0] = RodataByte::Init { byte: 0 };
    let mut rec_bytes = vec![RodataByte::Uninit; 16];
    rec_bytes[0] = RodataByte::Init { byte: 1 };

    assert!(
        validate_constant(&rec_ty, &ConstLit::RodataBytes { bytes: empty_bytes.clone() })
            .is_ok()
    );
    assert!(
        validate_constant(&rec_ty, &ConstLit::RodataBytes { bytes: rec_bytes.clone() })
            .is_err()
    );
    let ref_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(rec_ty.clone()),
    };
    assert!(
        validate_constant(
            &ref_ty,
            &ConstLit::RodataRef {
                bytes: empty_bytes.clone(),
                align_log2: 3,
                offset_bytes: 0,
                slice_len: None,
            },
        )
        .is_ok()
    );
    assert!(
        validate_constant(
            &ref_ty,
            &ConstLit::RodataRef {
                bytes: rec_bytes,
                align_log2: 3,
                offset_bytes: 0,
                slice_len: None,
            },
        )
        .is_err()
    );
    // Raw pointers into `.rodata` stay restricted to pure V2 data types.
    let raw_ptr_ty = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(rec_ty),
    };
    assert!(
        validate_constant(
            &raw_ptr_ty,
            &ConstLit::RodataRef {
                bytes: empty_bytes,
                align_log2: 3,
                offset_bytes: 0,
                slice_len: None,
            },
        )
        .is_err()
    );

    // Niche-encoded Box-null recursive enum `{ A(Box<Self>), B }`:
    // tag 0 selects heap-free variant `B` (admitted), non-zero tag 8
    // selects `A(Box<Self>)` (refused), and uninit tag is refused.
    let niche_v_rec = Ty::Struct(
        StructTy::try_new(
            911,
            8,
            3,
            vec![0],
            vec![Ty::Box { pointee: Box::new(Ty::RecSelf { id: 910 }) }],
        )
        .unwrap(),
    );
    let niche_v_empty = Ty::Struct(StructTy::try_new(912, 8, 3, vec![], vec![]).unwrap());
    let niche_adt = AdtEnumTy::try_new(
        910,
        true,
        8,
        3,
        IntTy { width: IntWidth::Isize, signed: true },
        vec![0, 1],
        0,
        IntTy { width: IntWidth::I64, signed: false },
        (1, u64::MAX as u128),
        AdtTagEncoding::Niche { untagged: 0, first: 1, last: 1, start: 0 },
        vec![niche_v_rec, niche_v_empty],
    )
    .unwrap();
    let niche_rec_ty = Ty::RecAdt { id: 910, defn: Box::new(Ty::AdtEnum(Box::new(niche_adt))) };
    let niche_empty_bytes = vec![RodataByte::Init { byte: 0 }; 8];
    let mut niche_rec_bytes = vec![RodataByte::Init { byte: 0 }; 8];
    niche_rec_bytes[0] = RodataByte::Init { byte: 8 };
    let niche_uninit_bytes = vec![RodataByte::Uninit; 8];
    assert!(
        validate_constant(
            &niche_rec_ty,
            &ConstLit::RodataBytes { bytes: niche_empty_bytes },
        )
        .is_ok()
    );
    assert!(
        validate_constant(
            &niche_rec_ty,
            &ConstLit::RodataBytes { bytes: niche_rec_bytes },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &niche_rec_ty,
            &ConstLit::RodataBytes { bytes: niche_uninit_bytes },
        )
        .is_err()
    );

    // Heap-free non-recursive payload enum carrying `Option<u32>` (e.g.
    // `Result<Option<u32>, ()>::Ok(Some(5))`) remains admitted as a
    // `.rodataBytes` constant.
    let opt_u32 = Ty::Option {
        elem: Box::new(Ty::Int(IntTy { width: IntWidth::I32, signed: false })),
    };
    let v_ok_opt =
        Ty::Struct(StructTy::try_new(921, 12, 2, vec![4], vec![opt_u32]).unwrap());
    let v_err_unit = Ty::Struct(StructTy::try_new(922, 12, 2, vec![], vec![]).unwrap());
    let res_opt_adt = AdtEnumTy::try_new(
        920,
        false,
        12,
        2,
        IntTy { width: IntWidth::Isize, signed: true },
        vec![0, 1],
        0,
        IntTy { width: IntWidth::I8, signed: false },
        (0, 1),
        AdtTagEncoding::Direct,
        vec![v_ok_opt, v_err_unit],
    )
    .unwrap();
    let res_opt_ty = Ty::AdtEnum(Box::new(res_opt_adt));
    let mut res_opt_bytes = vec![RodataByte::Init { byte: 0 }; 12];
    res_opt_bytes[4] = RodataByte::Init { byte: 1 };
    res_opt_bytes[8] = RodataByte::Init { byte: 5 };
    assert!(
        validate_constant(&res_opt_ty, &ConstLit::RodataBytes { bytes: res_opt_bytes })
            .is_ok()
    );
}

#[test]
fn generic_ptr_or_ref_struct_enforces_no_mix_and_identity() {
    let u8_ty = u8_ty();
    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
    let mut_ref_u8 = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(u8_ty.clone()) };
    let raw_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
    let raw_mut_str = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Str) };
    let nested_ref_u8 =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(ref_u8.clone()) };
    let nested_raw_u8 =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(raw_u8.clone()) };

    // Empty synthetic key fails closed.
    assert!(
        StructTy::try_new_synthetic_ptr_or_ref(String::new(), 8, 3, vec![0], vec![ref_u8.clone()])
            .is_err()
    );
    // Nested references and raw pointers to raw pointers fail closed.
    assert!(
        StructTy::try_new_synthetic_ptr_or_ref(
            "anneal:struct-inst:v1:rust-path-v1::BadRef<u8>".into(),
            8,
            3,
            vec![0],
            vec![nested_ref_u8],
        )
        .is_err()
    );
    assert!(
        StructTy::try_new_synthetic_ptr_or_ref(
            "anneal:struct-inst:v1:rust-path-v1::BadRaw<u8>".into(),
            8,
            3,
            vec![0],
            vec![nested_raw_u8],
        )
        .is_err()
    );

    let ref_wrap = StructTy::try_new_synthetic_ptr_or_ref(
        "anneal:struct-inst:v1:rust-path-v1::RefWrap<'_, u8>".into(),
        8,
        3,
        vec![0],
        vec![ref_u8.clone()],
    )
    .unwrap()
    .with_instance_def(101)
    .unwrap();
    let mut_wrap = StructTy::try_new_synthetic_ptr_or_ref(
        "anneal:struct-inst:v1:rust-path-v1::MutWrap<'_, u8>".into(),
        8,
        3,
        vec![0],
        vec![mut_ref_u8.clone()],
    )
    .unwrap()
    .with_instance_def(102)
    .unwrap();
    let raw_wrap = StructTy::try_new_synthetic_ptr_or_ref(
        "anneal:struct-inst:v1:rust-path-v1::RawWrap<u8>".into(),
        8,
        3,
        vec![0],
        vec![raw_u8.clone()],
    )
    .unwrap()
    .with_instance_def(103)
    .unwrap();
    let raw_str_wrap = StructTy::try_new_synthetic_ptr_or_ref(
        "anneal:struct-inst:v1:rust-path-v1::RawWrap<str>".into(),
        16,
        3,
        vec![0],
        vec![raw_mut_str],
    )
    .unwrap()
    .with_instance_def(103)
    .unwrap();
    let mixed_struct = Ty::Struct(
        StructTy::try_new_synthetic_ptr_or_ref(
            "anneal:struct-inst:v1:rust-path-v1::Mixed<'_, u8>".into(),
            16,
            3,
            vec![0, 8],
            vec![ref_u8.clone(), raw_u8.clone()],
        )
        .unwrap(),
    );

    let ref_wrap_ty = Ty::Struct(ref_wrap.clone());
    let mut_wrap_ty = Ty::Struct(mut_wrap);
    let raw_wrap_ty = Ty::Struct(raw_wrap);
    let raw_str_wrap_ty = Ty::Struct(raw_str_wrap);

    assert!(ref_wrap_ty.is_ptr_or_ref_struct_v2());
    assert!(ref_wrap_ty.is_supported_v2_local());
    assert!(ref_wrap_ty.has_ref_v2());
    assert!(!ref_wrap_ty.has_raw_ptr_v2());
    assert!(!ref_wrap_ty.is_retag_noop());

    assert!(mut_wrap_ty.is_ptr_or_ref_struct_v2());
    assert!(mut_wrap_ty.is_supported_v2_local());
    assert!(mut_wrap_ty.has_ref_v2());
    assert!(!mut_wrap_ty.has_raw_ptr_v2());
    assert!(!mut_wrap_ty.is_retag_noop());

    assert!(raw_wrap_ty.is_ptr_or_ref_struct_v2());
    assert!(raw_wrap_ty.is_supported_v2_local());
    assert!(!raw_wrap_ty.has_ref_v2());
    assert!(raw_wrap_ty.has_raw_ptr_v2());
    assert!(raw_wrap_ty.is_retag_noop());

    assert!(raw_str_wrap_ty.is_ptr_or_ref_struct_v2());
    assert!(raw_str_wrap_ty.is_supported_v2_local());
    assert!(!raw_str_wrap_ty.has_ref_v2());
    assert!(raw_str_wrap_ty.has_raw_ptr_v2());

    // Synthetic instantiation identity & definition tracking stay intact.
    assert!(ref_wrap.is_synthetic());
    let mut def_ids = BTreeSet::new();
    ref_wrap_ty.collect_struct_ids(&mut def_ids);
    assert_eq!(def_ids, BTreeSet::from([101]));
    let mut synthetics = Vec::new();
    ref_wrap_ty.collect_synthetic_structs(&mut synthetics);
    assert_eq!(synthetics, vec![ref_wrap]);

    // Ref-only and raw-pointer-only bodies succeed; every mixed combination
    // fails closed.
    assert!(validate_local_tys(&[u8_ty.clone(), ref_wrap_ty.clone(), mut_wrap_ty.clone()]).is_ok());
    assert!(validate_local_tys(&[u8_ty.clone(), raw_wrap_ty.clone(), raw_str_wrap_ty]).is_ok());
    assert!(validate_local_tys(&[u8_ty.clone(), mixed_struct]).is_err());
    assert!(validate_local_tys(&[u8_ty.clone(), ref_wrap_ty.clone(), raw_u8]).is_err());
    assert!(validate_local_tys(&[u8_ty.clone(), ref_u8, raw_wrap_ty.clone()]).is_err());
    assert!(validate_local_tys(&[u8_ty, ref_wrap_ty, raw_wrap_ty]).is_err());
}
#[test]
fn fmt_formatter_ty_predicates_layout_and_fail_closed_matrix() {
    let fmt = Ty::FmtFormatter;
    let mut_fmt = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(fmt.clone()) };
    let shared_fmt = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(fmt.clone()) };
    let raw_const_fmt =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(fmt.clone()) };
    let raw_mut_fmt = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(fmt.clone()) };
    let nested_fmt = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(mut_fmt.clone()) };
    let opt_mut_fmt = Ty::Option { elem: Box::new(mut_fmt.clone()) };
    let slice_fmt = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(fmt.clone()) }),
    };
    let arr_fmt = Ty::Array { elem: Box::new(fmt.clone()), len: 1 };
    let box_fmt = Ty::Box { pointee: Box::new(fmt.clone()) };
    let vec_fmt = Ty::Vec { elem: Box::new(fmt.clone()) };

    // Only `&mut core::fmt::Formatter<'_>` is an admitted local, carrying an
    // 8-byte thin pointer layout; bare `Formatter` is layout-opaque.
    assert!(!fmt.is_sized());
    assert_eq!(fmt.v2_layout(), None);
    assert!(!fmt.is_supported_v2_local());
    assert!(!fmt.is_owned_data());
    assert!(!fmt.is_supported_v2_data());
    assert!(!fmt.is_sized_no_ref());
    assert!(!fmt.is_option_payload_supported_v2());
    assert!(fmt.is_profile_v2());

    assert!(mut_fmt.is_supported_v2_local());
    assert_eq!(mut_fmt.v2_layout(), Some((8, 3)));
    assert!(mut_fmt.has_ref_v2());
    assert!(!mut_fmt.has_raw_ptr_v2());
    assert!(!mut_fmt.is_option_payload_supported_v2());

    for refused in [
        shared_fmt,
        raw_const_fmt,
        raw_mut_fmt,
        nested_fmt,
        opt_mut_fmt,
        slice_fmt,
        arr_fmt,
        box_fmt,
        vec_fmt,
    ] {
        assert!(!refused.is_supported_v2_local(), "must refuse {refused:?}");
    }

    assert!(validate_constant(&fmt, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&mut_fmt, &ConstLit::ZeroSized).is_err());
}

#[test]
fn adt_enum_try_new_admits_uninhabited_and_overaligned_enums_and_rejects_malformed() {
    let u8_int = IntTy { width: IntWidth::I8, signed: false };
    let isize_ty = IntTy { width: IntWidth::Isize, signed: true };
    let u8_ty = Ty::Int(u8_int);
    let u16_ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });

    // 0-variant overaligned enum (`#[repr(align(16))] enum AlignEmpty {}`).
    let align_empty = AdtEnumTy::try_new(
        950,
        true,
        0,
        4,
        isize_ty,
        vec![],
        0,
        u8_int,
        (0, 0),
        AdtTagEncoding::Empty,
        vec![],
    )
    .unwrap();
    let align_empty_ty = Ty::AdtEnum(Box::new(align_empty));
    assert!(!align_empty_ty.is_inhabited_v2());
    assert_eq!(align_empty_ty.v2_layout(), Some((0, 4)));
    assert!(validate_constant(&align_empty_ty, &ConstLit::ZeroSized).is_err());

    // 1-variant uninhabited payload enum (`enum OnlyEmpty { A(u64, Empty) }`)
    // with oversized unlaid-out `u64` field at offset 0.
    let v_big_empty = Ty::Struct(
        StructTy::try_new_uninhabited_variant(
            951,
            0,
            0,
            vec![0, 0],
            vec![u64_ty.clone(), Ty::Never],
        )
        .unwrap(),
    );
    let only_empty = AdtEnumTy::try_new(
        952,
        true,
        0,
        0,
        isize_ty,
        vec![0],
        0,
        u8_int,
        (0, 0),
        AdtTagEncoding::Empty,
        vec![v_big_empty],
    )
    .unwrap();
    let only_empty_ty = Ty::AdtEnum(Box::new(only_empty));
    assert!(!only_empty_ty.is_inhabited_v2());

    // `StructTy::try_new_uninhabited_variant` refuses an inhabited field list.
    assert!(
        StructTy::try_new_uninhabited_variant(953, 4, 2, vec![0], vec![u8_ty.clone()]).is_err()
    );

    // `Empty` encoding refuses an inhabited variant.
    let v_inhab_zst = Ty::Struct(StructTy::try_new(954, 0, 0, vec![], vec![]).unwrap());
    assert!(
        AdtEnumTy::try_new(
            955,
            true,
            0,
            0,
            isize_ty,
            vec![0],
            0,
            u8_int,
            (0, 0),
            AdtTagEncoding::Empty,
            vec![v_inhab_zst.clone()],
        )
        .is_err()
    );

    // `Direct` encoding with an uninhabited middle variant carrying an
    // oversized field (`enum ThreeBig { A(u8), B(u64, Empty), C(u16) }`,
    // size 4, align 2, tag u8 at offset 0).
    let v_a = Ty::Struct(StructTy::try_new(961, 4, 1, vec![1], vec![u8_ty.clone()]).unwrap());
    let v_b = Ty::Struct(
        StructTy::try_new_uninhabited_variant(
            962,
            4,
            1,
            vec![0, 0],
            vec![u64_ty.clone(), Ty::Never],
        )
        .unwrap(),
    );
    let v_c = Ty::Struct(StructTy::try_new(963, 4, 1, vec![2], vec![u16_ty]).unwrap());
    let three_big = AdtEnumTy::try_new(
        960,
        true,
        4,
        1,
        isize_ty,
        vec![0, 1, 2],
        0,
        u8_int,
        (0, 2),
        AdtTagEncoding::Direct,
        vec![v_a, v_b, v_c],
    )
    .unwrap();
    assert!(Ty::AdtEnum(Box::new(three_big)).is_inhabited_v2());

    // `Single` encoding rejects an uninhabited selected variant and admits a
    // nested uninhabited `AdtEnum` (`only_empty_ty`) as the other variant.
    let v_uninhab_nested = Ty::Struct(
        StructTy::try_new_uninhabited_variant(965, 0, 0, vec![0], vec![only_empty_ty]).unwrap(),
    );
    assert!(
        AdtEnumTy::try_new(
            966,
            true,
            0,
            0,
            isize_ty,
            vec![0, 1],
            0,
            u8_int,
            (0, 0),
            AdtTagEncoding::Single,
            vec![v_inhab_zst.clone(), v_uninhab_nested.clone()],
        )
        .is_ok()
    );
    assert!(
        AdtEnumTy::try_new(
            967,
            true,
            0,
            0,
            isize_ty,
            vec![0, 1],
            0,
            u8_int,
            (1, 1),
            AdtTagEncoding::Single,
            vec![v_inhab_zst, v_uninhab_nested],
        )
        .is_err()
    );

    // `Niche` encoding rejects an uninhabited untagged variant.
    let v_niche_uninhab = Ty::Struct(
        StructTy::try_new_uninhabited_variant(971, 1, 0, vec![0], vec![Ty::Never]).unwrap(),
    );
    let v_niche_unit = Ty::Struct(StructTy::try_new(972, 1, 0, vec![], vec![]).unwrap());
    assert!(
        AdtEnumTy::try_new(
            970,
            true,
            1,
            0,
            isize_ty,
            vec![0, 1],
            0,
            u8_int,
            (0, 2),
            AdtTagEncoding::Niche { untagged: 0, first: 1, last: 1, start: 2 },
            vec![v_niche_uninhab, v_niche_unit],
        )
        .is_err()
    );

    // Overaligned fieldless enum (`#[repr(u8, align(4))] enum A4 { X, Y }`).
    let v_empty_4 = || Ty::Struct(StructTy::try_new(981, 4, 2, vec![], vec![]).unwrap());
    let over_a4 = AdtEnumTy::try_new(
        980,
        true,
        4,
        2,
        u8_int,
        vec![0, 1],
        0,
        u8_int,
        (0, 1),
        AdtTagEncoding::Direct,
        vec![v_empty_4(), v_empty_4()],
    )
    .unwrap();
    assert_eq!(Ty::AdtEnum(Box::new(over_a4)).v2_layout(), Some((4, 2)));

    // Alignment above `2^29` is rejected (matching `Nat.ble l.alignLog2 29`).
    assert!(
        AdtEnumTy::try_new(
            985,
            true,
            0,
            30,
            isize_ty,
            vec![],
            0,
            u8_int,
            (0, 0),
            AdtTagEncoding::Empty,
            vec![],
        )
        .is_err()
    );
}

#[test]
fn simd_ty_predicates_layout_and_fail_closed_matrix() {
    let f32_elem = SimdElemTy::Float { width: FloatWidth::F32 };
    let f64_elem = SimdElemTy::Float { width: FloatWidth::F64 };
    let i64_elem = SimdElemTy::Int(IntTy { width: IntWidth::I64, signed: true });
    let u16_elem = SimdElemTy::Int(IntTy { width: IntWidth::I16, signed: false });
    let u32_elem = SimdElemTy::Int(IntTy { width: IntWidth::I32, signed: false });
    let u8_elem = SimdElemTy::Int(IntTy { width: IntWidth::I8, signed: false });

    // All 10 `x86_64` `zerocopy --cfg feature="simd"` vector types plus
    // packed non-power-of-two `Simd<u32, 3>`.
    let admitted: &[(SimdElemTy, usize, u32, usize)] = &[
        (f32_elem, 4, 4, 16),
        (f64_elem, 2, 4, 16),
        (i64_elem, 2, 4, 16),
        (f32_elem, 8, 5, 32),
        (f64_elem, 4, 5, 32),
        (i64_elem, 4, 5, 32),
        (f32_elem, 16, 6, 64),
        (f64_elem, 8, 6, 64),
        (i64_elem, 8, 6, 64),
        (u16_elem, 32, 6, 64),
        (u32_elem, 3, 2, 12),
    ];
    for &(elem, lanes, align_log2, expected_size) in admitted {
        assert!(simd_admitted(elem, lanes, align_log2));
        let ty = Ty::Simd { elem, lanes, align_log2 };
        assert!(ty.is_sized());
        assert!(ty.is_retag_noop());
        assert!(ty.is_supported_v2_data());
        assert!(ty.is_sized_no_ref());
        assert!(ty.is_transmute_data_v2());
        assert!(ty.is_supported_v2_local());
        assert!(ty.is_inhabited_v2());
        assert!(ty.is_profile_v2());
        assert!(!ty.has_ref_v2());
        assert!(!ty.has_raw_ptr_v2());
        assert!(!ty.has_dyn_v2());
        assert!(!ty.needs_drop_v2());
        assert_eq!(ty.v2_layout(), Some((expected_size, align_log2)));
        let valid_bytes = vec![RodataByte::Init { byte: 0 }; expected_size];
        assert!(validate_constant(&ty, &ConstLit::RodataBytes { bytes: valid_bytes }).is_ok());
        assert!(validate_constant(&ty, &ConstLit::ZeroSized).is_err());
    }

    // Single-cause rejections: zero lanes, over-max lanes, trailing padding
    // (`12 % 16 != 0`), under-alignment, and over-alignment (`> 29`).
    let refused: &[(&str, SimdElemTy, usize, u32)] = &[
        ("zero_lanes", u32_elem, 0, 2),
        ("over_max_lanes", u8_elem, MAX_SIMD_LANES + 1, 0),
        ("trailing_padding_3x4_align16", u32_elem, 3, 4),
        ("under_aligned", u32_elem, 4, 1),
        ("over_aligned", u8_elem, 16, 30),
    ];
    for &(label, elem, lanes, align_log2) in refused {
        assert!(!simd_admitted(elem, lanes, align_log2), "must reject {label}");
        let ty = Ty::Simd { elem, lanes, align_log2 };
        assert_eq!(ty.v2_layout(), None, "must lack layout for {label}");
        assert!(!ty.is_supported_v2_data(), "data must reject {label}");
        assert!(!ty.is_supported_v2_local(), "local must reject {label}");
        assert!(!ty.is_transmute_data_v2(), "transmute must reject {label}");
    }
}
