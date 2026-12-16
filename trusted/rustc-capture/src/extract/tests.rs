// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use rustc_abi::Size;
use rustc_ast::Mutability;
use rustc_middle::mir;
use rustc_middle::mir::interpret::{AllocRange, Allocation};

use crate::ir::{self, ConstLit, IntTy, IntWidth};
use crate::mir_shared::read_rodata_scalar_from_alloc;

use super::calls::*;
use super::drops::*;
use super::rvalues::*;

#[test]
fn use_retag_is_admitted_only_for_retag_noop_types() {
    let u64_ty = ir::Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    assert!(ir::check_use_retag(&u64_ty, false).is_ok());
    assert!(ir::check_use_retag(&u64_ty, true).is_ok());
    assert!(ir::check_use_retag(&ir::Ty::Bool, true).is_ok());
    assert!(ir::check_use_retag(&ir::Ty::Unit, true).is_ok());
    let ety = ir::EnumTy::try_new(
        1,
        IntTy {
            width: IntWidth::Isize,
            signed: true,
        },
        ir::EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: false,
        }),
        vec![0, 1],
    )
    .unwrap();
    assert!(ir::check_use_retag(&ir::Ty::Enum(ety), true).is_ok());
}

#[test]
fn unsupported_statement_default_deny_fails_closed() {
    let err = reject_unsupported_statement(&mir::StatementKind::ConstEvalCounter)
        .expect_err("ConstEvalCounter must fail closed");
    assert!(err.contains("unsupported statement"), "{err}");
}

#[test]
fn enum_ty_constructor_enforces_discriminant_and_tag_invariants() {
    let isize_discr = IntTy {
        width: IntWidth::Isize,
        signed: true,
    };
    assert!(ir::EnumTy::try_new(1, isize_discr, ir::EnumTagRepr::ZeroSized, vec![0]).is_ok());
    assert!(ir::EnumTy::try_new(1, isize_discr, ir::EnumTagRepr::ZeroSized, vec![]).is_err());
    assert!(
        ir::EnumTy::try_new(1, isize_discr, ir::EnumTagRepr::ZeroSized, vec![0, 1]).is_err()
    );
    let i8_signed = ir::EnumTagRepr::Scalar(IntTy {
        width: IntWidth::I8,
        signed: true,
    });
    let u8_unsigned = ir::EnumTagRepr::Scalar(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    assert!(
        ir::EnumTy::try_new(2, isize_discr, i8_signed, vec![u128::from(u64::MAX), 0, 1])
            .is_ok()
    );
    assert!(ir::EnumTy::try_new(2, isize_discr, i8_signed, vec![7, 7]).is_err());
    assert!(
        ir::EnumTy::try_new(
            2,
            isize_discr,
            u8_unsigned,
            vec![u128::from(u64::MAX), 0, 1]
        )
        .is_err()
    );
    assert!(
        ir::EnumTy::try_new(
            3,
            IntTy {
                width: IntWidth::I8,
                signed: false,
            },
            u8_unsigned,
            vec![256]
        )
        .is_err()
    );
}

#[test]
fn body_and_program_constructors_enforce_static_admission_and_unique_identities() {
    let block = ir::Block {
        statements: vec![],
        terminator: ir::Terminator::Ret,
        cleanup: false,
    };
    assert!(
        ir::Body::try_new(
            0,
            false,
            vec![ir::Ty::Unit],
            vec![],
            "rust-path-v1::empty".into(),
        )
        .is_err()
    );
    assert!(
        ir::Body::try_new(
            1,
            false,
            vec![ir::Ty::Unit],
            vec![block.clone()],
            "rust-path-v1::bad_args".into(),
        )
        .is_err()
    );
    assert!(
        ir::Body::try_new(
            0,
            false,
            vec![ir::Ty::Unit],
            vec![ir::Block {
                statements: vec![ir::Statement::StorageLive { local: 3 }],
                terminator: ir::Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::oob_storage".into(),
        )
        .is_err()
    );

    let valid = ir::Body::try_new(
        0,
        false,
        vec![ir::Ty::Unit],
        vec![block],
        "rust-path-v1::entry".into(),
    )
    .unwrap();
    assert!(ir::Program::try_new(ir::Scope::Crate { excluded_traits: BTreeSet::new() }, vec![]).is_err());
    assert!(
        ir::Program::try_new(
            ir::Scope::SelectedUnit {
                roots: std::collections::BTreeSet::new(),
                instantiations: std::collections::BTreeSet::new(),
            },
            vec![valid.clone()],
        )
        .is_err()
    );
    let duplicate =
        ir::Program::try_new(ir::Scope::Crate { excluded_traits: BTreeSet::new() }, vec![valid.clone(), valid]).unwrap_err();
    assert!(duplicate.contains("ambiguous captured function identity"));
}

#[test]
fn body_constructor_rejects_storage_dead_return_place_and_invalid_constants() {
    let u8_ty = ir::Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let storage_dead_ret = ir::Body::try_new(
        0,
        false,
        vec![u8_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::StorageDead { local: 0 }],
            terminator: ir::Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::dead_ret".into(),
    )
    .unwrap_err();
    assert!(storage_dead_ret.contains("StorageDead on return place _0"));

    let u8_overflow = ir::Body::try_new(
        0,
        false,
        vec![u8_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: u8_ty.clone(),
                        lit: ConstLit::Scalar { bits: 300 },
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::u8_overflow".into(),
    )
    .unwrap_err();
    assert!(u8_overflow.contains("exceeds 8-bit width"));

    let signed_enum = ir::EnumTy::try_new(
        7,
        IntTy {
            width: IntWidth::Isize,
            signed: true,
        },
        ir::EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: true,
        }),
        vec![u128::from(u64::MAX), 0, 1],
    )
    .unwrap();
    let enum_ty = ir::Ty::Enum(signed_enum);
    let enum_tag_overflow = ir::Body::try_new(
        0,
        false,
        vec![enum_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: enum_ty.clone(),
                        lit: ConstLit::Scalar { bits: 256 },
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::enum_overflow".into(),
    )
    .unwrap_err();
    assert!(enum_tag_overflow.contains("exceeds 8-bit tag width"));

    let enum_bad_variant = ir::Body::try_new(
        0,
        false,
        vec![enum_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: enum_ty.clone(),
                        lit: ConstLit::Scalar { bits: 5 },
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::enum_bad_variant".into(),
    )
    .unwrap_err();
    assert!(enum_bad_variant.contains("does not match any declared variant"));

    let valid_neg = ir::Body::try_new(
        0,
        false,
        vec![enum_ty.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: enum_ty,
                        lit: ConstLit::Scalar { bits: 0xff },
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::enum_neg_tag".into(),
    )
    .unwrap();
    let zst_enum = ir::Ty::Enum(
        ir::EnumTy::try_new(
            8,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            ir::EnumTagRepr::ZeroSized,
            vec![42],
        )
        .unwrap(),
    );
    let valid_zst = ir::Body::try_new(
        0,
        false,
        vec![zst_enum.clone()],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: zst_enum,
                        lit: ConstLit::ZeroSized,
                    },
                    with_retag: false,
                },
            }],
            terminator: ir::Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::enum_zst".into(),
    )
    .unwrap();
    let prog = ir::Program::try_new(
        ir::Scope::SelectedUnit {
            roots: std::collections::BTreeSet::from(["enum_neg_tag".into(), "enum_zst".into()]),
            instantiations: std::collections::BTreeSet::new(),
        },
        vec![valid_neg, valid_zst],
    )
    .unwrap();
    let rendered = crate::lean::render(&prog);
    assert!(
        rendered.contains("ConstLit.scalar (BitVec.ofNat 128 255)"),
        "{rendered}"
    );
    assert!(rendered.contains("ConstLit.zeroSized"), "{rendered}");

    let non_enum_discr = ir::Body::try_new(
        1,
        false,
        vec![u8_ty.clone(), u8_ty],
        vec![ir::Block {
            statements: vec![ir::Statement::Assign {
                local: 0,
                value: ir::Rvalue::Discriminant {
                    place: ir::Place {
                        local: 1,
                        projection: vec![],
                    },
                },
            }],
            terminator: ir::Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::non_enum_discr".into(),
    )
    .unwrap_err();
    assert!(non_enum_discr.contains("requires an enum, Ordering, or Option place"));
}

#[test]
fn operator_and_cast_extractors_admit_modeled_variants_and_refuse_others() {
    assert_eq!(un_op(mir::UnOp::Not).unwrap(), ir::UnOp::Not);
    assert_eq!(un_op(mir::UnOp::Neg).unwrap(), ir::UnOp::Neg);
    assert_eq!(un_op(mir::UnOp::PtrMetadata).unwrap(), ir::UnOp::PtrMetadata);

    assert_eq!(
        cast_kind(mir::CastKind::IntToInt).unwrap(),
        ir::CastKind::IntToInt
    );
    assert_eq!(
        cast_kind(mir::CastKind::PtrToPtr).unwrap(),
        ir::CastKind::PtrToPtr
    );
    assert_eq!(
        cast_kind(mir::CastKind::PointerWithExposedProvenance).unwrap(),
        ir::CastKind::IntToPtr
    );
    assert_eq!(cast_kind(mir::CastKind::PointerExposeProvenance).unwrap(), ir::CastKind::PtrToInt);
    assert_eq!(cast_kind(mir::CastKind::Transmute).unwrap(), ir::CastKind::Transmute);
    for refused_cast in [
        mir::CastKind::FloatToInt,
        mir::CastKind::FloatToFloat,
        mir::CastKind::IntToFloat,
        mir::CastKind::FnPtrToPtr,
        mir::CastKind::Subtype,
    ] {
        let err = cast_kind(refused_cast).unwrap_err();
        assert!(err.contains("unsupported cast kind"), "{err}");
    }
    // `CleanupPostBorrowck` rewrites `MutToConstPointer` and
    // `ArrayToPointer` to `PtrToPtr` before `Runtime(PostCleanup)`, so
    // capture refuses every `PointerCoercion` except `Unsize`.
    use rustc_middle::ty::adjustment::PointerCoercion;
    assert_eq!(
        cast_kind(mir::CastKind::PointerCoercion(
            PointerCoercion::Unsize,
            mir::CoercionSource::Implicit,
        ))
        .unwrap(),
        ir::CastKind::Unsize
    );
    assert_eq!(
        cast_kind(mir::CastKind::PointerCoercion(
            PointerCoercion::UnsafeFnPointer,
            mir::CoercionSource::Implicit,
        ))
        .unwrap(),
        ir::CastKind::UnsafeFnPointer
    );
    for coercion in [
        PointerCoercion::MutToConstPointer,
        PointerCoercion::ArrayToPointer,
    ] {
        let err = cast_kind(mir::CastKind::PointerCoercion(
            coercion,
            mir::CoercionSource::Implicit,
        ))
        .unwrap_err();
        assert!(err.contains("unsupported cast kind"), "{err}");
    }

    assert_eq!(
        unwind_action(mir::UnwindAction::Continue, "call", UnwindMode::RefuseCleanup).unwrap(),
        ir::UnwindAction::Continue
    );
    assert_eq!(
        unwind_action(mir::UnwindAction::Unreachable, "call", UnwindMode::RefuseCleanup).unwrap(),
        ir::UnwindAction::Unreachable
    );
    for (reason, expected) in [
        (
            mir::UnwindTerminateReason::Abi,
            ir::UnwindAction::Terminate { reason: ir::UnwindTerminateReason::Abi },
        ),
        (
            mir::UnwindTerminateReason::InCleanup,
            ir::UnwindAction::Terminate { reason: ir::UnwindTerminateReason::InCleanup },
        ),
    ] {
        assert_eq!(
            unwind_action(
                mir::UnwindAction::Terminate(reason),
                "assert",
                UnwindMode::RefuseCleanup,
            )
            .unwrap(),
            expected
        );
    }
    let err = unwind_action(
        mir::UnwindAction::Cleanup(mir::START_BLOCK),
        "assert",
        UnwindMode::RefuseCleanup,
    )
    .unwrap_err();
    assert!(err.contains("cleanup unwinds on assert are unsupported"), "{err}");

    // Under `-Cpanic=abort` Rust-ABI dead cleanup erasure
    // (`UnwindMode::EraseDeadCleanup`), `Cleanup(target)` lowers to
    // `Unreachable` iff `target` is a validated erased cleanup block;
    // under `-Cpanic=unwind` (`UnwindMode::LiveCleanup`), it lowers to
    // `UnwindAction::Cleanup { block }`; non-cleanup or out-of-bounds
    // targets stay refused in both modes.
    let cleanup_mask = [false, true];
    let bb1 = mir::BasicBlock::from_u32(1);
    let bb2 = mir::BasicBlock::from_u32(2);
    assert_eq!(
        unwind_action(
            mir::UnwindAction::Cleanup(bb1),
            "call",
            UnwindMode::EraseDeadCleanup(&cleanup_mask),
        )
        .unwrap(),
        ir::UnwindAction::Unreachable
    );
    assert_eq!(
        unwind_action(
            mir::UnwindAction::Cleanup(bb1),
            "call",
            UnwindMode::LiveCleanup(&cleanup_mask),
        )
        .unwrap(),
        ir::UnwindAction::Cleanup { block: 1 }
    );
    for mode in [
        UnwindMode::EraseDeadCleanup(&cleanup_mask),
        UnwindMode::LiveCleanup(&cleanup_mask),
    ] {
        let err_non_cleanup = unwind_action(
            mir::UnwindAction::Cleanup(mir::START_BLOCK),
            "call",
            mode,
        )
        .unwrap_err();
        assert!(
            err_non_cleanup.contains("cleanup unwinds on call are unsupported"),
            "{err_non_cleanup}"
        );
        let err_oob = unwind_action(mir::UnwindAction::Cleanup(bb2), "drop", mode).unwrap_err();
        assert!(
            err_oob.contains("cleanup unwinds on drop are unsupported"),
            "{err_oob}"
        );
    }

    for (mir_op, expected) in [
        (mir::BinOp::Shl, ir::BinOp::Shl),
        (mir::BinOp::ShlUnchecked, ir::BinOp::ShlUnchecked),
        (mir::BinOp::Shr, ir::BinOp::Shr),
        (mir::BinOp::ShrUnchecked, ir::BinOp::ShrUnchecked),
        (mir::BinOp::AddUnchecked, ir::BinOp::AddUnchecked),
        (mir::BinOp::SubUnchecked, ir::BinOp::SubUnchecked),
        (mir::BinOp::MulUnchecked, ir::BinOp::MulUnchecked),
        (mir::BinOp::Div, ir::BinOp::Div),
        (mir::BinOp::Rem, ir::BinOp::Rem),
        (mir::BinOp::AddWithOverflow, ir::BinOp::AddWithOverflow),
        (mir::BinOp::SubWithOverflow, ir::BinOp::SubWithOverflow),
        (mir::BinOp::MulWithOverflow, ir::BinOp::MulWithOverflow),
        (mir::BinOp::Cmp, ir::BinOp::Cmp),
        (mir::BinOp::Offset, ir::BinOp::Offset),
    ] {
        assert_eq!(bin_op(mir_op).unwrap(), expected);
    }
    // Pin every method-to-kind entry and the operator each kind's pinned
    // body must apply (`Trusted.MirSemantics.sysrootNumBinOp`).
    for (method, kind, op) in [
        ("unchecked_add", ir::SysrootNumKind::UncheckedAdd, mir::BinOp::AddUnchecked),
        ("unchecked_sub", ir::SysrootNumKind::UncheckedSub, mir::BinOp::SubUnchecked),
        ("unchecked_mul", ir::SysrootNumKind::UncheckedMul, mir::BinOp::MulUnchecked),
        ("wrapping_add", ir::SysrootNumKind::WrappingAdd, mir::BinOp::Add),
        ("wrapping_sub", ir::SysrootNumKind::WrappingSub, mir::BinOp::Sub),
        ("wrapping_mul", ir::SysrootNumKind::WrappingMul, mir::BinOp::Mul),
    ] {
        let path = format!("core::num::<impl u16>::{method}");
        let (ity, parsed) = parse_sysroot_num_path(&path).unwrap();
        assert_eq!(parsed, kind, "{method}");
        assert_eq!(ity, IntTy { width: IntWidth::I16, signed: false });
        assert_eq!(sysroot_kind_mir_op(kind), op, "{method}");
    }
    assert!(parse_sysroot_num_path("core::num::<impl u16>::saturating_add").is_none());
    assert!(parse_sysroot_num_path("core::num::<impl f32>::unchecked_add").is_none());
}

#[test]
fn call_source_use_fails_closed_while_other_call_sources_pass_guard() {
    let err = check_call_source(mir::CallSource::Use).unwrap_err();
    assert!(err.contains("CallSource::Use"), "{err}");
    assert!(err.contains("optimize_use_clone"), "{err}");

    for other in [
        mir::CallSource::Normal,
        mir::CallSource::OverloadedOperator,
        mir::CallSource::MatchCmp,
        mir::CallSource::Misc,
    ] {
        assert!(check_call_source(other).is_ok(), "{other:?}");
    }
}

#[test]
fn rodata_global_alloc_reader_enforces_immutability_init_bounds_endian_and_no_provenance() {
    use rustc_abi::{AddressSpace, Align, TargetDataLayout};
    use rustc_middle::mir::interpret::{AllocId, CtfeProvenance, Pointer, Scalar};
    use std::num::NonZero;

    let le_dl = TargetDataLayout::parse_from_llvm_datalayout_string(
        "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
        AddressSpace::ZERO,
    )
    .ok()
    .expect("valid little-endian data layout");
    let be_dl = TargetDataLayout::parse_from_llvm_datalayout_string(
        "E-m:e-p:64:64-i64:64-i128:128-n32:64-S128",
        AddressSpace::ZERO,
    )
    .ok()
    .expect("valid big-endian data layout");

    // 1. Valid immutable `.rodata` scalar at non-zero offset (little-endian).
    let bytes = [
        0xaa, 0xbb, 0x01, 0x00, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
    ];
    let ro_alloc: Allocation<CtfeProvenance> =
        Allocation::from_bytes(bytes.as_slice(), Align::EIGHT, Mutability::Not, ());
    assert_eq!(
        read_rodata_scalar_from_alloc(&le_dl, &ro_alloc, Size::from_bytes(3), 64).unwrap(),
        0x0807_0605_0403_0200
    );
    assert_eq!(
        read_rodata_scalar_from_alloc(&le_dl, &ro_alloc, Size::from_bytes(2), 8).unwrap(),
        1
    );

    // 2. Reject big-endian layouts, mutable allocations, and out-of-bounds
    // ranges.
    let be_err =
        read_rodata_scalar_from_alloc(&be_dl, &ro_alloc, Size::ZERO, 8).unwrap_err();
    assert!(be_err.contains("non-little-endian"), "{be_err}");

    let mut_alloc: Allocation<CtfeProvenance> =
        Allocation::from_bytes(bytes.as_slice(), Align::EIGHT, Mutability::Mut, ());
    let mut_err =
        read_rodata_scalar_from_alloc(&le_dl, &mut_alloc, Size::ZERO, 64).unwrap_err();
    assert!(mut_err.contains("mutable global allocations"), "{mut_err}");

    let oob_err =
        read_rodata_scalar_from_alloc(&le_dl, &ro_alloc, Size::from_bytes(8), 64).unwrap_err();
    assert!(oob_err.contains("exceeds allocation size"), "{oob_err}");

    // 3. Reject uninitialized bytes inside range.
    let mut uninit_alloc: Allocation<CtfeProvenance> = Allocation::from_bytes(
        [1u8, 2, 3, 4, 5, 6, 7, 8].as_slice(),
        Align::EIGHT,
        Mutability::Mut,
        (),
    );
    uninit_alloc.write_uninit(
        &le_dl,
        AllocRange {
            start: Size::from_bytes(2),
            size: Size::from_bytes(1),
        },
    );
    uninit_alloc.mutability = Mutability::Not;
    let uninit_err =
        read_rodata_scalar_from_alloc(&le_dl, &uninit_alloc, Size::ZERO, 64).unwrap_err();
    assert!(uninit_err.contains("unreadable global allocation"), "{uninit_err}");

    // 4. Reject pointer provenance inside the read range.
    let mut prov_alloc: Allocation<CtfeProvenance> =
        Allocation::from_bytes([0u8; 8].as_slice(), Align::EIGHT, Mutability::Mut, ());
    let ptr = Pointer::new(
        CtfeProvenance::from(AllocId(NonZero::new(7).unwrap())),
        Size::from_bytes(16),
    );
    prov_alloc
        .write_scalar(
            &le_dl,
            AllocRange {
                start: Size::ZERO,
                size: Size::from_bytes(8),
            },
            Scalar::from_pointer(ptr, &le_dl),
        )
        .unwrap();
    prov_alloc.mutability = Mutability::Not;
    let prov_err =
        read_rodata_scalar_from_alloc(&le_dl, &prov_alloc, Size::ZERO, 64).unwrap_err();
    assert!(prov_err.contains("provenance-bearing"), "{prov_err}");
}

#[test]
fn validate_dead_cleanup_blocks_enforces_unreachable_normal_edges() {
    use rustc_index::IndexVec;
    use rustc_span::DUMMY_SP;

    let make_block = |is_cleanup: bool, kind: mir::TerminatorKind<'static>| {
        mir::BasicBlockData::new(
            Some(mir::Terminator {
                source_info: mir::SourceInfo::outermost(DUMMY_SP),
                kind,
            }),
            is_cleanup,
        )
    };

    let bb0 = mir::START_BLOCK;
    let bb1 = mir::BasicBlock::from_u32(1);
    let bb2 = mir::BasicBlock::from_u32(2);
    let bb3 = mir::BasicBlock::from_u32(3);

    // 1. Valid body: bb0 returns, bb1 is a non-cleanup block branching to bb0,
    // and bb2 is a dead cleanup block unreachable from normal edges.
    let mut valid = IndexVec::new();
    valid.push(make_block(false, mir::TerminatorKind::Return));
    valid.push(make_block(false, mir::TerminatorKind::Goto { target: bb0 }));
    valid.push(make_block(true, mir::TerminatorKind::UnwindResume));
    assert_eq!(validate_dead_cleanup_blocks(&valid).unwrap(), vec![false, false, true]);

    // 2. Valid body with Drop unwind into cleanup bb2 and cleanup-to-cleanup
    // edge bb2 -> bb3.
    let mut valid_unwind = IndexVec::new();
    valid_unwind.push(make_block(
        false,
        mir::TerminatorKind::Drop {
            place: mir::Place::from(mir::RETURN_PLACE),
            target: bb1,
            unwind: mir::UnwindAction::Cleanup(bb2),
            replace: false,
            drop: None,
            async_fut: None,
        },
    ));
    valid_unwind.push(make_block(false, mir::TerminatorKind::Return));
    valid_unwind.push(make_block(true, mir::TerminatorKind::Goto { target: bb3 }));
    valid_unwind.push(make_block(true, mir::TerminatorKind::UnwindResume));
    assert_eq!(
        validate_dead_cleanup_blocks(&valid_unwind).unwrap(),
        vec![false, false, true, true]
    );

    // 3. Refuse cleanup entry block bb0.
    let mut cleanup_entry = IndexVec::new();
    cleanup_entry.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&cleanup_entry).unwrap_err();
    assert!(err.contains("cleanup entry block bb0 is unsupported"), "{err}");

    // 4. Refuse normal Goto edge from non-cleanup bb0 to cleanup bb1.
    let mut goto_cleanup = IndexVec::new();
    goto_cleanup.push(make_block(false, mir::TerminatorKind::Goto { target: bb1 }));
    goto_cleanup.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&goto_cleanup).unwrap_err();
    assert!(
        err.contains("normal control-flow edge from bb0 to cleanup block bb1 is unsupported"),
        "{err}"
    );

    // 5. Refuse SwitchInt targeting a cleanup block.
    let mut switch_cleanup = IndexVec::new();
    switch_cleanup.push(make_block(
        false,
        mir::TerminatorKind::SwitchInt {
            discr: mir::Operand::Copy(mir::Place::from(mir::RETURN_PLACE)),
            targets: mir::SwitchTargets::new([(0, bb1)].into_iter(), bb2),
        },
    ));
    switch_cleanup.push(make_block(false, mir::TerminatorKind::Return));
    switch_cleanup.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&switch_cleanup).unwrap_err();
    assert!(
        err.contains("normal control-flow edge from bb0 to cleanup block bb2 is unsupported"),
        "{err}"
    );

    // 6. Refuse Drop normal target or coroutine drop target entering cleanup.
    let mut drop_cleanup = IndexVec::new();
    drop_cleanup.push(make_block(
        false,
        mir::TerminatorKind::Drop {
            place: mir::Place::from(mir::RETURN_PLACE),
            target: bb1,
            unwind: mir::UnwindAction::Unreachable,
            replace: false,
            drop: Some(bb2),
            async_fut: None,
        },
    ));
    drop_cleanup.push(make_block(false, mir::TerminatorKind::Return));
    drop_cleanup.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&drop_cleanup).unwrap_err();
    assert!(
        err.contains("normal control-flow edge from bb0 to cleanup block bb2 is unsupported"),
        "{err}"
    );
}

#[test]
fn lower_validated_drop_terminator_preserves_needs_drop_and_elides_noop() {
    let target = mir::BasicBlock::from_u32(3);
    let place = ir::Place {
        local: 1,
        projection: Vec::new(),
    };
    assert_eq!(
        lower_validated_drop_terminator(
            false,
            place.clone(),
            target,
            ir::UnwindAction::Unreachable,
        ),
        ir::Terminator::Goto { block: 3 }
    );
    assert_eq!(
        lower_validated_drop_terminator(
            true,
            place.clone(),
            target,
            ir::UnwindAction::Unreachable,
        ),
        ir::Terminator::Drop {
            place,
            target: 3,
            unwind: ir::UnwindAction::Unreachable,
        }
    );
}

#[test]
fn noop_statements_runtime_checks_and_false_edges_extract_cleanly() {
    use std::{path::PathBuf, sync::Mutex};

    use rustc_abi::VariantIdx;
    use rustc_index::IndexVec;
    use rustc_middle::ty::{self, TyCtxt, TypingEnv};
    use rustc_span::DUMMY_SP;

    use super::RawTerminator;
    use super::closures::ClosureTemps;
    use super::places::mir_terminator_mentions_local;

    static EXTRACT_TEST_COMPILER_LOCK: Mutex<()> = Mutex::new(());

    fn test_explicit_sysroot() -> PathBuf {
        for key in ["ANNEAL_SYSROOT", "ANNEAL_TEST_RUST_SYSROOT", "ANNEAL_RUST_SYSROOT"] {
            if let Some(dir) = std::env::var_os(key).filter(|v| !v.is_empty()) {
                return PathBuf::from(dir);
            }
        }
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let out = std::process::Command::new(rustc)
            .args(["--print", "sysroot"])
            .output()
            .expect("query rustc --print sysroot");
        assert!(
            out.status.success(),
            "rustc --print sysroot failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        PathBuf::from(String::from_utf8(out.stdout).expect("utf-8 sysroot").trim())
    }

    fn run_unit_tcx(
        name: &str,
        configure: impl FnOnce(&mut rustc_session::config::Options),
        f: impl FnOnce(TyCtxt<'_>) + Send,
    ) {
        let _guard = EXTRACT_TEST_COMPILER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        static USING_INTERNAL_FEATURES: std::sync::atomic::AtomicBool =
            std::sync::atomic::AtomicBool::new(false);
        let sysroot = test_explicit_sysroot();
        let mut opts = rustc_session::config::Options::default();
        opts.sysroot.explicit = Some(sysroot.clone());
        opts.sysroot.default = sysroot;
        configure(&mut opts);
        let config = rustc_interface::Config {
            opts,
            crate_cfg: Vec::new(),
            crate_check_cfg: Vec::new(),
            input: rustc_session::config::Input::Str {
                name: rustc_span::FileName::Custom(name.into()),
                input: "pub fn helper(x: u8) -> u8 { x }".to_owned(),
            },
            output_dir: None,
            output_file: None,
            ice_file: None,
            file_loader: None,
            lint_caps: Default::default(),
            psess_created: None,
            track_state: None,
            register_lints: None,
            override_queries: None,
            extra_symbols: Vec::new(),
            make_codegen_backend: None,
            using_internal_features: &USING_INTERNAL_FEATURES,
        };
        rustc_interface::run_compiler(config, |compiler| {
            let krate = rustc_interface::passes::parse(&compiler.sess);
            rustc_interface::passes::create_and_enter_global_ctxt(compiler, krate, f);
        });
    }

    // 1. All runtime-check flags disabled (`false`).
    run_unit_tcx(
        "extract_noop_rt_checks_off",
        |opts| {
            opts.debug_assertions = false;
            opts.cg.overflow_checks = Some(false);
            opts.unstable_opts.ub_checks = Some(false);
            opts.unstable_opts.contract_checks = Some(false);
        },
        |tcx| {
            let helper = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == "helper")
                .expect("find helper");
            let mir_body = tcx.mir_drops_elaborated_and_const_checked(helper).borrow();
            let typing_env = TypingEnv::fully_monomorphized();
            let ret_place = mir::Place::from(mir::RETURN_PLACE);

            // All five runtime-no-op StatementKind variants lower to Nop.
            let noop_stmts = [
                mir::StatementKind::FakeRead(Box::new((
                    mir::FakeReadCause::ForLet(None),
                    ret_place,
                ))),
                mir::StatementKind::AscribeUserType(
                    Box::new((
                        ret_place,
                        mir::UserTypeProjection {
                            base: ty::UserTypeAnnotationIndex::from_u32(0),
                            projs: Vec::new(),
                        },
                    )),
                    ty::Variance::Invariant,
                ),
                mir::StatementKind::Coverage(mir::coverage::CoverageKind::SpanMarker),
                mir::StatementKind::ConstEvalCounter,
                mir::StatementKind::BackwardIncompatibleDropHint {
                    place: Box::new(ret_place),
                    reason: mir::BackwardIncompatibleDropReason::Edition2024,
                },
            ];
            for stmt_kind in &noop_stmts {
                assert_eq!(
                    statement(tcx, typing_env, &mir_body.local_decls, stmt_kind).unwrap(),
                    ir::Statement::Nop,
                    "expected Nop for {stmt_kind:?}"
                );
            }

            // SetDiscriminant lowers to Statement::SetDiscriminant and
            // Intrinsic(Assume) lowers to Statement::IntrinsicAssume.
            let set_discr = mir::StatementKind::SetDiscriminant {
                place: Box::new(ret_place),
                variant_index: VariantIdx::from_u32(0),
            };
            assert_eq!(
                statement(tcx, typing_env, &mir_body.local_decls, &set_discr).unwrap(),
                ir::Statement::SetDiscriminant {
                    place: ir::Place {
                        local: ret_place.local.as_u32(),
                        projection: vec![],
                    },
                    variant_idx: 0,
                },
            );
            let assume_stmt = mir::StatementKind::Intrinsic(Box::new(
                mir::NonDivergingIntrinsic::Assume(mir::Operand::Copy(ret_place)),
            ));
            assert_eq!(
                statement(tcx, typing_env, &mir_body.local_decls, &assume_stmt).unwrap(),
                ir::Statement::IntrinsicAssume {
                    cond: ir::Operand::Copy {
                        local: ret_place.local.as_u32(),
                    },
                },
            );

            // RuntimeChecks operands lower to constant bool `false` (bits = 0).
            for check in [
                mir::RuntimeChecks::UbChecks,
                mir::RuntimeChecks::ContractChecks,
                mir::RuntimeChecks::OverflowChecks,
            ] {
                assert_eq!(
                    operand(tcx, typing_env, &mir::Operand::RuntimeChecks(check)).unwrap(),
                    ir::Operand::Constant {
                        ty: ir::Ty::Bool,
                        lit: ConstLit::Scalar { bits: 0 },
                    },
                    "expected false for {check:?}"
                );
            }

            // FalseEdge and FalseUnwind lower unconditionally to
            // Goto(real_target), while TailCall remains refused fail-closed.
            let bb1 = mir::BasicBlock::from_u32(1);
            let bb2 = mir::BasicBlock::from_u32(2);
            let mut instances = Vec::new();
            let mut fn_ptr_refs = Vec::new();
            let mut closure_temps =
                ClosureTemps::new(mir_body.local_decls.len(), mir_body.basic_blocks.len());
            let false_edge = mir::TerminatorKind::FalseEdge {
                real_target: bb2,
                imaginary_target: bb1,
            };
            assert!(!mir_terminator_mentions_local(&false_edge, 0));
            let res = terminator(
                tcx,
                typing_env,
                &mir_body,
                mir::START_BLOCK,
                false,
                &false_edge,
                &mut instances,
                &mut fn_ptr_refs,
                UnwindMode::RefuseCleanup,
                &mut closure_temps,
            )
            .unwrap();
            assert!(
                matches!(res, RawTerminator::Resolved(ir::Terminator::Goto { block: 2 })),
                "unexpected FalseEdge lowering: {res:?}"
            );

            for unwind in [
                mir::UnwindAction::Continue,
                mir::UnwindAction::Unreachable,
                mir::UnwindAction::Cleanup(bb1),
            ] {
                let false_unwind = mir::TerminatorKind::FalseUnwind {
                    real_target: bb2,
                    unwind,
                };
                assert!(!mir_terminator_mentions_local(&false_unwind, 0));
                let res = terminator(
                    tcx,
                    typing_env,
                    &mir_body,
                    mir::START_BLOCK,
                    false,
                    &false_unwind,
                    &mut instances,
                    &mut fn_ptr_refs,
                    UnwindMode::RefuseCleanup,
                    &mut closure_temps,
                )
                .unwrap();
                assert!(
                    matches!(res, RawTerminator::Resolved(ir::Terminator::Goto { block: 2 })),
                    "unexpected FalseUnwind({unwind:?}) lowering: {res:?}"
                );
            }

            let tail_call = mir::TerminatorKind::TailCall {
                func: mir::Operand::Copy(ret_place),
                args: Vec::new().into_boxed_slice(),
                fn_span: DUMMY_SP,
            };
            let err = terminator(
                tcx,
                typing_env,
                &mir_body,
                mir::START_BLOCK,
                false,
                &tail_call,
                &mut instances,
                &mut fn_ptr_refs,
                UnwindMode::RefuseCleanup,
                &mut closure_temps,
            )
            .unwrap_err();
            assert!(err.contains("unsupported terminator"), "{err}");
        },
    );

    // 2. All runtime-check flags enabled (`true`) lower to bool `true`
    //    (bits = 1).
    run_unit_tcx(
        "extract_rt_checks_on",
        |opts| {
            opts.debug_assertions = false;
            opts.cg.overflow_checks = Some(true);
            opts.unstable_opts.ub_checks = Some(true);
            opts.unstable_opts.contract_checks = Some(true);
        },
        |tcx| {
            let typing_env = TypingEnv::fully_monomorphized();
            for check in [
                mir::RuntimeChecks::UbChecks,
                mir::RuntimeChecks::ContractChecks,
                mir::RuntimeChecks::OverflowChecks,
            ] {
                assert_eq!(
                    operand(tcx, typing_env, &mir::Operand::RuntimeChecks(check)).unwrap(),
                    ir::Operand::Constant {
                        ty: ir::Ty::Bool,
                        lit: ConstLit::Scalar { bits: 1 },
                    },
                    "expected true for {check:?}"
                );
            }
        },
    );

    // 3. `validate_dead_cleanup_blocks` accepts FalseEdge/FalseUnwind targeting
    // non-cleanup blocks and rejects FalseEdge/FalseUnwind entering cleanup.
    let make_block = |is_cleanup: bool, kind: mir::TerminatorKind<'static>| {
        mir::BasicBlockData::new(
            Some(mir::Terminator {
                source_info: mir::SourceInfo::outermost(DUMMY_SP),
                kind,
            }),
            is_cleanup,
        )
    };
    let bb1 = mir::BasicBlock::from_u32(1);
    let bb2 = mir::BasicBlock::from_u32(2);
    let mut ok_blocks = IndexVec::new();
    ok_blocks.push(make_block(
        false,
        mir::TerminatorKind::FalseEdge {
            real_target: bb1,
            imaginary_target: bb1,
        },
    ));
    ok_blocks.push(make_block(
        false,
        mir::TerminatorKind::FalseUnwind {
            real_target: bb1,
            unwind: mir::UnwindAction::Cleanup(bb2),
        },
    ));
    ok_blocks.push(make_block(true, mir::TerminatorKind::UnwindResume));
    assert_eq!(validate_dead_cleanup_blocks(&ok_blocks).unwrap(), vec![false, false, true]);

    let mut bad_blocks = IndexVec::new();
    bad_blocks.push(make_block(
        false,
        mir::TerminatorKind::FalseUnwind {
            real_target: bb1,
            unwind: mir::UnwindAction::Continue,
        },
    ));
    bad_blocks.push(make_block(true, mir::TerminatorKind::UnwindResume));
    let err = validate_dead_cleanup_blocks(&bad_blocks).unwrap_err();
    assert!(err.contains("normal control-flow edge from bb0 to cleanup block bb1"), "{err}");
}

#[test]
fn generic_adt_unsatisfied_trait_bound_is_refused() {
    let src = r#"
pub trait Tr {}
impl Tr for u8 {}
pub struct Bounded<T: Tr>(pub T);
pub struct Buf<const N: usize>(pub [u8; N]);
"#;
    crate::family::lower::tests::run_unit_tcx("generic_adt_predicates", src, |tcx| {
        let find_adt = |name: &str| {
            let def = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                .unwrap_or_else(|| panic!("find {name}"));
            tcx.adt_def(def.to_def_id())
        };
        let bounded = find_adt("Bounded");
        let ok_ty = rustc_middle::ty::Ty::new_adt(tcx, bounded, tcx.mk_args(&[tcx.types.u8.into()]));
        assert!(super::ty(tcx, ok_ty).is_ok(), "satisfied trait bound should pass");

        let bad_ty =
            rustc_middle::ty::Ty::new_adt(tcx, bounded, tcx.mk_args(&[tcx.types.u16.into()]));
        let err = super::ty(tcx, bad_ty).expect_err("unsatisfied trait bound must fail closed");
        assert!(err.contains("unsatisfied"), "unexpected error: {err}");

        let buf = find_adt("Buf");
        let bad_const = rustc_middle::ty::Const::from_bits(
            tcx,
            1,
            rustc_middle::ty::TypingEnv::fully_monomorphized(),
            tcx.types.bool,
        );
        let bad_buf_ty =
            rustc_middle::ty::Ty::new_adt(tcx, buf, tcx.mk_args(&[bad_const.into()]));
        let err =
            super::ty(tcx, bad_buf_ty).expect_err("mismatched const arg type must fail closed");
        assert!(err.contains("unsatisfied"), "unexpected error: {err}");
    });
}

#[test]
fn generic_adt_non_scalar_const_arg_is_refused() {
    let src = "pub struct S<const N: usize>(pub u8);\n";
    crate::family::lower::tests::run_unit_tcx("generic_adt_non_scalar_const", src, |tcx| {
        let def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "S")
            .expect("find S");
        let adt = tcx.adt_def(def.to_def_id());
        let branch = rustc_middle::ty::ValTree::from_branches(tcx, []);
        let non_scalar = rustc_middle::ty::Const::new_value(tcx, branch, tcx.types.unit);
        let bad_ty = rustc_middle::ty::Ty::new_adt(tcx, adt, tcx.mk_args(&[non_scalar.into()]));
        let err = super::ty(tcx, bad_ty)
            .expect_err("non-scalar const generic argument must fail closed");
        assert!(err.contains("non-scalar const generic argument"), "unexpected error: {err}");
    });
}

#[test]
fn resolve_callee_ref_handles_and_bounds_checks_instance_slots() {
    use std::collections::BTreeMap;

    let body_indices = BTreeMap::from([(7u32, 3usize)]);
    let instance_indices = [11usize, 17usize];
    let local = rustc_span::def_id::LocalDefId {
        local_def_index: rustc_span::def_id::DefIndex::from_u32(7),
    };
    assert_eq!(
        super::resolve_callee_ref(super::CalleeRef::Local(local), &body_indices, &instance_indices),
        Ok(3),
    );
    assert_eq!(
        super::resolve_callee_ref(super::CalleeRef::Instance(1), &body_indices, &instance_indices),
        Ok(17),
    );
    let missing_local = rustc_span::def_id::LocalDefId {
        local_def_index: rustc_span::def_id::DefIndex::from_u32(99),
    };
    let err = super::resolve_callee_ref(
        super::CalleeRef::Local(missing_local),
        &body_indices,
        &instance_indices,
    )
    .expect_err("missing local callee must fail closed");
    assert!(err.contains("resolved body index missing for local callee"), "{err}");
    let err = super::resolve_callee_ref(
        super::CalleeRef::Instance(2),
        &body_indices,
        &instance_indices,
    )
    .expect_err("out-of-bounds instance slot must fail closed");
    assert!(err.contains("resolved body index missing for instance callee 2"), "{err}");
}

#[test]
fn generic_call_ne_and_call_via_helpers_resolve_instances_and_refuse_unsatisfied_bounds() {
    let src = r#"
extern crate alloc;
extern crate core;
use alloc::boxed::Box;
use core::cmp::Ordering;

pub trait Key { fn key(&self) -> u32; }
impl Key for u32 { fn key(&self) -> u32 { *self } }
pub struct NoKey(pub u32);
pub struct Wrap<T>(pub T);

impl<T: Key> PartialEq for Wrap<T> {
    fn eq(&self, other: &Self) -> bool { self.0.key() == other.0.key() }
}
impl<T: Key> PartialOrd for Wrap<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        let (a, b) = (self.0.key(), other.0.key());
        if a < b { Some(Ordering::Less) }
        else if a == b { Some(Ordering::Equal) }
        else { Some(Ordering::Greater) }
    }
}
impl<T: Clone> Clone for Wrap<T> {
    fn clone(&self) -> Self { Self(self.0.clone()) }
}
pub fn probe_types(
    _a: Wrap<u32>,
    _b: Wrap<NoKey>,
    _ra: &Wrap<u32>,
    _ba: Box<Wrap<u32>>,
    _bb: Box<Wrap<NoKey>>,
) {}
"#;
    crate::family::lower::tests::run_unit_tcx("generic_call_via_helpers", src, |tcx| {
        use rustc_middle::ty::TypingEnv;
        let tenv = TypingEnv::fully_monomorphized();
        let probe_def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "probe_types")
            .expect("find probe_types");
        let normalized_sig = tcx
            .try_normalize_erasing_regions(
                tenv,
                tcx.fn_sig(probe_def.to_def_id()).instantiate_identity(),
            )
            .expect("normalize probe_types sig");
        let probe_sig = tcx.instantiate_bound_regions_with_erased(normalized_sig);
        let inputs = probe_sig.inputs();
        let wrap_u32 = inputs[0];
        let wrap_no_key = inputs[1];
        let ref_wrap_u32 = inputs[2];
        let box_wrap_u32 = inputs[3];
        let box_wrap_no_key = inputs[4];

        let find_trait_item = |method_name: &str| {
            tcx.hir_crate_items(())
                .definitions()
                .filter(|d| tcx.def_kind(d.to_def_id()) == rustc_hir::def::DefKind::AssocFn)
                .filter(|d| tcx.item_name(d.to_def_id()).as_str() == method_name)
                .find_map(|d| tcx.associated_item(d.to_def_id()).trait_item_def_id())
                .unwrap_or_else(|| panic!("find trait method {method_name}"))
        };
        let peq_eq = find_trait_item("eq");
        let peq_ne = tcx
            .associated_item_def_ids(tcx.parent(peq_eq))
            .iter()
            .copied()
            .find(|d| tcx.item_name(*d).as_str() == "ne")
            .expect("find PartialEq::ne");
        let pord_pcmp = find_trait_item("partial_cmp");
        let pord_lt = tcx
            .associated_item_def_ids(tcx.parent(pord_pcmp))
            .iter()
            .copied()
            .find(|d| tcx.item_name(*d).as_str() == "lt")
            .expect("find PartialOrd::lt");
        let clone_fn = find_trait_item("clone");

        let eq_args = tcx.mk_args(&[wrap_u32.into(), wrap_u32.into()]);
        assert!(matches!(
            default_partial_eq_ne(tcx, tenv, peq_ne, eq_args),
            Ok(Some(super::generics::LocalCallTarget::Instance(_)))
        ));
        let ref_args = tcx.mk_args(&[ref_wrap_u32.into(), ref_wrap_u32.into()]);
        assert!(matches!(
            ref_forwarded_local_partial_eq(tcx, tenv, peq_eq, ref_args),
            Ok(Some(RefForwardedPartialEq::Call(super::generics::LocalCallTarget::Instance(_))))
        ));
        assert!(matches!(
            ref_forwarded_local_partial_eq(tcx, tenv, peq_ne, ref_args),
            Ok(Some(RefForwardedPartialEq::Ne(super::generics::LocalCallTarget::Instance(_))))
        ));
        assert!(matches!(
            default_partial_ord(tcx, tenv, pord_lt, eq_args),
            Ok(Some((super::generics::LocalCallTarget::Instance(_), false, false)))
        ));
        let box_args = tcx.mk_args(&[box_wrap_u32.into()]);
        assert!(matches!(
            local_box_clone(tcx, tenv, clone_fn, box_args),
            Ok(Some((super::generics::LocalCallTarget::Instance(_), _)))
        ));

        // Unsatisfied bounds on `Wrap<NoKey>` must fail closed.
        let bad_eq_args = tcx.mk_args(&[wrap_no_key.into(), wrap_no_key.into()]);
        assert!(default_partial_eq_ne(tcx, tenv, peq_ne, bad_eq_args).is_err());
        assert!(default_partial_ord(tcx, tenv, pord_lt, bad_eq_args).is_err());
        let bad_box_args = tcx.mk_args(&[box_wrap_no_key.into()]);
        assert!(local_box_clone(tcx, tenv, clone_fn, bad_box_args).is_err());
    });
}

#[test]
fn projection_extractors_refuse_opaque_cast_and_unwrap_unsafe_binder() {
    crate::family::lower::tests::run_unit_tcx("proj_refuse", "pub fn f() {}", |tcx| {
        let base = mir::Place::from(mir::Local::from_u32(1));
        let opaque = base.project_deeper(&[mir::ProjectionElem::OpaqueCast(tcx.types.u32)], tcx);
        let err = super::places::place(tcx, &opaque)
            .expect_err("OpaqueCast projection must fail closed");
        assert!(err.contains("unsupported place projection"), "{err}");
        assert!(err.contains("OpaqueCast"), "{err}");

        let unwrap = base.project_deeper(
            &[mir::ProjectionElem::UnwrapUnsafeBinder(tcx.types.u32)],
            tcx,
        );
        let err = super::places::place(tcx, &unwrap)
            .expect_err("UnwrapUnsafeBinder projection must fail closed");
        assert!(err.contains("unsupported place projection"), "{err}");
        assert!(err.contains("UnwrapUnsafeBinder"), "{err}");
    });
}

#[test]
fn rvalue_extractors_handle_reborrow_subtype_and_refuse_copy_for_deref_and_wrap_binder() {
    let src = r#"
pub struct MutWrap<'a>(pub &'a mut u32);
pub struct ShrWrap<'a>(pub &'a u32);
pub struct BadWrap<'a>(pub &'a u64);
pub struct PlainA(pub u32);
pub struct PlainB(pub u32);
"#;
    crate::family::lower::tests::run_unit_tcx("rvalue_reborrow_subtype", src, |tcx| {
        use rustc_index::IndexVec;
        use rustc_middle::ty::{self, TypingEnv};
        use rustc_span::DUMMY_SP;

        let find_adt = |name: &str| {
            let def = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                .unwrap_or_else(|| panic!("find {name}"));
            tcx.adt_def(def.to_def_id())
        };
        let re = tcx.lifetimes.re_erased;
        let mut_wrap_ty = ty::Ty::new_adt(tcx, find_adt("MutWrap"), tcx.mk_args(&[re.into()]));
        let shr_wrap_ty = ty::Ty::new_adt(tcx, find_adt("ShrWrap"), tcx.mk_args(&[re.into()]));
        let bad_wrap_ty = ty::Ty::new_adt(tcx, find_adt("BadWrap"), tcx.mk_args(&[re.into()]));
        let plain_a_ty = ty::Ty::new_adt(tcx, find_adt("PlainA"), ty::List::empty());
        let plain_b_ty = ty::Ty::new_adt(tcx, find_adt("PlainB"), ty::List::empty());
        let ref_u32_ty = ty::Ty::new_imm_ref(tcx, re, tcx.types.u32);

        let mut local_decls: IndexVec<mir::Local, mir::LocalDecl<'_>> = IndexVec::new();
        let l_ret = local_decls.push(mir::LocalDecl::new(tcx.types.u32, DUMMY_SP));
        let l_mut_wrap = local_decls.push(mir::LocalDecl::new(mut_wrap_ty, DUMMY_SP));
        let l_shr_wrap = local_decls.push(mir::LocalDecl::new(shr_wrap_ty, DUMMY_SP));
        let l_plain_a = local_decls.push(mir::LocalDecl::new(plain_a_ty, DUMMY_SP));
        let l_ref_u32 = local_decls.push(mir::LocalDecl::new(ref_u32_ty, DUMMY_SP));

        let tenv = TypingEnv::fully_monomorphized();

        // Pre-runtime `CopyForDeref` and incomplete `WrapUnsafeBinder` fail
        // closed explicitly.
        let copy_deref = mir::Rvalue::CopyForDeref(mir::Place::from(l_ret));
        let err = rvalue(tcx, tenv, &local_decls, &copy_deref)
            .expect_err("CopyForDeref must fail closed");
        assert!(err.contains("unsupported rvalue") && err.contains("CopyForDeref"), "{err}");

        let wrap_binder = mir::Rvalue::WrapUnsafeBinder(
            mir::Operand::Copy(mir::Place::from(l_ret)),
            tcx.types.u32,
        );
        let err = rvalue(tcx, tenv, &local_decls, &wrap_binder)
            .expect_err("WrapUnsafeBinder must fail closed");
        assert!(
            err.contains("unsupported rvalue") && err.contains("WrapUnsafeBinder"),
            "{err}"
        );

        // Exclusive `Reborrow` lowers to `UseRetag` on ref-bearing structs and
        // `Use { with_retag: true }` on plain-data structs.
        let reborrow_mut =
            mir::Rvalue::Reborrow(mut_wrap_ty, Mutability::Mut, mir::Place::from(l_mut_wrap));
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &reborrow_mut).unwrap(),
            ir::Rvalue::UseRetag {
                operand: ir::Operand::Copy { local }
            } if local == l_mut_wrap.as_u32()
        ));

        let reborrow_plain =
            mir::Rvalue::Reborrow(plain_a_ty, Mutability::Mut, mir::Place::from(l_plain_a));
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &reborrow_plain).unwrap(),
            ir::Rvalue::Use {
                operand: ir::Operand::Copy { local },
                with_retag: true,
            } if local == l_plain_a.as_u32()
        ));

        // Shared `Reborrow` (`CoerceShared`) lowers `&mut -> &` struct pairs
        // and equal-size plain-data struct pairs to `CastKind::Transmute`.
        let coerce_ref =
            mir::Rvalue::Reborrow(shr_wrap_ty, Mutability::Not, mir::Place::from(l_mut_wrap));
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &coerce_ref).unwrap(),
            ir::Rvalue::Cast {
                cast_kind: ir::CastKind::Transmute,
                operand: ir::Operand::Copy { local },
                ..
            } if local == l_mut_wrap.as_u32()
        ));

        let coerce_plain =
            mir::Rvalue::Reborrow(plain_b_ty, Mutability::Not, mir::Place::from(l_plain_a));
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &coerce_plain).unwrap(),
            ir::Rvalue::Cast {
                cast_kind: ir::CastKind::Transmute,
                operand: ir::Operand::Copy { local },
                ..
            } if local == l_plain_a.as_u32()
        ));

        // Negative `Reborrow` guards: mutability upgrade, pointee mismatch,
        // exclusive type mismatch, and non-struct source all fail closed.
        let bad_upgrade =
            mir::Rvalue::Reborrow(mut_wrap_ty, Mutability::Not, mir::Place::from(l_shr_wrap));
        let err = rvalue(tcx, tenv, &local_decls, &bad_upgrade)
            .expect_err("shared -> mut Reborrow upgrade must fail closed");
        assert!(err.contains("unsupported shared Reborrow"), "{err}");

        let bad_pointee =
            mir::Rvalue::Reborrow(bad_wrap_ty, Mutability::Not, mir::Place::from(l_mut_wrap));
        let err = rvalue(tcx, tenv, &local_decls, &bad_pointee)
            .expect_err("pointee-mismatched CoerceShared must fail closed");
        assert!(err.contains("unsupported shared Reborrow"), "{err}");

        let bad_excl_mismatch =
            mir::Rvalue::Reborrow(shr_wrap_ty, Mutability::Mut, mir::Place::from(l_mut_wrap));
        let err = rvalue(tcx, tenv, &local_decls, &bad_excl_mismatch)
            .expect_err("mismatched exclusive Reborrow must fail closed");
        assert!(err.contains("mismatched types"), "{err}");

        let bad_non_struct =
            mir::Rvalue::Reborrow(tcx.types.u32, Mutability::Mut, mir::Place::from(l_ret));
        let err = rvalue(tcx, tenv, &local_decls, &bad_non_struct)
            .expect_err("non-struct Reborrow must fail closed");
        assert!(err.contains("non-struct"), "{err}");

        // Same-lowered-type equal-layout `CastKind::Subtype` lowers to
        // `Use`/`UseRetag`; distinct lowered types fail closed.
        let sub_u32 = mir::Rvalue::Cast(
            mir::CastKind::Subtype,
            mir::Operand::Move(mir::Place::from(l_ret)),
            tcx.types.u32,
        );
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &sub_u32).unwrap(),
            ir::Rvalue::Use {
                operand: ir::Operand::Move { local },
                with_retag: true,
            } if local == l_ret.as_u32()
        ));

        let sub_ref = mir::Rvalue::Cast(
            mir::CastKind::Subtype,
            mir::Operand::Move(mir::Place::from(l_ref_u32)),
            ref_u32_ty,
        );
        assert!(matches!(
            rvalue(tcx, tenv, &local_decls, &sub_ref).unwrap(),
            ir::Rvalue::UseRetag {
                operand: ir::Operand::Move { local },
            } if local == l_ref_u32.as_u32()
        ));

        let bad_sub = mir::Rvalue::Cast(
            mir::CastKind::Subtype,
            mir::Operand::Move(mir::Place::from(l_ret)),
            tcx.types.i32,
        );
        let err = rvalue(tcx, tenv, &local_decls, &bad_sub)
            .expect_err("distinct-type CastKind::Subtype must fail closed");
        assert!(err.contains("distinct lowered types"), "{err}");
    });
}

#[test]
fn closure_ty_refuses_interior_mutable_under_tree_borrows() {
    let src = r#"
extern crate core;
pub fn selected(y: u32) -> u32 {
    let c = core::cell::Cell::new(y);
    let f = move || c.get();
    f()
}
"#;
    crate::family::lower::tests::run_unit_tcx("closure_non_freeze_tb", src, |tcx| {
        let def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "selected")
            .expect("find selected");
        let body = tcx.mir_built(def).borrow();
        let closure_ty = body
            .local_decls
            .iter()
            .map(|d| d.ty)
            .find(|t| matches!(t.kind(), rustc_middle::ty::Closure(..)))
            .expect("find closure local type");
        let err = super::types::with_aliasing_mode(crate::ir::AliasingMode::TreeBorrowsV3, || {
            super::ty(tcx, closure_ty)
        })
        .expect_err("interior-mutable closure must fail closed under TreeBorrowsV3");
        assert!(
            err.contains("interior-mutable closures are unsupported"),
            "unexpected error: {err}"
        );
    });
}

#[test]
fn tree_borrows_admits_nested_freeze_raw_ptr_structs_behind_pointers() {
    // Shapes modeled on the zlib-rs inflate state (`BitReader`, `Window`,
    // `Writer`, `WeakSliceMut`).
    let src = r#"
extern crate core;
pub struct BitReader { pub ptr: *const u8, pub end: *const u8, pub bits: u64 }
pub struct WeakSliceMut { pub ptr: *mut u8, pub len: usize }
pub struct Window { pub buf: WeakSliceMut, pub have: usize, pub next: usize }
pub struct Writer { pub buf: WeakSliceMut, pub filled: usize }
pub struct Readers { pub pair: [BitReader; 2], pub n: u32 }
pub struct Celled { pub ptr: *const u8, pub cell: core::cell::Cell<u8> }
pub struct CelledOuter { pub inner: Celled }
pub struct RefField { pub r: &'static u8, pub ptr: *const u8 }
pub struct RefOuter { pub inner: RefField }
"#;
    crate::family::lower::tests::run_unit_tcx("tb_nested_freeze_structs", src, |tcx| {
        use rustc_middle::ty::Ty;
        let find_ty = |name: &str| {
            let def = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                .unwrap_or_else(|| panic!("find {name}"));
            Ty::new_adt(tcx, tcx.adt_def(def.to_def_id()), tcx.mk_args(&[]))
        };
        let re = tcx.lifetimes.re_erased;
        let lower = |t| {
            super::types::with_aliasing_mode(ir::AliasingMode::TreeBorrowsV3, || super::ty(tcx, t))
        };
        let admitted = |t| match lower(t) {
            Ok(lowered) => lowered.is_supported_tb_local(),
            Err(_) => false,
        };
        for name in ["BitReader", "Window", "Writer", "WeakSliceMut", "Readers"] {
            let t = find_ty(name);
            assert!(admitted(t), "{name} must be a Tree Borrows local");
            assert!(admitted(Ty::new_mut_ref(tcx, re, t)), "&mut {name} must be admitted");
            assert!(admitted(Ty::new_imm_ref(tcx, re, t)), "&{name} must be admitted");
            assert!(admitted(Ty::new_mut_ptr(tcx, t)), "*mut {name} must be admitted");
            // Profile v2 still refuses a pointer to a raw-pointer struct.
            let ref_ty = lower(Ty::new_mut_ref(tcx, re, t)).unwrap();
            assert!(!ref_ty.is_supported_v2_local(), "&mut {name} is not a Profile v2 local");
        }
        // Two-level raw-pointer slots.
        let const_u8 = Ty::new_imm_ptr(tcx, tcx.types.u8);
        let mut_u8 = Ty::new_mut_ptr(tcx, tcx.types.u8);
        assert!(admitted(Ty::new_mut_ref(tcx, re, const_u8)), "&mut *const u8");
        assert!(admitted(Ty::new_mut_ptr(tcx, mut_u8)), "*mut *mut u8");
        // Three raw-pointer levels stay refused.
        assert!(!admitted(Ty::new_mut_ptr(tcx, Ty::new_mut_ptr(tcx, mut_u8))), "*mut *mut *mut u8");
        // A nested `!Freeze` struct stays refused behind a pointer. Capture
        // lowers `Cell<u8>` to synthetic structs, which the refusal
        // recognizes.
        let celled = lower(find_ty("CelledOuter")).expect("CelledOuter lowers");
        assert!(celled.has_interior_mutability_tb(), "{celled:?}");
        let t = find_ty("CelledOuter");
        assert!(!admitted(Ty::new_mut_ref(tcx, re, t)), "&mut CelledOuter must be refused");
        assert!(!admitted(Ty::new_mut_ptr(tcx, t)), "*mut CelledOuter must be refused");
    });
}

#[test]
fn tree_borrows_admits_nested_reference_structs_and_lowers_ptr_options_to_payload_enums() {
    // Shapes modeled on the zlib-rs inflate state: `InflateStream.state` is a
    // `&mut State`, and `State.head` is an `Option<&mut gz_header>`.
    let src = r#"
extern crate core;
pub struct GzHeader { pub done: i32, pub text: i32 }
pub struct Window { pub ptr: *mut u8, pub len: usize }
pub struct State<'a> {
    pub head: Option<&'a mut GzHeader>,
    pub error_message: Option<&'static str>,
    pub window: Window,
    pub have: usize,
}
pub struct InflateStream<'a> { pub state: &'a mut State<'a>, pub avail_in: u32 }
pub struct CellRef<'a> { pub c: &'a core::cell::Cell<u8> }
"#;
    crate::family::lower::tests::run_unit_tcx("tb_nested_ref_structs", src, |tcx| {
        use rustc_middle::ty::Ty;
        let re = tcx.lifetimes.re_erased;
        let find_ty = |name: &str| {
            let def = tcx
                .hir_crate_items(())
                .definitions()
                .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                .unwrap_or_else(|| panic!("find {name}"));
            let adt = tcx.adt_def(def.to_def_id());
            let args: Vec<_> =
                tcx.generics_of(def.to_def_id()).own_params.iter().map(|_| re.into()).collect();
            Ty::new_adt(tcx, adt, tcx.mk_args(&args))
        };
        let lower_in = |mode, t| super::types::with_aliasing_mode(mode, || super::ty(tcx, t));
        let lower = |t| lower_in(ir::AliasingMode::TreeBorrowsV3, t);
        let admitted = |t| match lower(t) {
            Ok(lowered) => lowered.is_supported_tb_local(),
            Err(_) => false,
        };

        // `Option<&mut GzHeader>` is a null-niche payload enum under Tree
        // Borrows and stays `MirTy.option` under Profile v2.
        let header = find_ty("GzHeader");
        let opt_head = Ty::new_option(tcx, Ty::new_mut_ref(tcx, re, header));
        let tb_opt = lower(opt_head).expect("Option<&mut GzHeader> lowers under TB");
        match &tb_opt {
            ir::Ty::AdtEnum(aty) => {
                assert_eq!(aty.layout().size(), 8, "{tb_opt:?}");
                assert!(
                    matches!(aty.layout().encoding(), ir::AdtTagEncoding::Niche { untagged: 1, .. }),
                    "{tb_opt:?}"
                );
            }
            other => panic!("Option<&mut GzHeader> must be a payload enum, got {other:?}"),
        }
        assert!(tb_opt.is_supported_tb_struct_field());
        let v2_opt =
            lower_in(ir::AliasingMode::NoAliasingV2, opt_head).expect("Option<&mut _> lowers");
        assert!(matches!(v2_opt, ir::Ty::Option { .. }), "{v2_opt:?}");
        // `Option<&str>` is a 16-byte payload enum under Tree Borrows.
        let opt_str = Ty::new_option(tcx, Ty::new_imm_ref(tcx, re, tcx.types.str_));
        match lower(opt_str).expect("Option<&str> lowers under TB") {
            ir::Ty::AdtEnum(aty) => assert_eq!(aty.layout().size(), 16),
            other => panic!("Option<&str> must be a payload enum, got {other:?}"),
        }

        for name in ["State", "InflateStream"] {
            let t = find_ty(name);
            let lowered = lower(t).unwrap_or_else(|err| panic!("{name} must lower: {err}"));
            assert!(lowered.is_supported_tb_local(), "{name} must be a TB local: {lowered:?}");
            assert!(admitted(Ty::new_mut_ref(tcx, re, t)), "&mut {name} must be admitted");
            assert!(admitted(Ty::new_mut_ptr(tcx, t)), "*mut {name} must be admitted");
            // Profile v2 refuses a reference to a struct with reference fields.
            let v2 = lower_in(ir::AliasingMode::NoAliasingV2, Ty::new_mut_ref(tcx, re, t));
            assert!(v2.map_or(true, |ty| !ty.is_supported_v2_local()), "&mut {name} under v2");
        }
        // `&mut &mut u8` is a two-level reference slot.
        let mut_ref_u8 = Ty::new_mut_ref(tcx, re, tcx.types.u8);
        assert!(admitted(Ty::new_mut_ref(tcx, re, mut_ref_u8)), "&mut &mut u8");
        // A reference field to a `!Freeze` pointee stays refused.
        assert!(!admitted(Ty::new_mut_ref(tcx, re, find_ty("CellRef"))), "&mut CellRef");
    });
}

/// Source shared by the user `Drop::drop` glue tests: `Counter` and `Quiet`
/// have a crate-local `Drop` impl and no field glue (`Quiet` wraps a
/// drop-bearing payload in `ManuallyDrop`), `Loud` has a `Drop` impl and a
/// field with glue, and `Holder`, `Mixed`, and `Shielded` have no `Drop` impl
/// of their own.
#[cfg(test)]
const USER_DROP_SRC: &str = r#"
extern crate core;
pub struct Counter { pub hits: u32 }
impl Drop for Counter {
    fn drop(&mut self) { self.hits = self.hits.wrapping_add(1); }
}
pub struct Quiet { pub kept: core::mem::ManuallyDrop<Counter>, pub n: u32 }
impl Drop for Quiet {
    fn drop(&mut self) { self.n = 0; }
}
pub struct Loud { pub inner: Counter }
impl Drop for Loud {
    fn drop(&mut self) {}
}
pub struct Holder { pub inner: Counter, pub n: u32 }
pub struct Mixed { pub kept: core::mem::ManuallyDrop<Counter>, pub live: Counter }
pub struct Shielded { pub kept: core::mem::ManuallyDrop<Counter>, pub n: u32 }
pub struct Plain { pub n: u32 }
pub fn drop_counter(_c: Counter) {}
pub fn drop_quiet(_q: Quiet) {}
pub fn drop_loud(_l: Loud) {}
pub fn drop_holder(_h: Holder) {}
pub fn drop_mixed(_m: Mixed) {}
"#;

/// Lower the first MIR `Drop` terminator of the function `name`, returning the
/// lowered terminator, the appended prelude statements and local types, and
/// the number of locals of the MIR body.
#[cfg(test)]
fn lower_first_drop<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    name: &str,
    abort: bool,
) -> (
    super::Result<super::RawTerminator>,
    Vec<ir::Statement>,
    Vec<ir::Ty>,
    Vec<(Vec<ir::Statement>, super::RawTerminator, bool)>,
    usize,
) {
    let def = tcx
        .hir_crate_items(())
        .definitions()
        .find(|d| tcx.def_path_str(d.to_def_id()) == name)
        .unwrap_or_else(|| panic!("find {name}"));
    let mir_body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
    let (bb_id, term) = mir_body
        .basic_blocks
        .iter_enumerated()
        .filter(|(_, block)| !block.is_cleanup)
        .filter_map(|(bb, block)| block.terminator.as_ref().map(|t| (bb, t)))
        .find(|(_, term)| matches!(term.kind, mir::TerminatorKind::Drop { .. }))
        .unwrap_or_else(|| panic!("find Drop terminator in {name}"));
    let cleanup_mask = if abort {
        Some(validate_dead_cleanup_blocks(&mir_body.basic_blocks).unwrap())
    } else {
        Some(super::drops::validate_unwind_cleanup_blocks(&mir_body.basic_blocks).unwrap())
    };
    let unwind_mode = match (abort, cleanup_mask.as_deref()) {
        (true, Some(mask)) => UnwindMode::EraseDeadCleanup(mask),
        (false, Some(mask)) => UnwindMode::LiveCleanup(mask),
        _ => UnwindMode::RefuseCleanup,
    };
    let locals = mir_body.local_decls.len();
    let blocks = mir_body.basic_blocks.len();
    let mut instances = Vec::new();
    let mut fn_ptr_refs = Vec::new();
    let mut temps = super::closures::ClosureTemps::new(locals, blocks);
    let lowered = terminator(
        tcx,
        rustc_middle::ty::TypingEnv::fully_monomorphized(),
        &mir_body,
        bb_id,
        false,
        &term.kind,
        &mut instances,
        &mut fn_ptr_refs,
        unwind_mode,
        &mut temps,
    );
    let prelude = temps.take_prelude();
    let (tys, _raw_tys, extra_blocks) = temps.into_parts();
    (lowered, prelude, tys, extra_blocks, locals)
}

#[test]
fn user_drop_glue_lowers_to_the_drop_call_under_panic_abort() {
    use super::RawTerminator;

    crate::family::lower::tests::run_unit_tcx_with(
        "user_drop_glue_abort",
        USER_DROP_SRC,
        |opts| opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort),
        |tcx| {
            // A struct whose whole glue is its crate-local `Drop::drop`
            // (including one whose only drop-bearing field is wrapped in
            // `ManuallyDrop`) lowers to `_ref = &mut place;` and
            // `_unit = drop(move _ref)` with zero extra blocks.
            for name in ["drop_counter", "drop_quiet"] {
                let (lowered, prelude, tys, extra_blocks, locals) =
                    lower_first_drop(tcx, name, true);
                assert!(extra_blocks.is_empty(), "{name}: expected no extra blocks");
                let receiver = u32::try_from(locals).unwrap();
                let RawTerminator::LocalCall { callee, args, dst, target, .. } =
                    lowered.unwrap_or_else(|err| panic!("{name}: {err}"))
                else {
                    panic!("{name}: expected a LocalCall");
                };
                assert!(
                    tcx.def_path_str(callee.to_def_id()).ends_with("::drop"),
                    "{name}: unexpected callee {callee:?}"
                );
                assert!(
                    matches!(args.as_slice(), [ir::Operand::Move { local }] if *local == receiver),
                    "{name}: unexpected args {args:?}"
                );
                assert_eq!(dst, receiver + 1, "{name}");
                assert!(target.is_some(), "{name}");
                assert!(
                    matches!(
                        prelude.as_slice(),
                        [ir::Statement::Assign {
                            local,
                            value: ir::Rvalue::Ref { mutability: ir::Mutability::Mut, place },
                        }] if *local == receiver && place.local == 1 && place.projection.is_empty()
                    ),
                    "{name}: unexpected prelude {prelude:?}"
                );
                assert!(
                    matches!(
                        tys.as_slice(),
                        [ir::Ty::Ref { mutability: ir::Mutability::Mut, .. }, ir::Ty::Unit]
                    ),
                    "{name}: unexpected appended locals {tys:?}"
                );
            }

            // A `Drop` impl whose field ALSO has drop glue (`Loud`), a struct
            // with a drop-bearing field (`Holder`), and a struct with
            // `ManuallyDrop<Counter>` beside a live `Counter` (`Mixed`) now
            // elaborate cleanly into synthesized call / field-drop blocks!
            {
                let (lowered, _prelude, _tys, extra_blocks, _) =
                    lower_first_drop(tcx, "drop_loud", true);
                let RawTerminator::LocalCall { callee, target, .. } =
                    lowered.expect("Drop impl with field glue should elaborate")
                else {
                    panic!("drop_loud: expected LocalCall for Loud::drop");
                };
                assert!(tcx.def_path_str(callee.to_def_id()).contains("Loud"), "{callee:?}");
                assert_eq!(extra_blocks.len(), 1, "Loud field drop should synthesize 1 block");
                assert!(target.is_some());
                assert!(matches!(extra_blocks[0].1, RawTerminator::LocalCall { .. }));
            }
            for name in ["drop_holder", "drop_mixed"] {
                let (lowered, prelude, _tys, extra_blocks, _) = lower_first_drop(tcx, name, true);
                assert!(extra_blocks.is_empty(), "{name}: single live field needs 0 extra blocks");
                let RawTerminator::LocalCall { callee, .. } =
                    lowered.unwrap_or_else(|err| panic!("{name}: {err}"))
                else {
                    panic!("{name}: expected LocalCall for Counter::drop");
                };
                assert!(tcx.def_path_str(callee.to_def_id()).contains("Counter"), "{callee:?}");
                assert!(
                    matches!(
                        prelude.as_slice(),
                        [ir::Statement::Assign {
                            value: ir::Rvalue::Ref { mutability: ir::Mutability::Mut, place },
                            ..
                        }] if place.local == 1 && !place.projection.is_empty()
                    ),
                    "{name}: expected mutable borrow of live Counter field: {prelude:?}"
                );
            }

            let find_ty = |name: &str| {
                let def = tcx
                    .hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                    .unwrap_or_else(|| panic!("find {name}"));
                rustc_middle::ty::Ty::new_adt(tcx, tcx.adt_def(def.to_def_id()), tcx.mk_args(&[]))
            };
            let env = rustc_middle::ty::TypingEnv::fully_monomorphized();
            // `ManuallyDrop` suppresses the glue of its drop-bearing payload.
            assert_eq!(
                model_needs_drop_ignoring_manually_drop(
                    tcx,
                    env,
                    find_ty("Shielded"),
                    &mut Vec::new()
                ),
                Ok(false)
            );
            for (name, expected) in
                [("Counter", true), ("Holder", true), ("Shielded", true), ("Plain", false)]
            {
                assert_eq!(
                    mentions_user_dtor(tcx, env, find_ty(name), &mut Vec::new()),
                    expected,
                    "{name}"
                );
            }
            let pair = rustc_middle::ty::Ty::new_tup(tcx, &[find_ty("Counter"), tcx.types.u32]);
            assert!(mentions_user_dtor(tcx, env, pair, &mut Vec::new()));
            assert!(!mentions_user_dtor(tcx, env, tcx.types.u32, &mut Vec::new()));
            // Tree Borrows capture also admits Drop structs as types.
            super::types::with_aliasing_mode(crate::ir::AliasingMode::TreeBorrowsV3, || {
                super::ty(tcx, find_ty("Counter"))
            })
            .expect("Drop struct should be admitted under TreeBorrowsV3");
        },
    );
}

#[test]
fn user_drop_glue_lowers_under_panic_unwind_and_refuses_invalid_cleanup_edges() {
    crate::family::lower::tests::run_unit_tcx("user_drop_glue_unwind", USER_DROP_SRC, |tcx| {
        // Under `-Cpanic=unwind` (`T2-20c`), user `Drop::drop` lowers cleanly
        // (including nested `Holder(Counter)`).
        let (lowered, _prelude, _tys, extra_blocks, _) =
            lower_first_drop(tcx, "drop_counter", false);
        assert!(
            matches!(lowered, Ok(super::RawTerminator::LocalCall { .. })),
            "expected LocalCall for Counter::drop under -Cpanic=unwind, got: {lowered:?}"
        );
        assert!(extra_blocks.is_empty(), "direct Counter::drop needs no extra blocks");

        let holder_def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "drop_holder")
            .expect("find drop_holder");
        let holder_body = tcx.mir_drops_elaborated_and_const_checked(holder_def).borrow();
        let holder_drop = mir::TerminatorKind::Drop {
            place: mir::Place::from(mir::Local::from_u32(1)),
            target: mir::START_BLOCK,
            unwind: mir::UnwindAction::Continue,
            replace: false,
            drop: None,
            async_fut: None,
        };
        let mut holder_instances = Vec::new();
        let mut holder_fn_ptr_refs = Vec::new();
        let mut holder_temps = super::closures::ClosureTemps::new(
            holder_body.local_decls.len(),
            holder_body.basic_blocks.len(),
        );
        let holder_ok = terminator(
            tcx,
            rustc_middle::ty::TypingEnv::fully_monomorphized(),
            &holder_body,
            mir::START_BLOCK,
            false,
            &holder_drop,
            &mut holder_instances,
            &mut holder_fn_ptr_refs,
            UnwindMode::RefuseCleanup,
            &mut holder_temps,
        )
        .expect("nested user Drop glue should lower under -Cpanic=unwind");
        assert!(
            matches!(holder_ok, super::RawTerminator::LocalCall { .. }),
            "expected LocalCall for Holder(Counter) drop, got: {holder_ok:?}"
        );

        // A `UnwindAction::Cleanup` edge targeting a non-cleanup block (or
        // under `UnwindMode::RefuseCleanup`) still fails closed before any
        // drop glue is elaborated.
        let def = tcx
            .hir_crate_items(())
            .definitions()
            .find(|d| tcx.def_path_str(d.to_def_id()) == "drop_counter")
            .expect("find drop_counter");
        let mir_body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
        let cleanup_drop = mir::TerminatorKind::Drop {
            place: mir::Place::from(mir::Local::from_u32(1)),
            target: mir::START_BLOCK,
            unwind: mir::UnwindAction::Cleanup(mir::START_BLOCK),
            replace: false,
            drop: None,
            async_fut: None,
        };
        let mut instances = Vec::new();
        let mut fn_ptr_refs = Vec::new();
        let mut temps = super::closures::ClosureTemps::new(
            mir_body.local_decls.len(),
            mir_body.basic_blocks.len(),
        );
        let err = terminator(
            tcx,
            rustc_middle::ty::TypingEnv::fully_monomorphized(),
            &mir_body,
            mir::START_BLOCK,
            false,
            &cleanup_drop,
            &mut instances,
            &mut fn_ptr_refs,
            UnwindMode::RefuseCleanup,
            &mut temps,
        )
        .expect_err("Cleanup unwind edge under RefuseCleanup must fail closed");
        assert!(err.contains("cleanup unwinds on drop are unsupported"), "unexpected error: {err}");
    });
}

#[test]
fn sysroot_borrow_ref_and_mem_drop_lower_under_tree_borrows_and_panic_abort() {
    let src = r#"
use std::cell::{Ref, RefMut};
pub fn drop_ref<'a>(_r: Ref<'a, [u8]>) {}
pub fn drop_ref_mut<'a>(_rm: RefMut<'a, [u8]>) {}
pub fn explicit_drop_ref<'a>(r: Ref<'a, u32>) { std::mem::drop(r); }
"#;
    crate::family::lower::tests::run_unit_tcx_with(
        "sysroot_borrow_ref_drop",
        src,
        |opts| opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort),
        |tcx| {
            super::types::with_aliasing_mode(crate::ir::AliasingMode::TreeBorrowsV3, || {
                for (name, expected_op) in [
                    ("drop_ref", ir::BinOp::Sub),
                    ("drop_ref_mut", ir::BinOp::Add),
                ] {
                    let (lowered, prelude, _tys, extra_blocks, _) =
                        lower_first_drop(tcx, name, true);
                    let super::RawTerminator::Resolved(ir::Terminator::CoreCall {
                        op: ir::CoreCallOp::CellGet { .. },
                        ..
                    }) = lowered.unwrap_or_else(|err| panic!("{name}: {err}"))
                    else {
                        panic!("{name}: expected CellGet entry terminator");
                    };
                    assert_eq!(prelude.len(), 1, "{name}: expected CopyPlace prelude");
                    assert_eq!(extra_blocks.len(), 1, "{name}: expected 1 arith/replace block");
                    assert!(matches!(
                        extra_blocks[0].0.as_slice(),
                        [ir::Statement::Assign {
                            value: ir::Rvalue::Binary { op, .. },
                            ..
                        }] if *op == expected_op
                    ));
                    assert!(matches!(
                        extra_blocks[0].1,
                        super::RawTerminator::Resolved(ir::Terminator::CoreCall {
                            op: ir::CoreCallOp::CellReplace { .. },
                            ..
                        })
                    ));
                }

                // Explicit `core::mem::drop(r)` lowers via the same path.
                let def = tcx
                    .hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == "explicit_drop_ref")
                    .unwrap();
                let mir_body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                let call_term = mir_body
                    .basic_blocks
                    .iter()
                    .filter(|b| !b.is_cleanup)
                    .filter_map(|b| b.terminator.as_ref())
                    .find(|t| matches!(t.kind, mir::TerminatorKind::Call { .. }))
                    .expect("find core::mem::drop call");
                let erased = validate_dead_cleanup_blocks(&mir_body.basic_blocks).unwrap();
                let mut instances = Vec::new();
                let mut fn_ptr_refs = Vec::new();
                let mut temps = super::closures::ClosureTemps::new(
                    mir_body.local_decls.len(),
                    mir_body.basic_blocks.len(),
                );
                let lowered = terminator(
                    tcx,
                    rustc_middle::ty::TypingEnv::fully_monomorphized(),
                    &mir_body,
                    mir::START_BLOCK,
                    false,
                    &call_term.kind,
                    &mut instances,
                    &mut fn_ptr_refs,
                    UnwindMode::EraseDeadCleanup(&erased),
                    &mut temps,
                )
                .expect("explicit core::mem::drop(Ref) should lower");
                assert!(matches!(
                    lowered,
                    super::RawTerminator::Resolved(ir::Terminator::CoreCall {
                        op: ir::CoreCallOp::CellGet { .. },
                        ..
                    })
                ));
            });
        },
    );
}

#[test]
fn sysroot_cell_map_split_lowers_and_refuses_fail_closed() {
    let src = r#"
use std::cell::{Ref, RefMut};
pub fn f_ref<'a>(r: Ref<'a, [u8]>, mid: usize) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(r, |s| s.split_at(mid))
}
pub fn f_mut<'a>(r: RefMut<'a, [u8]>, mid: usize) -> (RefMut<'a, [u8]>, RefMut<'a, [u8]>) {
    RefMut::map_split(r, |s| s.split_at_mut(mid))
}
fn split_fn(s: &[u8]) -> (&[u8], &[u8]) {
    s.split_at(0)
}
pub fn f_ref_fndef<'a>(r: Ref<'a, [u8]>) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(r, split_fn)
}
"#;
    crate::family::lower::tests::run_unit_tcx_with(
        "sysroot_cell_map_split",
        src,
        |opts| {
            opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort);
            opts.unstable_opts.mir_preserve_ub = true;
            opts.unstable_opts.mir_opt_level = Some(0);
        },
        |tcx| {
            let find_call = |name: &str| {
                let def = tcx
                    .hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                    .unwrap();
                let mir_body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                let call_term = mir_body
                    .basic_blocks
                    .iter()
                    .filter(|b| !b.is_cleanup)
                    .filter_map(|b| b.terminator.as_ref())
                    .find(|t| matches!(t.kind, mir::TerminatorKind::Call { .. }))
                    .expect("find map_split call")
                    .kind
                    .clone();
                (def, mir_body, call_term)
            };

            // Under Profile v2 (NoAliasingV2), map_split fails closed.
            super::types::with_aliasing_mode(crate::ir::AliasingMode::NoAliasingV2, || {
                let (_, mir_body, call_term) = find_call("f_ref");
                let mut instances = Vec::new();
                let mut fn_ptr_refs = Vec::new();
                let mut temps = super::closures::ClosureTemps::new(
                    mir_body.local_decls.len(),
                    mir_body.basic_blocks.len(),
                );
                let err = terminator(
                    tcx,
                    rustc_middle::ty::TypingEnv::fully_monomorphized(),
                    &mir_body,
                    mir::START_BLOCK,
                    false,
                    &call_term,
                    &mut instances,
                    &mut fn_ptr_refs,
                    UnwindMode::RefuseCleanup,
                    &mut temps,
                )
                .expect_err("Ref::map_split must fail closed in Profile v2");
                assert!(err.contains("--experimental-tree-borrows"), "unexpected error: {err}");
            });

            // Under TreeBorrowsV3 + -Cpanic=abort, Ref/RefMut map_split lower
            // cleanly.
            super::types::with_aliasing_mode(crate::ir::AliasingMode::TreeBorrowsV3, || {
                for (name, expect_entry_call) in
                    [("f_ref", true), ("f_mut", false), ("f_ref_fndef", true)]
                {
                    let (def, mir_body, call_term) = find_call(name);
                    let erased = validate_dead_cleanup_blocks(&mir_body.basic_blocks).unwrap();
                    let mut instances = Vec::new();
                    let mut fn_ptr_refs = Vec::new();
                    let mut temps = super::closures::ClosureTemps::new(
                        mir_body.local_decls.len(),
                        mir_body.basic_blocks.len(),
                    );
                    let lowered = terminator(
                        tcx,
                        rustc_middle::ty::TypingEnv::fully_monomorphized(),
                        &mir_body,
                        mir::START_BLOCK,
                        false,
                        &call_term,
                        &mut instances,
                        &mut fn_ptr_refs,
                        UnwindMode::EraseDeadCleanup(&erased),
                        &mut temps,
                    )
                    .unwrap_or_else(|err| panic!("{name}: {err}"));
                    if expect_entry_call {
                        assert!(
                            matches!(lowered, super::RawTerminator::LocalCall { .. }),
                            "{name}: expected LocalCall entry"
                        );
                    } else {
                        assert!(
                            matches!(
                                lowered,
                                super::RawTerminator::Resolved(ir::Terminator::CoreCall {
                                    op: ir::CoreCallOp::CellGet { .. },
                                    ..
                                })
                            ),
                            "{name}: expected CellGet entry"
                        );
                    }
                    // Full body extraction also succeeds (checks closure escape
                    // + tb_meta + IR).
                    let _extracted = super::extract_body_with_aliasing(
                        tcx,
                        def,
                        &mir_body,
                        crate::capture::FeaturePolicy::Normal(&[]),
                        false,
                        crate::ir::AliasingMode::TreeBorrowsV3,
                    )
                    .unwrap_or_else(|err| panic!("{name} body extract failed: {err}"));
                }
            });
        },
    );

    // Under `-Cpanic=unwind`, `lower_cell_map_split_call` also fails closed.
    crate::family::lower::tests::run_unit_tcx_with(
        "sysroot_cell_map_split_unwind",
        src,
        |opts| {
            opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Unwind);
            opts.unstable_opts.mir_preserve_ub = true;
            opts.unstable_opts.mir_opt_level = Some(0);
        },
        |tcx| {
            super::types::with_aliasing_mode(crate::ir::AliasingMode::TreeBorrowsV3, || {
                let def = tcx
                    .hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == "f_ref")
                    .unwrap();
                let mir_body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                let call_term = mir_body
                    .basic_blocks
                    .iter()
                    .filter(|b| !b.is_cleanup)
                    .filter_map(|b| b.terminator.as_ref())
                    .find(|t| matches!(t.kind, mir::TerminatorKind::Call { .. }))
                    .expect("find map_split call");
                let mut instances = Vec::new();
                let mut fn_ptr_refs = Vec::new();
                let mut temps = super::closures::ClosureTemps::new(
                    mir_body.local_decls.len(),
                    mir_body.basic_blocks.len(),
                );
                let err = terminator(
                    tcx,
                    rustc_middle::ty::TypingEnv::fully_monomorphized(),
                    &mir_body,
                    mir::START_BLOCK,
                    false,
                    &call_term.kind,
                    &mut instances,
                    &mut fn_ptr_refs,
                    UnwindMode::RefuseCleanup,
                    &mut temps,
                )
                .expect_err("Ref::map_split must fail closed under -Cpanic=unwind");
                assert!(err.contains("-Cpanic=abort"), "unexpected error: {err}");
            });
        },
    );
}

#[test]
fn validate_unwind_cleanup_blocks_enforces_boundary_invariants() {
    use rustc_index::IndexVec;
    use rustc_span::DUMMY_SP;

    let src_info = mir::SourceInfo::outermost(DUMMY_SP);
    let mk_block = |is_cleanup: bool, kind: mir::TerminatorKind<'static>| {
        mir::BasicBlockData::new(
            Some(mir::Terminator {
                source_info: src_info,
                kind,
            }),
            is_cleanup,
        )
    };

    // Valid: bb0 (non-cleanup) -> Return; bb1 (cleanup) -> UnwindResume.
    let mut valid = IndexVec::new();
    valid.push(mk_block(false, mir::TerminatorKind::Return));
    valid.push(mk_block(true, mir::TerminatorKind::UnwindResume));
    assert_eq!(
        super::drops::validate_unwind_cleanup_blocks(&valid).unwrap(),
        vec![false, true]
    );

    // Invalid 1: normal edge from non-cleanup bb0 into cleanup bb1.
    let mut cross = IndexVec::new();
    cross.push(mk_block(
        false,
        mir::TerminatorKind::Goto {
            target: mir::BasicBlock::from_u32(1),
        },
    ));
    cross.push(mk_block(true, mir::TerminatorKind::UnwindResume));
    let err = super::drops::validate_unwind_cleanup_blocks(&cross).unwrap_err();
    assert!(err.contains("crosses the cleanup boundary"), "unexpected: {err}");

    // Invalid 2: UnwindResume in a non-cleanup block.
    let mut resume_non_cleanup = IndexVec::new();
    resume_non_cleanup.push(mk_block(false, mir::TerminatorKind::UnwindResume));
    let err = super::drops::validate_unwind_cleanup_blocks(&resume_non_cleanup).unwrap_err();
    assert!(err.contains("in non-cleanup block"), "unexpected: {err}");

    // Invalid 3: Return in a cleanup block.
    let mut ret_in_cleanup = IndexVec::new();
    ret_in_cleanup.push(mk_block(false, mir::TerminatorKind::Return));
    ret_in_cleanup.push(mk_block(true, mir::TerminatorKind::Return));
    let err = super::drops::validate_unwind_cleanup_blocks(&ret_in_cleanup).unwrap_err();
    assert!(err.contains("Return terminator in cleanup block"), "unexpected: {err}");
}

#[test]
fn panic_nounwind_is_refused_under_panic_unwind() {
    crate::family::lower::tests::run_unit_tcx_with(
        "panic_nounwind_unwind",
        "pub fn dummy() {}",
        |opts| opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Unwind),
        |tcx| {
            assert!(
                !super::calls::is_admitted_panicking_call_path(
                    tcx,
                    "core::panicking::panic_nounwind"
                ),
                "core::panicking::panic_nounwind must stay refused under -Cpanic=unwind"
            );
            assert!(
                super::calls::is_admitted_panicking_call_path(tcx, "core::panicking::panic"),
                "core::panicking::panic must be admitted under -Cpanic=unwind"
            );
        },
    );
    crate::family::lower::tests::run_unit_tcx_with(
        "panic_nounwind_abort",
        "pub fn dummy() {}",
        |opts| opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort),
        |tcx| {
            assert!(
                super::calls::is_admitted_panicking_call_path(
                    tcx,
                    "core::panicking::panic_nounwind"
                ),
                "core::panicking::panic_nounwind must be admitted under -Cpanic=abort"
            );
        },
    );
}

#[test]
fn unreachable_unchecked_requires_exact_callee() {
    crate::family::lower::tests::run_unit_tcx_with(
        "unreachable_unchecked_exact",
        "pub fn f(x: u8) -> u8 { if x == 0 { core::panic!(\"boom\"); } if x == 1 { unsafe { core::hint::unreachable_unchecked() } } x }",
        |_opts| {},
        |tcx| {
            let def_id = tcx
                .hir_body_owners()
                .find(|&id| tcx.item_name(id.to_def_id()).as_str() == "f")
                .expect("f body owner")
                .to_def_id();
            let body = tcx.optimized_mir(def_id);
            let mut saw_other_core_diverging = false;
            let mut saw_unreachable_unchecked = false;
            for block in body.basic_blocks.iter() {
                if let rustc_middle::mir::TerminatorKind::Call {
                    func,
                    args,
                    target: None,
                    ..
                } = &block.terminator().kind
                    && let Some((_, _, path)) = super::calls::direct_core_call_callee(tcx, func)
                {
                    let matched =
                        super::calls::is_unreachable_unchecked_call(tcx, func, args.len());
                    if path == "core::hint::unreachable_unchecked" {
                        assert!(matched, "exact core::hint::unreachable_unchecked must match");
                        saw_unreachable_unchecked = true;
                    } else {
                        assert!(
                            !matched,
                            "non-unreachable_unchecked core diverging call `{path}` must not match"
                        );
                        saw_other_core_diverging = true;
                    }
                }
            }
            assert!(saw_other_core_diverging, "expected non-unreachable_unchecked diverging call");
            assert!(saw_unreachable_unchecked, "expected core::hint::unreachable_unchecked call");
        },
    );
}

#[test]
fn panic_abort_fmt_refuses_local_panic_handler() {
    let check_src = |name: &str, src: &str, expect_abort: bool| {
        crate::family::lower::tests::run_unit_tcx_with(
            name,
            src,
            |opts| {
                opts.edition = rustc_span::edition::Edition::Edition2024;
                opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort);
                opts.crate_types = vec![rustc_session::config::CrateType::Executable];
            },
            |tcx| {
                let def_id = tcx
                    .hir_body_owners()
                    .find(|&id| tcx.item_name(id.to_def_id()).as_str() == "selected")
                    .expect("selected body owner")
                    .to_def_id();
                let typing_env = rustc_middle::ty::TypingEnv::post_analysis(tcx, def_id);
                let body = tcx.optimized_mir(def_id);
                let no_cleanups = vec![false; body.basic_blocks.len()];
                let erasure = super::compute_panic_format_erasure(
                    tcx,
                    typing_env,
                    body,
                    super::UnwindMode::EraseDeadCleanup(&no_cleanups),
                )
                .expect("compute_panic_format_erasure");
                assert!(
                    erasure.erased_blocks.iter().any(|&b| b),
                    "{name}: expected panic_fmt erasure block"
                );
                let has_abort = erasure.abort_terminators.iter().any(Option::is_some);
                assert_eq!(
                    has_abort, expect_abort,
                    "{name}: unexpected PanicAbort lowering (has_abort={has_abort})"
                );
            },
        );
    };
    check_src(
        "panic_abort_fmt_local_panic_handler",
        "#![no_std]\n#![no_main]\n#[panic_handler]\nfn ph(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }\npub fn selected(c: bool) -> u32 { if c { core::panic!(\"boom\") } 1 }\n",
        false,
    );
    check_src(
        "panic_abort_fmt_no_local_panic_handler",
        "pub fn selected(c: bool) -> u32 { if c { core::panic!(\"boom\") } 1 }\nfn main() {}\n",
        true,
    );
}

#[test]
fn futex_paths_authenticate_only_at_segment_boundaries() {
    assert_eq!(futex_eff_for_path("sys::futex::futex_wait"), Some(ir::FutexEff::FutexWait));
    assert_eq!(futex_eff_for_path("sys::futex::futex_wake"), Some(ir::FutexEff::FutexWake));
    assert_eq!(
        futex_eff_for_path("std_mirror::sys::futex::futex_wake"),
        Some(ir::FutexEff::FutexWake)
    );
    for path in [
        "",
        "futex_wait",
        "futex::futex_wait",
        "sys::futex",
        "xsys::futex::futex_wait",
        "sys::futex::futex_wait2",
        "sys::futex::futex_wait::inner",
        "sys::futex::futex_wake_all",
    ] {
        assert_eq!(futex_eff_for_path(path), None, "{path}");
    }
}

#[test]
fn futex_extern_calls_lower_to_os_sync_only_under_concurrent() {
    let src = r#"
use std::sync::atomic::{AtomicU32, Ordering::{Acquire, Release}};

pub mod sys {
    pub mod futex {
        use std::sync::atomic::AtomicU32;
        pub type SmallFutex = AtomicU32;
        unsafe extern "Rust" {
            pub safe fn futex_wait(futex: &SmallFutex, expected: u32, timeout: Option<u64>)
            -> bool;
            pub safe fn futex_wake(futex: &SmallFutex) -> bool;
        }
    }
}
pub mod other {
    use std::sync::atomic::AtomicU32;
    unsafe extern "Rust" {
        pub safe fn park(futex: &AtomicU32) -> bool;
    }
}
pub mod bad {
    pub mod sys {
        pub mod futex {
            use std::sync::atomic::AtomicU32;
            unsafe extern "Rust" {
                #[link_name = "bad_futex_wait"]
                pub safe fn futex_wait(futex: &AtomicU32, expected: u64, timeout: Option<u64>)
                -> bool;
                #[link_name = "bad_futex_wake"]
                pub safe fn futex_wake(futex: &mut AtomicU32) -> bool;
            }
        }
    }
}
pub fn wait(f: &AtomicU32) -> bool { sys::futex::futex_wait(f, 2, None) }
pub fn wake(f: &AtomicU32) -> bool { sys::futex::futex_wake(f) }
pub fn other_park(f: &AtomicU32) -> bool { other::park(f) }
pub fn bad_wait(f: &AtomicU32) -> bool { bad::sys::futex::futex_wait(f, 2, None) }
pub fn bad_wake(f: &mut AtomicU32) -> bool { bad::sys::futex::futex_wake(f) }
pub fn lock_contended(f: &AtomicU32) {
    loop {
        if f.swap(2, Acquire) == 0 {
            return;
        }
        sys::futex::futex_wait(f, 2, None);
    }
}
pub fn unlock(f: &AtomicU32) {
    if f.swap(0, Release) == 2 {
        sys::futex::futex_wake(f);
    }
}
fn main() {}
"#;
    crate::family::lower::tests::run_unit_tcx_with(
        "futex_os_sync",
        src,
        |opts| {
            opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort);
            opts.unstable_opts.mir_preserve_ub = true;
            opts.unstable_opts.mir_opt_level = Some(0);
        },
        |tcx| {
            let find_def = |name: &str| {
                tcx.hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                    .unwrap_or_else(|| panic!("find {name}"))
            };
            // Lower the single `Call` terminator of the function `name`.
            let lower_call = |name: &str| {
                let mir_body = tcx.mir_drops_elaborated_and_const_checked(find_def(name)).borrow();
                let call_term = mir_body
                    .basic_blocks
                    .iter()
                    .filter(|b| !b.is_cleanup)
                    .filter_map(|b| b.terminator.as_ref())
                    .find(|t| matches!(t.kind, mir::TerminatorKind::Call { .. }))
                    .unwrap_or_else(|| panic!("find call in {name}"))
                    .kind
                    .clone();
                let mut instances = Vec::new();
                let mut fn_ptr_refs = Vec::new();
                let mut temps = super::closures::ClosureTemps::new(
                    mir_body.local_decls.len(),
                    mir_body.basic_blocks.len(),
                );
                terminator(
                    tcx,
                    rustc_middle::ty::TypingEnv::fully_monomorphized(),
                    &mir_body,
                    mir::START_BLOCK,
                    false,
                    &call_term,
                    &mut instances,
                    &mut fn_ptr_refs,
                    UnwindMode::RefuseCleanup,
                    &mut temps,
                )
            };
            let is_os_sync = |lowered: &super::Result<super::RawTerminator>| {
                matches!(lowered, Ok(super::RawTerminator::Resolved(ir::Terminator::OsSync { .. })))
            };

            super::types::with_aliasing_mode(crate::ir::AliasingMode::ConcurrentV2, || {
                // Authenticated declarations lower to `OsSync`.
                for (name, expected_eff, expected_args) in
                    [("wait", ir::FutexEff::FutexWait, 3), ("wake", ir::FutexEff::FutexWake, 1)]
                {
                    match lower_call(name) {
                        Ok(super::RawTerminator::Resolved(ir::Terminator::OsSync {
                            eff,
                            args,
                            dst,
                            target,
                            ..
                        })) => {
                            assert_eq!(eff, expected_eff, "{name}");
                            assert_eq!(args.len(), expected_args, "{name}");
                            assert!(dst.projection.is_empty(), "{name}");
                            assert!(target.is_some(), "{name}");
                        }
                        other => panic!("{name}: expected OsSync, got {other:?}"),
                    }
                }
                // A foreign declaration outside `sys::futex` keeps the
                // ordinary call path, which needs a body or an explicit stub.
                let other = lower_call("other_park");
                assert!(
                    matches!(other, Ok(super::RawTerminator::LocalCall { .. })),
                    "other_park: expected LocalCall, got {other:?}"
                );
                // An authenticated path with any other signature is refused.
                for name in ["bad_wait", "bad_wake"] {
                    let err = lower_call(name).expect_err("mismatched futex signature");
                    assert!(err.contains("has signature"), "{name}: {err}");
                }
                // Whole bodies that call the declarations extract and pass IR
                // validation.
                for name in ["wait", "wake", "lock_contended", "unlock"] {
                    let def = find_def(name);
                    let mir_body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                    super::extract_body_with_aliasing(
                        tcx,
                        def,
                        &mir_body,
                        crate::capture::FeaturePolicy::Normal(&[]),
                        false,
                        crate::ir::AliasingMode::ConcurrentV2,
                    )
                    .unwrap_or_else(|err| panic!("{name} body extract failed: {err}"));
                }
            });

            // Outside `--concurrent`, the same calls never become `OsSync`.
            for mode in
                [crate::ir::AliasingMode::NoAliasingV2, crate::ir::AliasingMode::TreeBorrowsV3]
            {
                super::types::with_aliasing_mode(mode, || {
                    for name in ["wait", "wake"] {
                        let lowered = lower_call(name);
                        assert!(!is_os_sync(&lowered), "{name} under {mode:?}: {lowered:?}");
                    }
                });
            }
        },
    );
}

#[test]
fn phantom_data_lowers_to_unit_preserving_enclosing_freeze_and_unpin_invariants() {
    let src = r#"
use core::cell::UnsafeCell;
use core::marker::{PhantomData, PhantomPinned};

pub struct WithCellMarker {
    pub a: u8,
    pub _p: PhantomData<UnsafeCell<u8>>,
}

pub struct WithMutPtrMarker {
    pub a: u32,
    pub _p: PhantomData<*mut u8>,
}

pub struct WithMutRefMarker<'a> {
    pub a: u16,
    pub _p: PhantomData<&'a mut u8>,
}

pub struct WithSelfMarker {
    pub a: u8,
    pub _p: PhantomData<Self>,
}

pub struct WithVecAndBoxMarker {
    pub v: alloc::vec::Vec<u8>,
    pub _p: PhantomData<alloc::boxed::Box<u8>>,
}

pub union UnionWithPtrMarker {
    pub a: u8,
    pub p: PhantomData<*mut u8>,
}

pub struct Pinned {
    pub a: u8,
    pub _p: PhantomData<PhantomPinned>,
}

pub struct ExplicitUnpinPinned {
    pub a: u8,
    pub _p: PhantomData<PhantomPinned>,
}
impl Unpin for ExplicitUnpinPinned {}

pub struct RealCell {
    pub a: u8,
    pub c: UnsafeCell<u8>,
}

pub struct Uninstantiated<T>(pub PhantomData<T>);

pub mod fake_marker {
    pub struct PhantomData<T>(pub core::cell::UnsafeCell<T>);
}

pub fn pd_u8(_p: PhantomData<u8>) {}
pub fn pd_cell(_p: PhantomData<UnsafeCell<u8>>) {}
pub fn pd_mut_ptr(_p: PhantomData<*mut u8>) {}
pub fn pd_mut_ref<'a>(_p: PhantomData<&'a mut u8>) {}
pub fn pd_mut_cell_ref<'a>(_p: PhantomData<&'a mut UnsafeCell<u8>>) {}
pub fn pd_ptr_pinned(_p: PhantomData<*mut PhantomPinned>) {}
pub fn pd_fn_pinned(_p: PhantomData<fn() -> PhantomPinned>) {}
pub fn pd_slice(_p: PhantomData<[u8]>) {}
pub fn pd_str(_p: PhantomData<str>) {}
pub fn pd_infallible(_p: PhantomData<core::convert::Infallible>) {}
pub fn pd_pinned(_p: PhantomData<PhantomPinned>) {}
pub fn pd_pinned_tuple(_p: (u8, PhantomData<PhantomPinned>)) {}
pub fn pd_fake(_p: fake_marker::PhantomData<u8>) {}

pub fn read_cell_marker(s: WithCellMarker) -> u8 { s.a }
pub fn copy_mut_ptr_marker(a: u32, _p: PhantomData<*mut u8>) -> WithMutPtrMarker {
    WithMutPtrMarker { a, _p }
}
pub fn read_lt_marker<'a>(s: &WithMutRefMarker<'a>) -> u16 { s.a }
pub fn drop_vec_marker(s: WithVecAndBoxMarker) -> usize { s.v.len() }
"#;
    let src_with_alloc = format!("extern crate alloc;\n{src}");
    crate::family::lower::tests::run_unit_tcx_with(
        "phantom_data_unit_lowering",
        &src_with_alloc,
        |opts| {
            opts.edition = rustc_span::edition::Edition::Edition2024;
            opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort);
            opts.unstable_opts.mir_preserve_ub = true;
            opts.unstable_opts.mir_opt_level = Some(0);
        },
        |tcx| {
            let find_def = |name: &str| {
                tcx.hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                    .unwrap_or_else(|| panic!("find {name}"))
            };
            let first_arg_ty = |fn_name: &str| {
                let def = find_def(fn_name);
                let sig = tcx.instantiate_bound_regions_with_erased(
                    tcx.fn_sig(def).instantiate_identity().skip_norm_wip(),
                );
                sig.inputs()[0]
            };

            // Direct `PhantomData<T>` types for supported `Unpin` arguments all
            // lower to `ir::Ty::Unit`.
            for fn_name in [
                "pd_u8",
                "pd_cell",
                "pd_mut_ptr",
                "pd_mut_ref",
                "pd_mut_cell_ref",
                "pd_ptr_pinned",
                "pd_fn_pinned",
                "pd_slice",
                "pd_str",
                "pd_infallible",
            ] {
                let raw = first_arg_ty(fn_name);
                let lowered = super::types::ty(tcx, raw)
                    .unwrap_or_else(|err| panic!("{fn_name} ({raw:?}) failed: {err}"));
                assert_eq!(lowered, ir::Ty::Unit, "{fn_name}");
            }

            // Enclosing `Freeze + Unpin` structs and unions admit `PhantomData`
            // fields as `ir::Ty::Unit` while remaining owned data.
            for struct_name in [
                "WithCellMarker",
                "WithMutPtrMarker",
                "WithMutRefMarker",
                "WithSelfMarker",
                "WithVecAndBoxMarker",
            ] {
                let raw = tcx.type_of(find_def(struct_name)).instantiate_identity().skip_norm_wip();
                let lowered = super::types::ty(tcx, raw)
                    .unwrap_or_else(|err| panic!("{struct_name} ({raw:?}) failed: {err}"));
                let ir::Ty::Struct(sty) = &lowered else {
                    panic!("{struct_name}: expected Struct, got {lowered:?}");
                };
                assert_eq!(sty.fields().last(), Some(&ir::Ty::Unit), "{struct_name}: {sty:?}");
                assert!(lowered.is_owned_data(), "{struct_name} must stay owned data");
            }
            let union_raw =
                tcx.type_of(find_def("UnionWithPtrMarker")).instantiate_identity().skip_norm_wip();
            let union_ty = super::types::ty(tcx, union_raw).expect("UnionWithPtrMarker");
            assert!(matches!(union_ty, ir::Ty::Union(_)), "{union_ty:?}");

            // Full body extraction succeeds for structs using `PhantomData`
            // fields, including drop elaboration when another field owns a
            // `Vec`.
            for fn_name in
                ["read_cell_marker", "copy_mut_ptr_marker", "read_lt_marker", "drop_vec_marker"]
            {
                let def = find_def(fn_name);
                let mir_body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                super::extract_body_with_aliasing(
                    tcx,
                    def,
                    &mir_body,
                    crate::capture::FeaturePolicy::Normal(&[]),
                    false,
                    ir::AliasingMode::NoAliasingV2,
                )
                .unwrap_or_else(|err| panic!("{fn_name} body extract failed: {err}"));
            }

            // Negative cases: `!Unpin` (`PhantomPinned`), real `UnsafeCell`
            // under sequential Profile v2, uninstantiated generic params, and
            // local look-alikes must all fail closed.
            for (label, raw, needle) in [
                (
                    "struct-pinned",
                    tcx.type_of(find_def("Pinned")).instantiate_identity().skip_norm_wip(),
                    "!Unpin structs",
                ),
                (
                    "struct-explicit-unpin-pinned-field",
                    tcx.type_of(find_def("ExplicitUnpinPinned"))
                        .instantiate_identity()
                        .skip_norm_wip(),
                    "!Unpin PhantomData",
                ),
                ("standalone-pd-pinned", first_arg_ty("pd_pinned"), "!Unpin PhantomData"),
                ("tuple-pd-pinned", first_arg_ty("pd_pinned_tuple"), "!Unpin PhantomData"),
                (
                    "real-unsafe-cell",
                    tcx.type_of(find_def("RealCell")).instantiate_identity().skip_norm_wip(),
                    "interior-mutable",
                ),
                (
                    "uninstantiated-generic-pd",
                    tcx.type_of(find_def("Uninstantiated")).instantiate_identity().skip_norm_wip(),
                    "non-concrete",
                ),
                ("local-spoof-phantom-data", first_arg_ty("pd_fake"), "interior-mutable"),
            ] {
                let err = super::types::ty(tcx, raw)
                    .expect_err(&format!("{label} ({raw:?}) must fail closed"));
                assert!(err.contains(needle), "{label}: expected {needle:?} in {err:?}");
            }

            // `Pinned` must also fail closed under `TreeBorrowsV3`.
            super::types::with_aliasing_mode(ir::AliasingMode::TreeBorrowsV3, || {
                let pinned_raw =
                    tcx.type_of(find_def("Pinned")).instantiate_identity().skip_norm_wip();
                let err = super::types::ty(tcx, pinned_raw)
                    .expect_err("Pinned must fail closed under TreeBorrowsV3");
                assert!(err.contains("!Unpin"), "{err}");
            });
        },
    );
}

#[test]
fn lifetime_only_local_enums_admit_supported_fields_and_refuse_unsupported() {
    let src = r#"
use core::cell::UnsafeCell;
use core::marker::{PhantomData, PhantomPinned};

pub enum SharedRefEnum<'a> {
    Borrowed(&'a u8),
    Empty,
}

pub enum OutlivesEnum<'a, 'b: 'a> {
    A(&'a u8),
    B(&'b u16),
}

pub enum PhantomMarkerEnum<'a> {
    Tagged(u32, PhantomData<&'a mut u8>),
    Plain(u8),
}

pub enum SingleZstLt<'a> {
    Only(PhantomData<&'a ()>),
}

pub enum MutRefEnum<'a> {
    A(&'a mut u8),
    B,
}

pub enum RawPtrLtEnum<'a> {
    A(*const u8, PhantomData<&'a ()>),
    B,
}

pub enum NestedRefLtEnum<'a> {
    A(&'a &'a u8),
    B,
}

pub enum PinnedLtEnum<'a> {
    A(&'a u8, PhantomData<PhantomPinned>),
    B,
}

pub enum CellLtEnum<'a> {
    A(&'a u8, UnsafeCell<u8>),
    B,
}

pub enum UninstantiatedGeneric<'a, T> {
    A(&'a T),
    B,
}

pub enum UninstantiatedConst<'a, const N: usize> {
    A(&'a [u8; N]),
    B,
}

pub trait Marker {}
impl Marker for u8 {}
pub enum BoundedLt<'a>
where
    u8: Marker,
{
    A(&'a u8),
    B,
}

pub fn make_shared<'a>(x: &'a u8, pick: bool) -> SharedRefEnum<'a> {
    if pick { SharedRefEnum::Borrowed(x) } else { SharedRefEnum::Empty }
}

pub fn match_shared<'a>(e: SharedRefEnum<'a>) -> u8 {
    match e {
        SharedRefEnum::Borrowed(x) => *x,
        SharedRefEnum::Empty => 0,
    }
}

pub fn match_outlives<'a>(e: OutlivesEnum<'a, 'a>) -> u16 {
    match e {
        OutlivesEnum::A(x) => *x as u16,
        OutlivesEnum::B(y) => *y,
    }
}

pub fn match_phantom_enum<'a>(e: &PhantomMarkerEnum<'a>) -> u32 {
    match e {
        PhantomMarkerEnum::Tagged(v, _) => *v,
        PhantomMarkerEnum::Plain(v) => *v as u32,
    }
}

pub fn match_single_zst<'a>(e: SingleZstLt<'a>) -> u8 {
    match e {
        SingleZstLt::Only(_) => 1,
    }
}
"#;
    crate::family::lower::tests::run_unit_tcx_with(
        "lifetime_only_local_enums",
        src,
        |opts| {
            opts.edition = rustc_span::edition::Edition::Edition2024;
            opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort);
            opts.unstable_opts.mir_preserve_ub = true;
            opts.unstable_opts.mir_opt_level = Some(0);
        },
        |tcx| {
            let find_def = |name: &str| {
                tcx.hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                    .unwrap_or_else(|| panic!("find {name}"))
            };

            let shared_raw =
                tcx.type_of(find_def("SharedRefEnum")).instantiate_identity().skip_norm_wip();
            let shared_ir = super::types::ty(tcx, shared_raw).expect("SharedRefEnum");
            assert!(shared_ir.is_ref_enum_v2(), "{shared_ir:?}");

            let outlives_raw =
                tcx.type_of(find_def("OutlivesEnum")).instantiate_identity().skip_norm_wip();
            let outlives_ir = super::types::ty(tcx, outlives_raw).expect("OutlivesEnum");
            assert!(outlives_ir.is_ref_enum_v2(), "{outlives_ir:?}");

            let phantom_raw =
                tcx.type_of(find_def("PhantomMarkerEnum")).instantiate_identity().skip_norm_wip();
            let phantom_ir = super::types::ty(tcx, phantom_raw).expect("PhantomMarkerEnum");
            assert!(phantom_ir.is_owned_data(), "{phantom_ir:?}");

            let single_raw =
                tcx.type_of(find_def("SingleZstLt")).instantiate_identity().skip_norm_wip();
            let single_ir = super::types::ty(tcx, single_raw).expect("SingleZstLt");
            assert!(single_ir.is_owned_data(), "{single_ir:?}");

            for fn_name in [
                "make_shared",
                "match_shared",
                "match_outlives",
                "match_phantom_enum",
                "match_single_zst",
            ] {
                let def = find_def(fn_name);
                let mir_body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                super::extract_body_with_aliasing(
                    tcx,
                    def,
                    &mir_body,
                    crate::capture::FeaturePolicy::Normal(&[]),
                    false,
                    ir::AliasingMode::NoAliasingV2,
                )
                .unwrap_or_else(|err| panic!("{fn_name} body extract failed: {err}"));
            }

            for (name, needle) in [
                ("MutRefEnum", "contains a reference or raw pointer"),
                ("RawPtrLtEnum", "contains a reference or raw pointer"),
                ("NestedRefLtEnum", "contains a reference or raw pointer"),
                ("PinnedLtEnum", "!Unpin enums"),
                ("CellLtEnum", "interior-mutable"),
                ("UninstantiatedGeneric", "non-concrete"),
                ("UninstantiatedConst", "non-concrete"),
                ("BoundedLt", "unsupported type"),
            ] {
                let raw = tcx.type_of(find_def(name)).instantiate_identity().skip_norm_wip();
                let err =
                    super::types::ty(tcx, raw).expect_err(&format!("{name} ({raw:?}) must fail"));
                assert!(err.contains(needle), "{name}: expected {needle:?} in {err:?}");
            }
        },
    );
}

#[test]
fn tree_borrows_v3_body_tb_meta_extract_and_render_positive_and_negative() {
    let src = r#"
use std::cell::UnsafeCell;

pub fn uc_write(c: &UnsafeCell<u32>, v: u32) -> u32 {
    unsafe {
        *c.get() = v;
        *c.get()
    }
}

pub fn mixed_write(p: &(u32, UnsafeCell<u32>), v: u32) -> u32 {
    unsafe {
        *p.1.get() = v;
        p.0.wrapping_add(*p.1.get())
    }
}

pub fn freeze_read(x: &u32) -> u32 {
    *x
}

pub fn uc_stub(c: &UnsafeCell<u32>) -> u32 {
    unsafe { *c.get() }
}
"#;
    crate::family::lower::tests::run_unit_tcx_with(
        "tb_meta_body_emit",
        src,
        |opts| {
            opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort);
            opts.unstable_opts.mir_preserve_ub = true;
            opts.unstable_opts.mir_opt_level = Some(0);
        },
        |tcx| {
            let find_def = |name: &str| {
                tcx.hir_crate_items(())
                    .definitions()
                    .find(|d| tcx.def_path_str(d.to_def_id()) == name)
                    .unwrap_or_else(|| panic!("missing fn {name}"))
            };

            let mut bodies = Vec::new();
            for name in ["uc_write", "mixed_write", "freeze_read"] {
                let def = find_def(name);
                let mir_body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                let (extracted, _) = super::extract_body_with_aliasing(
                    tcx,
                    def,
                    &mir_body,
                    crate::capture::FeaturePolicy::Normal(&[]),
                    false,
                    crate::ir::AliasingMode::TreeBorrowsV3,
                )
                .unwrap_or_else(|err| panic!("{name} v3 extract failed: {err}"));
                let (body, _) = extracted.resolve(&std::collections::BTreeMap::new(), &[]).unwrap();
                bodies.push(body);
            }

            let (stub_extracted, _) = super::extract_stub_body_with_aliasing(
                tcx,
                find_def("uc_stub"),
                crate::capture::FeaturePolicy::Normal(&[]),
                crate::ir::AliasingMode::TreeBorrowsV3,
            )
            .expect("uc_stub extract");
            let (stub_body, _) =
                stub_extracted.resolve(&std::collections::BTreeMap::new(), &[]).unwrap();
            bodies.push(stub_body);

            let roots = bodies.iter().map(|b| b.identity().to_owned()).collect();
            let prog = crate::ir::Program::try_new_with_aliasing_mode(
                crate::ir::Scope::SelectedUnit {
                    roots,
                    instantiations: std::collections::BTreeSet::new(),
                },
                false,
                crate::ir::PanicStrategy::Abort,
                false,
                crate::ir::AliasingMode::TreeBorrowsV3,
                bodies,
            )
            .unwrap();
            let lean = crate::lean::render(&prog);
            let b0 = lean.find("def body_0 : Trusted.MirAst.Body :=").unwrap();
            let b1 = lean.find("def body_1 : Trusted.MirAst.Body :=").unwrap();
            let b2 = lean.find("def body_2 : Trusted.MirAst.Body :=").unwrap();
            let b3 = lean.find("def body_3 : Trusted.MirAst.Body :=").unwrap();
            let prog_pos = lean.find("def program : Trusted.MirAst.Program :=").unwrap();

            // Positive: `&UnsafeCell<u32>` body emits `Body.tbMeta` with
            // `isFreeze := false`.
            let uc_body = &lean[b0..b1];
            assert!(
                uc_body.contains("tbMeta := { localFacts := [(1, { isFreeze := false,"),
                "{uc_body}"
            );

            // Positive: `&(u32, UnsafeCell<u32>)` body emits exact per-byte
            // `freezeSpans`.
            let mixed_body = &lean[b1..b2];
            assert!(
                mixed_body.contains("tbMeta := { localFacts := [(1, { isFreeze := false,"),
                "{mixed_body}"
            );
            assert!(
                mixed_body.contains(
                    "freezeSpans := [{ offset := 0, size := 4, frozen := true }, \
                     { offset := 4, size := 4, frozen := false }]"
                ),
                "{mixed_body}"
            );

            // Negative: ordinary `Freeze` `&u32` body omits `tbMeta`.
            let freeze_body = &lean[b2..b3];
            assert!(!freeze_body.contains("tbMeta :="), "{freeze_body}");

            // Positive: external stub taking `&UnsafeCell<u32>` also emits
            // `Body.tbMeta`.
            let stub_rendered = &lean[b3..prog_pos];
            assert!(
                stub_rendered.contains("tbMeta := { localFacts := [(1, { isFreeze := false,"),
                "{stub_rendered}"
            );

            // Negative: Profile v2 (`NoAliasingV2`) refuses `uc_write`.
            let uc_def = find_def("uc_write");
            let uc_mir = tcx.mir_drops_elaborated_and_const_checked(uc_def).borrow();
            assert!(
                super::extract_body_with_aliasing(
                    tcx,
                    uc_def,
                    &uc_mir,
                    crate::capture::FeaturePolicy::Normal(&[]),
                    false,
                    crate::ir::AliasingMode::NoAliasingV2,
                )
                .is_err(),
                "expected Profile v2 to refuse UnsafeCell"
            );
        },
    );
}
