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
fn profile_v2_option_range_and_core_call_type_guards() {
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let range_ty = Ty::Range {
        elem: Box::new(usize_ty.clone()),
    };
    let opt_u64 = Ty::Option {
        elem: Box::new(u64_ty.clone()),
    };
    let opt_ref = Ty::Option {
        elem: Box::new(Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(u64_ty.clone()),
        }),
    };
    let opt_opt = Ty::Option {
        elem: Box::new(opt_u64.clone()),
    };
    assert!(range_ty.is_supported_v2_local());
    assert!(opt_u64.is_supported_v2_local());
    assert!(opt_u64.is_retag_noop());
    assert!(opt_ref.is_supported_v2_local());
    assert!(!opt_ref.is_retag_noop());
    assert!(!opt_opt.is_supported_v2_local());

    // Local tuples and `Range*` are supported, whereas pointee/slice
    // elements and `Option` payloads reject `#[repr(Rust)]` tuples (and
    // `OverflowPair`), `Range*`, and nested `Option<Option<_>>`.
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });
    let reordered_tuple = Ty::Tuple {
        fields: vec![u8_ty.clone(), u32_ty.clone(), u8_ty.clone()],
    };
    let overflow_pair = Ty::OverflowPair(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    assert!(reordered_tuple.is_supported_v2_local());
    assert!(overflow_pair.is_supported_v2_local());
    assert!(!reordered_tuple.is_sized_no_ref());
    assert!(!overflow_pair.is_sized_no_ref());
    assert!(!range_ty.is_sized_no_ref());

    let mut_opt_u64 = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(opt_u64.clone()),
    };
    assert!(mut_opt_u64.is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(reordered_tuple.clone()),
    }
    .is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(overflow_pair.clone()),
    }
    .is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(Ty::Tuple {
                fields: vec![u8_ty.clone(), u32_ty],
            }),
        }),
    }
    .is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(range_ty.clone()),
    }
    .is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Option {
            elem: Box::new(Ty::Option {
                elem: Box::new(u8_ty),
            }),
        }),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(reordered_tuple),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(overflow_pair),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(range_ty),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(Ty::RangeFrom {
            elem: Box::new(usize_ty.clone()),
        }),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(Ty::RangeTo {
            elem: Box::new(usize_ty),
        }),
    }
    .is_supported_v2_local());

    // Downcast on Option must be variant 1 -> field 0 of inner type.
    let ok_body = Body::try_new(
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
                                PlaceElem::Field {
                                    index: 0,
                                    ty: u64_ty.clone(),
                                },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::option_downcast".into(),
    );
    assert!(ok_body.is_ok(), "{ok_body:?}");

    let dangling_downcast = Body::try_new(
        1,
        false,
        vec![opt_u64.clone(), opt_u64],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Downcast { variant_idx: 1 }],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::dangling_downcast".into(),
    )
    .unwrap_err();
    assert!(dangling_downcast.contains("must be followed by field projection"));

    // Through a reference, a downcast may be read
    // (`Trusted.MirSemantics.projectMemoryPlaceV2`) but not written.
    let u32_int = IntTy { width: IntWidth::I32, signed: false };
    let u32_ty = Ty::Int(u32_int);
    let opt_u32 = Ty::Option { elem: Box::new(u32_ty.clone()) };
    let payload = Place {
        local: 1,
        projection: vec![
            PlaceElem::Deref,
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field { index: 0, ty: u32_ty.clone() },
        ],
    };
    let ref_to = |mutability| Ty::Ref { mutability, pointee: Box::new(opt_u32.clone()) };
    let read = Body::try_new(
        1,
        false,
        vec![u32_ty.clone(), ref_to(Mutability::Shared)],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace { place: payload.clone() },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::option_downcast_through_ref".into(),
    );
    assert!(read.is_ok(), "{read:?}");
    let write = Body::try_new(
        1,
        false,
        vec![Ty::Unit, ref_to(Mutability::Mut)],
        vec![Block {
            statements: vec![Statement::AssignPlace {
                place: payload,
                value: Rvalue::Use {
                    operand: Operand::Constant { ty: u32_ty.clone(), lit: ConstLit::Scalar { bits: 1 } },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::option_downcast_write_through_ref".into(),
    )
    .unwrap_err();
    assert!(write.contains("write through a downcast"), "{write}");

    // A downcast within a slice element is refused: `sliceElemAddrV2`
    // resolves element places without downcasts.
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let slice_elem = Body::try_new(
        2,
        false,
        vec![
            u32_ty.clone(),
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(opt_u32.clone()) }),
            },
            usize_ty,
        ],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Deref,
                                PlaceElem::Index { local: 2 },
                                PlaceElem::Downcast { variant_idx: 1 },
                                PlaceElem::Field { index: 0, ty: u32_ty.clone() },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::option_downcast_in_slice_element".into(),
    )
    .unwrap_err();
    assert!(slice_elem.contains("in-memory downcast"), "{slice_elem}");
}

#[test]
fn profile_v2_validators_and_gating_reject_malformed_ir() {
    let u8_ity = IntTy {
        width: IntWidth::I8,
        signed: false,
    };
    let u64_ity = IntTy {
        width: IntWidth::I64,
        signed: false,
    };
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let isize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: true,
    });
    let u8_ty = Ty::Int(u8_ity);
    let u64_ty = Ty::Int(u64_ity);
    let range_usize = Ty::Range {
        elem: Box::new(usize_ty.clone()),
    };
    let opt_u64 = Ty::Option {
        elem: Box::new(u64_ty.clone()),
    };
    let mut_ref_u64 = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(u64_ty.clone()),
    };
    let enum_ty = Ty::Enum(
        EnumTy::try_new(
            404,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            EnumTagRepr::ZeroSized,
            vec![0],
        )
        .unwrap(),
    );

    // Positive and negative is_array_eq_elem_supported coverage.
    assert!(u8_ty.is_array_eq_elem_supported());
    assert!(Ty::Bool.is_array_eq_elem_supported());
    assert!(Ty::Char.is_array_eq_elem_supported());
    assert!(Ty::Ordering.is_array_eq_elem_supported());
    assert!(Ty::Unit.is_array_eq_elem_supported());
    assert!(Ty::Array {
        elem: Box::new(u8_ty.clone()),
        len: 2,
    }
    .is_array_eq_elem_supported());
    assert!(!Ty::Never.is_array_eq_elem_supported());
    assert!(!enum_ty.is_array_eq_elem_supported());
    assert!(!opt_u64.is_array_eq_elem_supported());
    assert!(!range_usize.is_array_eq_elem_supported());
    assert!(!mut_ref_u64.is_array_eq_elem_supported());

    // Ty::is_profile_v2 gates Range and Option.
    assert!(range_usize.is_profile_v2());
    assert!(opt_u64.is_profile_v2());
    assert!(!u64_ty.is_profile_v2());

    // AggregateRange: positive, wrong dst_ty, and half-ill-typed bounds.
    let agg_range_ok = Body::try_new(
        2,
        false,
        vec![range_usize.clone(), usize_ty.clone(), usize_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateRange {
                    elem_ty: usize_ty.clone(),
                    start: Operand::Copy { local: 1 },
                    end: Operand::Copy { local: 2 },
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::agg_range_ok".into(),
    )
    .unwrap();
    assert!(agg_range_ok.uses_profile_v2());

    let agg_range_bad_dst = Body::try_new(
        2,
        false,
        vec![usize_ty.clone(), usize_ty.clone(), usize_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateRange {
                    elem_ty: usize_ty.clone(),
                    start: Operand::Copy { local: 1 },
                    end: Operand::Copy { local: 2 },
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::agg_range_bad_dst".into(),
    )
    .unwrap_err();
    assert!(
        agg_range_bad_dst.contains("AggregateRange"),
        "{agg_range_bad_dst}"
    );

    let agg_range_bad_end = Body::try_new(
        2,
        false,
        vec![range_usize.clone(), usize_ty.clone(), u8_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateRange {
                    elem_ty: usize_ty.clone(),
                    start: Operand::Copy { local: 1 },
                    end: Operand::Copy { local: 2 },
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::agg_range_bad_end".into(),
    )
    .unwrap_err();
    assert!(
        agg_range_bad_end.contains("AggregateRange"),
        "{agg_range_bad_end}"
    );

    let agg_range_bad_start = Body::try_new(
        2,
        false,
        vec![range_usize.clone(), u8_ty.clone(), usize_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateRange {
                    elem_ty: usize_ty.clone(),
                    start: Operand::Copy { local: 1 },
                    end: Operand::Copy { local: 2 },
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::agg_range_bad_start".into(),
    )
    .unwrap_err();
    assert!(
        agg_range_bad_start.contains("AggregateRange"),
        "{agg_range_bad_start}"
    );

    // Option Discriminant: positive isize dst, negative non-isize dst.
    let opt_discr_ok = Body::try_new(
        1,
        false,
        vec![isize_ty.clone(), opt_u64.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Discriminant {
                    place: Place {
                        local: 1,
                        projection: vec![],
                    },
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::opt_discr_ok".into(),
    )
    .unwrap();
    assert!(opt_discr_ok.uses_profile_v2());

    let opt_discr_bad = Body::try_new(
        1,
        false,
        vec![u8_ty.clone(), opt_u64.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Discriminant {
                    place: Place {
                        local: 1,
                        projection: vec![],
                    },
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::opt_discr_bad".into(),
    )
    .unwrap_err();
    assert!(opt_discr_bad.contains("discriminant"), "{opt_discr_bad}");

    // NumOverflowingAdd/Sub: positive + negative r_ty/dst_ty/l_ty checks.
    for op in [
        CoreCallOp::NumOverflowingAdd(u64_ity),
        CoreCallOp::NumOverflowingSub(u64_ity),
    ] {
        let ovf_ok = Body::try_new(
            2,
            false,
            vec![Ty::OverflowPair(u64_ity), u64_ty.clone(), u64_ty.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op: op.clone(),
                        args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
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
            "rust-path-v1::ovf_ok".into(),
        )
        .unwrap();
        assert!(ovf_ok.uses_profile_v2());

        // Valid l_ty + mismatched r_ty must still fail closed.
        let ovf_bad_rhs = Body::try_new(
            2,
            false,
            vec![Ty::OverflowPair(u64_ity), u64_ty.clone(), u8_ty.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op: op.clone(),
                        args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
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
            "rust-path-v1::ovf_bad_rhs".into(),
        )
        .unwrap_err();
        assert!(ovf_bad_rhs.contains("invalid CoreCall"), "{ovf_bad_rhs}");

        // Valid l_ty + valid r_ty + wrong dst_ty must still fail closed.
        let ovf_bad_dst = Body::try_new(
            2,
            false,
            vec![u64_ty.clone(), u64_ty.clone(), u64_ty.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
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
            "rust-path-v1::ovf_bad_dst".into(),
        )
        .unwrap_err();
        assert!(ovf_bad_dst.contains("invalid CoreCall"), "{ovf_bad_dst}");
    }

    // CoreCallOp::MemReplace: positive and mismatched src_ty rejection.
    let mem_replace_ok = Body::try_new(
        2,
        false,
        vec![u64_ty.clone(), mut_ref_u64.clone(), u64_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::MemReplace { ty: u64_ty.clone() },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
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
        "rust-path-v1::mem_replace_ok".into(),
    )
    .unwrap();
    assert!(mem_replace_ok.uses_profile_v2());

    let mem_replace_bad_src = Body::try_new(
        2,
        false,
        vec![u64_ty.clone(), mut_ref_u64, u8_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::MemReplace { ty: u64_ty.clone() },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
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
        "rust-path-v1::mem_replace_bad_src".into(),
    )
    .unwrap_err();
    assert!(
        mem_replace_bad_src.contains("invalid CoreCall"),
        "{mem_replace_bad_src}"
    );

    // CoreCallOp::MemReplace of a `Vec<u8>`, which owns a heap buffer:
    // the source must be moved, and the moved operands and destination
    // must be distinct locals.
    let vec_u8 = Ty::Vec {
        elem: Box::new(u8_ty.clone()),
    };
    let mut_ref_vec = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(vec_u8.clone()),
    };
    let mem_replace_vec = |args: Vec<Operand>, dst: u32| {
        Body::try_new(
            2,
            false,
            vec![vec_u8.clone(), mut_ref_vec.clone(), vec_u8.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op: CoreCallOp::MemReplace { ty: vec_u8.clone() },
                        args,
                        dst: Place {
                            local: dst,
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
            "rust-path-v1::mem_replace_vec".into(),
        )
    };
    mem_replace_vec(vec![Operand::Move { local: 1 }, Operand::Move { local: 2 }], 0).unwrap();
    let copied =
        mem_replace_vec(vec![Operand::Move { local: 1 }, Operand::Copy { local: 2 }], 0)
            .unwrap_err();
    assert!(copied.contains("requires a moved or constant source operand"), "{copied}");
    let aliased =
        mem_replace_vec(vec![Operand::Move { local: 1 }, Operand::Move { local: 2 }], 2)
            .unwrap_err();
    assert!(aliased.contains("aliases a Move operand"), "{aliased}");

    // Program::try_new admits intra-crate `Call`s and `core::num`
    // `SysrootCall`s in a Profile v2 program.
    let v1_callee = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), u64_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 1 },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::v1_callee".into(),
    )
    .unwrap();
    let v1_caller = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), u64_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::Call {
                    callee: 0,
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
        "rust-path-v1::v1_caller".into(),
    )
    .unwrap();
    let sysroot_caller = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), u64_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::SysrootCall {
                    op: SysrootNumOp {
                        kind: SysrootNumKind::WrappingAdd,
                        ty: IntTy { width: IntWidth::I64, signed: false },
                    },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 1 }],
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
        "rust-path-v1::sysroot_caller".into(),
    )
    .unwrap();
    // Profile v2 admits intra-crate `Call`s.
    let with_call = Program::try_new(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        vec![v1_callee.clone(), v1_caller, agg_range_ok.clone()],
    )
    .unwrap();
    assert_eq!(with_call.mir_profile_version(), 2);
    // It admits `core::num` sysroot calls too.
    let with_sysroot_call = Program::try_new(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        vec![v1_callee, sysroot_caller, agg_range_ok],
    )
    .unwrap();
    assert_eq!(with_sysroot_call.mir_profile_version(), 2);

    // `Rvalue::AggregateOption` validation: valid None/Some, bad dst,
    // mismatched Some payload, and invalid variant/payload combinations.
    let opt_u64_ty = Ty::Option {
        elem: Box::new(u64_ty.clone()),
    };
    let opt_u8_ty = Ty::Option {
        elem: Box::new(u8_ty.clone()),
    };
    let u32_ity = IntTy {
        width: IntWidth::I32,
        signed: false,
    };
    let u32_ty = Ty::Int(u32_ity);
    let i32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: true,
    });
    let i64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: true,
    });
    let check_agg_opt = |locals: Vec<Ty>, arg_count: usize, value: Rvalue| {
        Body::try_new(
            arg_count,
            false,
            locals,
            vec![Block {
                statements: vec![Statement::Assign { local: 0, value }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::agg_opt_check".into(),
        )
    };
    assert!(
        check_agg_opt(
            vec![opt_u64_ty.clone()],
            0,
            Rvalue::AggregateOption {
                variant_idx: 0,
                inner_ty: u64_ty.clone(),
                payload: None,
            },
        )
        .is_ok()
    );
    assert!(
        check_agg_opt(
            vec![opt_u64_ty.clone(), u64_ty.clone()],
            1,
            Rvalue::AggregateOption {
                variant_idx: 1,
                inner_ty: u64_ty.clone(),
                payload: Some(Box::new(Operand::Copy { local: 1 })),
            },
        )
        .is_ok()
    );
    let agg_opt_bad_dst = check_agg_opt(
        vec![opt_u8_ty],
        0,
        Rvalue::AggregateOption {
            variant_idx: 0,
            inner_ty: u64_ty.clone(),
            payload: None,
        },
    )
    .unwrap_err();
    assert!(
        agg_opt_bad_dst.contains("AggregateOption requires Option<inner_ty> destination"),
        "{agg_opt_bad_dst}"
    );
    let agg_opt_bad_some_ty = check_agg_opt(
        vec![opt_u64_ty.clone(), u8_ty.clone()],
        1,
        Rvalue::AggregateOption {
            variant_idx: 1,
            inner_ty: u64_ty.clone(),
            payload: Some(Box::new(Operand::Copy { local: 1 })),
        },
    )
    .unwrap_err();
    assert!(
        agg_opt_bad_some_ty.contains("AggregateOption Some payload type mismatch"),
        "{agg_opt_bad_some_ty}"
    );
    for (variant_idx, payload) in [
        (0, Some(Box::new(Operand::Copy { local: 1 }))),
        (1, None),
        (2, None),
    ] {
        let err = check_agg_opt(
            vec![opt_u64_ty.clone(), u64_ty.clone()],
            1,
            Rvalue::AggregateOption {
                variant_idx,
                inner_ty: u64_ty.clone(),
                payload,
            },
        )
        .unwrap_err();
        assert!(
            err.contains("invalid AggregateOption variant/payload"),
            "variant={variant_idx}: {err}"
        );
    }

    // `NumWrappingShl`, `NumWrappingShr`, and `NumLeadingZeros` operand and
    // destination type guards (positive + every individual mismatch).
    let check_core_call = |locals: Vec<Ty>, arg_count: usize, op: CoreCallOp, args: Vec<Operand>| {
        Body::try_new(
            arg_count,
            false,
            locals,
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
            "rust-path-v1::core_call_check".into(),
        )
    };
    for op in [
        CoreCallOp::NumWrappingShl(u64_ity),
        CoreCallOp::NumWrappingShr(u64_ity),
    ] {
        assert!(
            check_core_call(
                vec![u64_ty.clone(), u64_ty.clone(), u32_ty.clone()],
                2,
                op.clone(),
                vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
            )
            .is_ok()
        );
        for (label, locals) in [
            ("bad_l_ty", vec![u64_ty.clone(), u8_ty.clone(), u32_ty.clone()]),
            ("bad_r_ty_width", vec![u64_ty.clone(), u64_ty.clone(), u64_ty.clone()]),
            ("bad_r_ty_sign", vec![u64_ty.clone(), u64_ty.clone(), i32_ty.clone()]),
            ("bad_dst_width", vec![u32_ty.clone(), u64_ty.clone(), u32_ty.clone()]),
            ("bad_dst_sign", vec![i64_ty.clone(), u64_ty.clone(), u32_ty.clone()]),
        ] {
            let err = check_core_call(
                locals,
                2,
                op.clone(),
                vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
            )
            .unwrap_err();
            assert!(err.contains("invalid CoreCall"), "{label}: {err}");
        }
    }
    assert!(
        check_core_call(
            vec![u32_ty.clone(), u64_ty.clone()],
            1,
            CoreCallOp::NumLeadingZeros(u64_ity),
            vec![Operand::Copy { local: 1 }],
        )
        .is_ok()
    );
    for (label, locals) in [
        ("lz_bad_l_ty", vec![u32_ty.clone(), u8_ty.clone()]),
        ("lz_bad_dst_width", vec![u64_ty.clone(), u64_ty.clone()]),
        ("lz_bad_dst_sign", vec![i32_ty, u64_ty.clone()]),
    ] {
        let err = check_core_call(
            locals,
            1,
            CoreCallOp::NumLeadingZeros(u64_ity),
            vec![Operand::Copy { local: 1 }],
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall"), "{label}: {err}");
    }

    // `CoreCallOp::{SliceSplitAt, NumIsMultipleOf, OptionIsSome, OptionIsNone}`
    // signature checks (positive + negative cases).
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let slice_u8_shared = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    let slice_u8_mut = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    let slice_u32_shared = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u32_ty.clone()),
        }),
    };
    let split_shared_dst = Ty::Tuple {
        fields: vec![slice_u8_shared.clone(), slice_u8_shared.clone()],
    };
    let split_mut_dst = Ty::Tuple {
        fields: vec![slice_u8_mut.clone(), slice_u8_mut.clone()],
    };
    assert!(
        check_core_call(
            vec![
                split_shared_dst.clone(),
                slice_u8_shared.clone(),
                usize_ty.clone(),
            ],
            2,
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    assert!(
        check_core_call(
            vec![split_mut_dst.clone(), slice_u8_mut.clone(), usize_ty.clone()],
            2,
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Mut,
                elem: u8_ty.clone(),
            },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    for (label, locals, op) in [
        (
            "split_at_bad_mid_ty_with_valid_dst",
            vec![
                split_shared_dst.clone(),
                slice_u8_shared.clone(),
                u32_ty.clone(),
            ],
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
        ),
        (
            "split_at_bad_elem_with_valid_dst",
            vec![
                split_shared_dst.clone(),
                slice_u32_shared.clone(),
                usize_ty.clone(),
            ],
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
        ),
        (
            "split_at_bad_mut_with_valid_dst",
            vec![
                split_shared_dst.clone(),
                slice_u8_mut.clone(),
                usize_ty.clone(),
            ],
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
        ),
        (
            "split_at_bad_dst_ty",
            vec![
                split_mut_dst,
                slice_u8_shared.clone(),
                usize_ty.clone(),
            ],
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
        ),
    ] {
        let err = check_core_call(
            locals,
            2,
            op,
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall"), "{label}: {err}");
    }

    // `CoreCallOp::SliceIndexRangeFrom` checks the input mutability and
    // element against the destination, not just the destination.
    let range_from_usize = Ty::RangeFrom {
        elem: Box::new(usize_ty.clone()),
    };
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let slice_u16_shared = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u16_ty.clone()),
        }),
    };
    assert!(
        check_core_call(
            vec![
                slice_u8_shared.clone(),
                slice_u8_shared.clone(),
                range_from_usize.clone(),
            ],
            2,
            CoreCallOp::SliceIndexRangeFrom {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    for (label, locals, op) in [
        (
            "range_from_shared_to_mut",
            vec![
                slice_u8_mut.clone(),
                slice_u8_shared.clone(),
                range_from_usize.clone(),
            ],
            CoreCallOp::SliceIndexRangeFrom {
                mutability: Mutability::Mut,
                elem: u8_ty.clone(),
            },
        ),
        (
            "range_from_elem_mismatch",
            vec![
                slice_u16_shared.clone(),
                slice_u8_shared.clone(),
                range_from_usize.clone(),
            ],
            CoreCallOp::SliceIndexRangeFrom {
                mutability: Mutability::Shared,
                elem: u16_ty.clone(),
            },
        ),
    ] {
        let err = check_core_call(
            locals,
            2,
            op,
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall"), "{label}: {err}");
    }

    // `CoreCallOp::{NumCheckedAdd, NumCheckedMul, NumCheckedSub}` admit
    // `Option<T>` results over matching operands only.
    let u8_ity = IntTy {
        width: IntWidth::I8,
        signed: false,
    };
    let opt_u8_ty = Ty::Option {
        elem: Box::new(u8_ty.clone()),
    };
    for op in [
        CoreCallOp::NumCheckedAdd(u8_ity),
        CoreCallOp::NumCheckedMul(u8_ity),
        CoreCallOp::NumCheckedSub(u8_ity),
    ] {
        assert!(
            check_core_call(
                vec![opt_u8_ty.clone(), u8_ty.clone(), u8_ty.clone()],
                2,
                op.clone(),
                vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
            )
            .is_ok(),
            "{op:?}"
        );
        for (label, locals) in [
            (
                "checked_bad_dst",
                vec![u8_ty.clone(), u8_ty.clone(), u8_ty.clone()],
            ),
            (
                "checked_bad_rhs",
                vec![opt_u8_ty.clone(), u8_ty.clone(), u32_ty.clone()],
            ),
        ] {
            let err = check_core_call(
                locals,
                2,
                op.clone(),
                vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
            )
            .unwrap_err();
            assert!(err.contains("invalid CoreCall"), "{label} {op:?}: {err}");
        }
    }

    let i64_ity = IntTy {
        width: IntWidth::I64,
        signed: true,
    };
    let i64_ty = Ty::Int(i64_ity);
    assert!(
        check_core_call(
            vec![Ty::Bool, u64_ty.clone(), u64_ty.clone()],
            2,
            CoreCallOp::NumIsMultipleOf(u64_ity),
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    for (label, locals, op) in [
        (
            "is_multiple_of_bad_r_ty_width",
            vec![Ty::Bool, u64_ty.clone(), u32_ty.clone()],
            CoreCallOp::NumIsMultipleOf(u64_ity),
        ),
        (
            "is_multiple_of_bad_r_ty_sign",
            vec![Ty::Bool, u64_ty.clone(), i64_ty.clone()],
            CoreCallOp::NumIsMultipleOf(u64_ity),
        ),
        (
            "is_multiple_of_bad_l_ty",
            vec![Ty::Bool, u32_ty.clone(), u64_ty.clone()],
            CoreCallOp::NumIsMultipleOf(u64_ity),
        ),
        (
            "is_multiple_of_signed_rejected",
            vec![Ty::Bool, i64_ty.clone(), i64_ty],
            CoreCallOp::NumIsMultipleOf(i64_ity),
        ),
        (
            "is_multiple_of_bad_dst_ty",
            vec![u64_ty.clone(), u64_ty.clone(), u64_ty.clone()],
            CoreCallOp::NumIsMultipleOf(u64_ity),
        ),
    ] {
        let err = check_core_call(
            locals,
            2,
            op,
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall"), "{label}: {err}");
    }

    let ref_opt_u32 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Option {
            elem: Box::new(u32_ty.clone()),
        }),
    };
    let ref_opt_u64 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Option {
            elem: Box::new(u64_ty.clone()),
        }),
    };
    let ref_u32 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u32_ty.clone()),
    };
    for op_ctor in [
        |t| CoreCallOp::OptionIsSome { inner: t },
        |t| CoreCallOp::OptionIsNone { inner: t },
    ] {
        assert!(
            check_core_call(
                vec![Ty::Bool, ref_opt_u32.clone()],
                1,
                op_ctor(u32_ty.clone()),
                vec![Operand::Copy { local: 1 }],
            )
            .is_ok()
        );
        for (label, locals, op) in [
            (
                "opt_pred_mismatched_inner",
                vec![Ty::Bool, ref_opt_u64.clone()],
                op_ctor(u32_ty.clone()),
            ),
            (
                "opt_pred_non_option_pointee",
                vec![Ty::Bool, ref_u32.clone()],
                op_ctor(u32_ty.clone()),
            ),
            (
                "opt_pred_bad_dst_ty",
                vec![u32_ty.clone(), ref_opt_u32.clone()],
                op_ctor(u32_ty.clone()),
            ),
        ] {
            let err = check_core_call(locals, 1, op, vec![Operand::Copy { local: 1 }])
                .unwrap_err();
            assert!(err.contains("invalid CoreCall"), "{label}: {err}");
        }
    }

    // `check_place` rejects post-field, post-downcast, and nested `Deref`.
    let ref_u8_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty.clone()),
    };
    let mut_ref_u8_ty = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty.clone()),
    };
    let tuple_ref_u8 = Ty::Tuple {
        fields: vec![ref_u8_ty.clone(), u8_ty.clone()],
    };
    let tuple_mut_ref_u8 = Ty::Tuple {
        fields: vec![mut_ref_u8_ty.clone(), u8_ty.clone()],
    };
    let opt_ref_u8 = Ty::Option {
        elem: Box::new(ref_u8_ty.clone()),
    };
    for (label, arg_ty, projection) in [
        (
            "post_field_deref",
            tuple_ref_u8,
            vec![
                PlaceElem::Field {
                    index: 0,
                    ty: ref_u8_ty.clone(),
                },
                PlaceElem::Deref,
            ],
        ),
        (
            "post_downcast_field_deref",
            opt_ref_u8,
            vec![
                PlaceElem::Downcast { variant_idx: 1 },
                PlaceElem::Field {
                    index: 0,
                    ty: ref_u8_ty.clone(),
                },
                PlaceElem::Deref,
            ],
        ),
        (
            "nested_deref",
            ref_u8_ty,
            vec![PlaceElem::Deref, PlaceElem::Deref],
        ),
    ] {
        let err = Body::try_new(
            1,
            false,
            vec![u8_ty.clone(), arg_ty],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::CopyPlace {
                            place: Place {
                                local: 1,
                                projection,
                            },
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::bad_deref_read".into(),
        )
        .unwrap_err();
        assert!(
            err.contains("nested or post-field deref projections are unsupported"),
            "{label}: {err}"
        );
    }
    let post_field_write_err = Body::try_new(
        2,
        false,
        vec![Ty::Unit, tuple_mut_ref_u8, u8_ty.clone()],
        vec![Block {
            statements: vec![Statement::AssignPlace {
                place: Place {
                    local: 1,
                    projection: vec![
                        PlaceElem::Field {
                            index: 0,
                            ty: mut_ref_u8_ty,
                        },
                        PlaceElem::Deref,
                    ],
                },
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 2 },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::bad_deref_write".into(),
    )
    .unwrap_err();
    assert!(
        post_field_write_err.contains("nested or post-field deref projections are unsupported"),
        "{post_field_write_err}"
    );

    // `check_place` admits a read through a post-deref `Downcast`, which
    // `Trusted.MirSemantics.projectMemoryPlaceV2` models, and rejects a
    // nested `Downcast`.
    let opt_u8 = Ty::Option {
        elem: Box::new(u8_ty.clone()),
    };
    let ref_opt_u8 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(opt_u8.clone()),
    };
    for (label, arg_ty, projection, refused) in [
        (
            "post_deref_downcast_read",
            ref_opt_u8,
            vec![
                PlaceElem::Deref,
                PlaceElem::Downcast { variant_idx: 1 },
                PlaceElem::Field {
                    index: 0,
                    ty: u8_ty.clone(),
                },
            ],
            false,
        ),
        (
            "nested_downcast",
            opt_u8,
            vec![
                PlaceElem::Downcast { variant_idx: 1 },
                PlaceElem::Downcast { variant_idx: 1 },
                PlaceElem::Field {
                    index: 0,
                    ty: u8_ty.clone(),
                },
            ],
            true,
        ),
    ] {
        let result = Body::try_new(
            1,
            false,
            vec![u8_ty.clone(), arg_ty],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::CopyPlace {
                            place: Place {
                                local: 1,
                                projection,
                            },
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::downcast_read".into(),
        );
        if refused {
            let err = result.unwrap_err();
            assert!(err.contains("nested downcast projections"), "{label}: {err}");
        } else {
            assert!(result.is_ok(), "{label}: {result:?}");
        }
    }
}

/// `Body::profile_v2_trigger` routes a `Not`/`Neg` to Profile v2 exactly
/// when its operand needs Profile v2. `rustc` usually copies a tuple field
/// to a scalar temporary first, so the integration tests only see scalar
/// operands; this builds the projected-operand case directly.
#[test]
fn profile_v2_trigger_unary_follows_operand_profile() {
    let u32_ity = IntTy {
        width: IntWidth::I32,
        signed: false,
    };
    let unary_body = |locals: Vec<Ty>, op: UnOp, operand: Operand| {
        Body::try_new(
            1,
            false,
            locals,
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Unary { op, operand },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::unary_profile_routing".into(),
        )
        .unwrap()
    };

    // Scalar operands stay in Profile v1.
    let not_scalar = unary_body(
        vec![Ty::Bool, Ty::Bool],
        UnOp::Not,
        Operand::Copy { local: 1 },
    );
    assert_eq!(not_scalar.profile_v2_trigger(), None);
    let i32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: true,
    });
    let neg_scalar = unary_body(
        vec![i32_ty.clone(), i32_ty],
        UnOp::Neg,
        Operand::Copy { local: 1 },
    );
    assert_eq!(neg_scalar.profile_v2_trigger(), None);

    // `!copy (_1.1)` on a Profile v1 `(u32, bool)` local: every local type
    // is Profile v1, so only the projected operand can select Profile v2.
    let not_field = unary_body(
        vec![Ty::Bool, Ty::OverflowPair(u32_ity)],
        UnOp::Not,
        Operand::CopyPlace {
            place: Place {
                local: 1,
                projection: vec![PlaceElem::Field {
                    index: 1,
                    ty: Ty::Bool,
                }],
            },
        },
    );
    assert!(!Ty::OverflowPair(u32_ity).is_profile_v2());
    let trigger = not_field
        .profile_v2_trigger()
        .expect("projected operand selects Profile v2");
    assert!(trigger.starts_with("bb0[0]: unary `Not` of "), "{trigger}");
}

#[test]
fn external_stub_body_validates_signature_and_selects_profile_v2() {
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let stub = Body::try_new_external_stub(
        1,
        true,
        vec![u32_ty.clone(), u32_ty.clone()],
        "rust-path-v1::ext_helper".into(),
    )
    .unwrap();
    assert!(stub.is_external());
    assert!(stub.blocks().is_empty());
    assert!(stub.uses_profile_v2());
    let stub_json = serde_json::to_value(&stub).unwrap();
    assert_eq!(stub_json["is_external"], true);

    let normal = Body::try_new(
        0,
        false,
        vec![Ty::Unit],
        vec![Block { statements: vec![], terminator: Terminator::Ret, cleanup: false }],
        "rust-path-v1::portable".into(),
    )
    .unwrap();
    assert!(!normal.is_external());
    let normal_json = serde_json::to_value(&normal).unwrap();
    assert!(normal_json.get("is_external").is_none());

    let prog = Program::try_new(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        vec![normal, stub],
    )
    .unwrap();
    assert_eq!(prog.mir_profile_version(), 2);

    // Reject empty identity, wrong local count, mixed ref/raw-ptr, and
    // `&&int`.
    assert!(
        Body::try_new_external_stub(0, false, vec![Ty::Unit], String::new()).is_err()
    );
    assert!(
        Body::try_new_external_stub(
            1,
            false,
            vec![u32_ty.clone(), u32_ty.clone(), u32_ty.clone()],
            "rust-path-v1::extra_local".into(),
        )
        .is_err()
    );
    let shared_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u32_ty.clone()),
    };
    let raw_ptr = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u32_ty.clone()),
    };
    assert!(
        Body::try_new_external_stub(
            2,
            true,
            vec![u32_ty, shared_ref.clone(), raw_ptr],
            "rust-path-v1::mixed_ref_ptr".into(),
        )
        .is_err()
    );
    let nested_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(shared_ref),
    };
    assert!(
        Body::try_new_external_stub(
            1,
            false,
            vec![Ty::Unit, nested_ref],
            "rust-path-v1::nested_ref".into(),
        )
        .is_err()
    );
}

#[test]
fn tree_borrows_v3_admits_mixed_ref_raw_ptr_and_const_to_mut_cast_while_v2_refuses() {
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let mut_ref_u64 = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(u64_ty.clone()),
    };
    let const_ptr_u64 = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u64_ty.clone()),
    };
    let mut_ptr_u64 = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u64_ty.clone()),
    };
    let shared_ref_u64 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u64_ty.clone()),
    };
    let locals = vec![
        u64_ty.clone(),
        mut_ref_u64,
        const_ptr_u64.clone(),
        mut_ptr_u64.clone(),
        shared_ref_u64,
    ];
    let blocks = vec![Block {
        statements: vec![
            Statement::Assign {
                local: 2,
                value: Rvalue::AddressOf {
                    mutability: Mutability::Shared,
                    place: Place {
                        local: 1,
                        projection: vec![PlaceElem::Deref],
                    },
                },
            },
            Statement::Assign {
                local: 3,
                value: Rvalue::Cast {
                    cast_kind: CastKind::PtrToPtr,
                    operand: Operand::Copy { local: 2 },
                    ty: mut_ptr_u64.clone(),
                },
            },
            Statement::Assign {
                local: 4,
                value: Rvalue::Ref {
                    mutability: Mutability::Shared,
                    place: Place {
                        local: 3,
                        projection: vec![PlaceElem::Deref],
                    },
                },
            },
            Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 4,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                    with_retag: false,
                },
            },
        ],
        terminator: Terminator::Ret,
        cleanup: false,
    }];
    // Default Profile v2 refuses mixed ref+raw locals
    assert!(Body::try_new_with_mode(
        1,
        true,
        locals.clone(),
        blocks.clone(),
        "test::tb_mix".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::NoAliasingV2,
    )
    .is_err());
    // Experimental TreeBorrowsV3 admits and stamps mirProfileVersion = 3
    let tb_body = Body::try_new_with_mode(
        1,
        true,
        locals,
        blocks,
        "test::tb_mix".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::TreeBorrowsV3,
    )
    .unwrap();
    // Program::try_new (NoAliasingV2) must reject TreeBorrowsV3 bodies
    assert!(Program::try_new(
        Scope::Crate {
            excluded_traits: BTreeSet::new(),
        },
        vec![tb_body.clone()],
    )
    .is_err());
    let prog = Program::try_new_with_aliasing_mode(
        Scope::Crate {
            excluded_traits: BTreeSet::new(),
        },
        false,
        PanicStrategy::Unwind,
        false,
        AliasingMode::TreeBorrowsV3,
        vec![tb_body],
    )
    .unwrap();
    assert_eq!(prog.mir_profile_version(), 3);

    // TreeBorrowsV3 also admits structs carrying raw-pointer fields
    // (`WriteBackOnDrop` shape).
    let unalign_ty = Ty::Struct(
        StructTy::try_new(9101, 8, 3, vec![0], vec![u64_ty.clone()]).unwrap(),
    );
    let wb_fields = vec![
        u64_ty.clone(),
        Ty::RawPtr {
            mutability: Mutability::Mut,
            pointee: Box::new(unalign_ty),
        },
    ];
    assert!(StructTy::try_new(9102, 16, 3, vec![0, 8], wb_fields.clone()).is_err());
    let wb_ty = Ty::Struct(
        StructTy::try_new_tb(9102, 16, 3, vec![0, 8], wb_fields).unwrap(),
    );
    assert!(wb_ty.is_supported_tb_local());
    let ref_wb_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(wb_ty),
    };
    assert!(!ref_wb_ty.is_supported_v2_local());
    assert!(ref_wb_ty.is_supported_tb_local());

    // StructTy::try_new_tb refuses Vec/Box fields and raw pointers to them.
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let vec_u8 = Ty::Vec {
        elem: Box::new(u8_ty.clone()),
    };
    let box_u8 = Ty::Box {
        pointee: Box::new(u8_ty),
    };
    assert!(StructTy::try_new_tb(
        9103,
        32,
        3,
        vec![0, 8],
        vec![mut_ptr_u64.clone(), vec_u8.clone()],
    )
    .is_err());
    assert!(StructTy::try_new_tb(
        9104,
        8,
        3,
        vec![0],
        vec![Ty::RawPtr {
            mutability: Mutability::Mut,
            pointee: Box::new(box_u8),
        }],
    )
    .is_err());

    // TreeBorrowsV3 refuses mixing a Vec/Box-bearing struct (or ref to it)
    // with any non-fake raw-pointer local, both on bodies and stubs.
    let s_with_vec = Ty::Struct(
        StructTy::try_new(
            9105,
            32,
            3,
            vec![0, 8],
            vec![u64_ty, vec_u8.clone()],
        )
        .unwrap(),
    );
    assert!(Body::try_new_with_mode(
        1,
        true,
        vec![
            Ty::Unit,
            Ty::Ref {
                mutability: Mutability::Mut,
                pointee: Box::new(s_with_vec),
            },
            mut_ptr_u64.clone(),
        ],
        vec![Block {
            statements: vec![],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "test::tb_heap_raw_mix".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::TreeBorrowsV3,
    )
    .is_err());
    assert!(Body::try_new_external_stub_with_mode(
        2,
        true,
        vec![
            Ty::Unit,
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(vec_u8),
            },
            mut_ptr_u64,
        ],
        "test::tb_stub_heap_raw_mix".into(),
        AliasingMode::TreeBorrowsV3,
    )
    .is_err());
}

#[test]
fn tree_borrows_tb_pointee_admission_recurses_into_freeze_aggregates() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let u64_ity = IntTy { width: IntWidth::I64, signed: false };
    let u64_ty = Ty::Int(u64_ity);
    let raw = |mutability, pointee: Ty| Ty::RawPtr { mutability, pointee: Box::new(pointee) };
    let mut_ref = |pointee: Ty| Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(pointee) };
    let const_u8 = raw(Mutability::Shared, u8_ty.clone());
    let mut_u8 = raw(Mutability::Mut, u8_ty.clone());

    // `BitReader { ptr, end, bits }` and `Window { reader, pos }`.
    let reader = Ty::Struct(
        StructTy::try_new_tb(
            9201,
            24,
            3,
            vec![0, 8, 16],
            vec![const_u8.clone(), const_u8.clone(), u64_ty.clone()],
        )
        .unwrap(),
    );
    let window = Ty::Struct(
        StructTy::try_new_tb(9202, 32, 3, vec![0, 24], vec![reader.clone(), u64_ty.clone()])
            .unwrap(),
    );
    let readers = Ty::Struct(
        StructTy::try_new_tb(
            9203,
            48,
            3,
            vec![0],
            vec![Ty::Array { elem: Box::new(reader.clone()), len: 2 }],
        )
        .unwrap(),
    );
    for ty in [&reader, &window, &readers] {
        assert!(ty.is_supported_tb_local());
        assert!(mut_ref(ty.clone()).is_supported_tb_local());
        assert!(raw(Mutability::Mut, ty.clone()).is_supported_tb_local());
    }
    assert!(!mut_ref(window.clone()).is_supported_v2_local());

    // `Option<*const u8>`-shaped payload enum fields.
    let opt_ptr = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            9204,
            false,
            16,
            3,
            u64_ity,
            vec![0, 1],
            0,
            u64_ity,
            (0, 1),
            AdtTagEncoding::Direct,
            vec![
                Ty::Struct(StructTy::try_new(9205, 16, 3, vec![], vec![]).unwrap()),
                Ty::Struct(
                    StructTy::try_new_tb(9206, 16, 3, vec![8], vec![const_u8.clone()]).unwrap(),
                ),
            ],
        )
        .unwrap(),
    ));
    assert!(!opt_ptr.is_owned_data());
    assert!(opt_ptr.is_supported_tb_struct_field());

    // Two-level raw-pointer slots are admitted; three levels are not.
    assert!(mut_ref(const_u8.clone()).is_supported_tb_local());
    assert!(raw(Mutability::Mut, mut_u8.clone()).is_supported_tb_local());
    assert!(!raw(Mutability::Mut, raw(Mutability::Mut, mut_u8.clone())).is_supported_tb_local());

    // A nested struct containing an `UnsafeCell` or atomic is refused.
    let celled = Ty::Struct(
        StructTy::try_new_tb(
            9207,
            16,
            3,
            vec![0, 8],
            vec![const_u8.clone(), Ty::UnsafeCell { inner: Box::new(u8_ty.clone()) }],
        )
        .unwrap(),
    );
    assert!(celled.has_interior_mutability_tb());
    assert!(!celled.is_supported_tb_struct_field());
    let atomic_field = Ty::Atomic { inner: Box::new(u64_ty.clone()) };
    assert!(atomic_field.has_interior_mutability_tb());
    // Under Tree Borrows capture lowers `UnsafeCell<T>` to a synthetic
    // struct, which also counts as interior mutability.
    let tb_cell = Ty::Struct(
        StructTy::try_new_synthetic(
            "anneal:adt:v1:core::cell::UnsafeCell<u8>".into(),
            1,
            0,
            vec![0],
            vec![u8_ty.clone()],
        )
        .unwrap(),
    );
    assert!(tb_cell.has_interior_mutability_tb());
    let tb_celled = Ty::Struct(
        StructTy::try_new_tb(9210, 16, 3, vec![0, 8], vec![const_u8.clone(), tb_cell]).unwrap(),
    );
    assert!(tb_celled.is_supported_tb_struct());
    assert!(!tb_celled.is_supported_tb_struct_field());
    assert!(StructTy::try_new_tb(9208, 16, 3, vec![0], vec![celled]).is_err());
}

#[test]
fn tree_borrows_admits_reference_fields_and_ref_ref_locals() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let u64_ity = IntTy { width: IntWidth::I64, signed: false };
    let u64_ty = Ty::Int(u64_ity);
    let mut_ref = |pointee: Ty| Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(pointee) };
    let shared_ref =
        |pointee: Ty| Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pointee) };
    let raw = |mutability, pointee: Ty| Ty::RawPtr { mutability, pointee: Box::new(pointee) };

    // `gz_header { done: i32 }`-like plain pointee and a
    // `State<'a> { head: Option<&'a mut gz_header>, msg: &'static str }`-like
    // struct whose `head` is the payload enum that `Option<&mut T>` lowers to
    // under Tree Borrows.
    let header = Ty::Struct(StructTy::try_new(9301, 8, 3, vec![0], vec![u64_ty.clone()]).unwrap());
    let opt_head = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            9302,
            false,
            8,
            3,
            u64_ity,
            vec![0, 1],
            0,
            u64_ity,
            (0, 1),
            AdtTagEncoding::Niche { untagged: 1, first: 0, last: 0, start: 0 },
            vec![
                Ty::Struct(StructTy::try_new(9303, 8, 3, vec![], vec![]).unwrap()),
                Ty::Struct(
                    StructTy::try_new_tb(9304, 8, 3, vec![0], vec![mut_ref(header.clone())])
                        .unwrap(),
                ),
            ],
        )
        .unwrap(),
    ));
    assert!(opt_head.is_supported_tb_struct_field());
    assert!(opt_head.is_supported_tb_local());
    assert!(mut_ref(opt_head.clone()).is_supported_tb_local());
    let state = Ty::Struct(
        StructTy::try_new_tb(
            9305,
            24,
            3,
            vec![0, 8],
            vec![opt_head.clone(), shared_ref(Ty::Str)],
        )
        .unwrap(),
    );
    // `InflateStream<'a> { state: &'a mut State<'a>, avail_in: u64 }`.
    let stream = Ty::Struct(
        StructTy::try_new_tb(9306, 16, 3, vec![0, 8], vec![mut_ref(state.clone()), u64_ty.clone()])
            .unwrap(),
    );
    for ty in [&state, &stream] {
        assert!(ty.is_supported_tb_local());
        assert!(mut_ref(ty.clone()).is_supported_tb_local());
        assert!(raw(Mutability::Mut, ty.clone()).is_supported_tb_local());
        assert!(!mut_ref(ty.clone()).is_supported_v2_local());
    }

    // Two-level reference slots (`&mut &mut T`, `& &mut [u8]`) are admitted;
    // three levels and references to raw pointers stored in fields are not.
    assert!(mut_ref(mut_ref(u8_ty.clone())).is_supported_tb_local());
    assert!(shared_ref(mut_ref(Ty::Slice { elem: Box::new(u8_ty.clone()) })).is_supported_tb_local());
    assert!(!mut_ref(mut_ref(mut_ref(u8_ty.clone()))).is_supported_tb_local());
    assert!(!mut_ref(raw(Mutability::Mut, u8_ty.clone())).is_supported_tb_struct_field());
    assert!(!mut_ref(mut_ref(u8_ty.clone())).is_supported_tb_struct_field());

    // A reference field to a `!Freeze` pointee, or to a pointee owning a heap
    // buffer, is refused.
    let cell = Ty::UnsafeCell { inner: Box::new(u8_ty.clone()) };
    assert!(!shared_ref(cell).is_supported_tb_struct_field());
    let tb_cell = Ty::Struct(
        StructTy::try_new_synthetic(
            "anneal:adt:v1:core::cell::UnsafeCell<u8>".into(),
            1,
            0,
            vec![0],
            vec![u8_ty.clone()],
        )
        .unwrap(),
    );
    assert!(!shared_ref(tb_cell).is_supported_tb_struct_field());
    let vec_u8 = Ty::Vec { elem: Box::new(u8_ty.clone()) };
    assert!(!shared_ref(vec_u8).is_supported_tb_struct_field());
}

#[test]
fn program_rejects_dyn_trait_body_and_vtable_call_with_zero_matching_vtables() {
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let dyn_ref_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::DynTrait { trait_id: 0 }),
    };
    let dyn_meta_ty = Ty::DynMetadata { trait_id: 1 };

    let passthrough_body = Body::try_new(
        1,
        false,
        vec![Ty::Unit, dyn_ref_ty.clone()],
        vec![Block { statements: vec![], terminator: Terminator::Ret, cleanup: false }],
        "rust-path-v1::dyn_passthrough".into(),
    )
    .unwrap();
    let err = Program::try_new_with_options_and_vtables(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        false,
        PanicStrategy::Unwind,
        false,
        vec![passthrough_body],
        Vec::new(),
    )
    .expect_err("dynTrait body with empty vtables must be rejected");
    assert!(
        err.contains("zero matching vtable descriptors"),
        "unexpected error: {err}"
    );

    let vtable_call_body = Body::try_new(
        1,
        false,
        vec![u32_ty.clone(), dyn_ref_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::VtableCall {
                    trait_id: 0,
                    slot_idx: 3,
                    args: vec![Operand::Copy { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
        ],
        "rust-path-v1::dyn_vtable_call".into(),
    )
    .unwrap();
    let err = Program::try_new_with_options_and_vtables(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        false,
        PanicStrategy::Unwind,
        false,
        vec![vtable_call_body.clone()],
        Vec::new(),
    )
    .expect_err("VtableCall with empty vtables must be rejected");
    assert!(
        err.contains("zero matching vtable descriptors"),
        "unexpected error: {err}"
    );

    // Non-empty vtables for trait 0 still must reject a body referencing
    // DynMetadata for trait 1 (missing trait_id).
    let callee_body = Body::try_new_with_callees_abi_and_vtables(
        1,
        false,
        vec![
            u32_ty.clone(),
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(u32_ty.clone()),
            },
        ],
        vec![Block { statements: vec![], terminator: Terminator::Ret, cleanup: false }],
        "rust-path-v1::impl_u32_f".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        vec![VTableDesc {
            trait_id: 0,
            concrete_ty: u32_ty.clone(),
            size: 4,
            align_log2: 2,
            methods: vec![VTableMethodEntry {
                slot_idx: 3,
                callee: 0,
                requires_mut: false,
            }],
        }],
    )
    .unwrap();
    let vt0 = callee_body.vtables().to_vec();
    let meta_body = Body::try_new_with_callees_abi_and_vtables(
        1,
        false,
        vec![Ty::Unit, dyn_meta_ty],
        vec![Block { statements: vec![], terminator: Terminator::Ret, cleanup: false }],
        "rust-path-v1::dyn_meta_missing".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        vt0.clone(),
    )
    .unwrap();
    let err = Program::try_new_with_options_and_vtables(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        false,
        PanicStrategy::Unwind,
        false,
        vec![callee_body.clone(), meta_body],
        vt0.clone(),
    )
    .expect_err("DynMetadata for missing trait_id must be rejected");
    assert!(
        err.contains("dyn trait 1") && err.contains("zero matching vtable descriptors"),
        "unexpected error: {err}"
    );

    // Positive control: once trait 0 has a matching VTableDesc, the
    // VtableCall program is admitted.
    let vtable_call_with_vt = Body::try_new_with_callees_abi_and_vtables(
        1,
        false,
        vec![u32_ty, dyn_ref_ty],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::VtableCall {
                    trait_id: 0,
                    slot_idx: 3,
                    args: vec![Operand::Copy { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
                cleanup: false,
            },
            Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
        ],
        "rust-path-v1::dyn_vtable_call_ok".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        vt0.clone(),
    )
    .unwrap();
    Program::try_new_with_options_and_vtables(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        false,
        PanicStrategy::Unwind,
        false,
        vec![callee_body, vtable_call_with_vt],
        vt0,
    )
    .expect("VtableCall with matching VTableDesc should succeed");

    // Uninhabited concrete types (`Never`, `[Never; 1]`, `Box<Never>`) must be
    // rejected as vtable descriptors so uninhabited impls cannot produce a
    // vacuously uninhabited `ValidEntryArgsV2` domain.
    for (concrete_ty, size, align_log2) in [
        (Ty::Never, 0usize, 0u32),
        (Ty::Array { elem: Box::new(Ty::Never), len: 1 }, 0usize, 0u32),
        (Ty::Box { pointee: Box::new(Ty::Never) }, 8usize, 3u32),
    ] {
        assert!(
            !concrete_ty.is_inhabited_v2(),
            "{concrete_ty:?} must be uninhabited"
        );
        assert!(
            !concrete_ty.is_dyn_v2_concrete_ty(),
            "{concrete_ty:?} must be refused as a dyn concrete type"
        );
        let vt_uninhabited = vec![VTableDesc {
            trait_id: 0,
            concrete_ty,
            size,
            align_log2,
            methods: vec![],
        }];
        let bad_body = Body::try_new_with_callees_abi_and_vtables(
            1,
            false,
            vec![
                Ty::Unit,
                Ty::Ref {
                    mutability: Mutability::Shared,
                    pointee: Box::new(Ty::DynTrait { trait_id: 0 }),
                },
            ],
            vec![Block { statements: vec![], terminator: Terminator::Ret, cleanup: false }],
            "rust-path-v1::uninhabited_dyn".into(),
            BTreeSet::new(),
            AbiKind::Rust,
            vt_uninhabited.clone(),
        )
        .unwrap();
        assert!(
            Program::try_new_with_options_and_vtables(
                Scope::Crate { excluded_traits: BTreeSet::new() },
                false,
                PanicStrategy::Unwind,
                false,
                vec![bad_body],
                vt_uninhabited,
            )
            .is_err(),
            "uninhabited VTableDesc must be rejected by Program::try_new_with_options_and_vtables"
        );
    }
}
/// A `Call` to an `unsafe fn` callee selects Profile v2 even when every body
/// is otherwise within Profile v1: Profile v1 (`callsAdmitted`) refuses the
/// call, while Profile v2 (`bodyCallAdmittedV2` + `CallSiteSafetyV2`) and
/// Profile v3 (`bodyCallAdmittedTb` + `CallSiteSafetyTbWith`) admit it.
#[test]
fn call_to_unsafe_callee_selects_profile_v2() {
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let callee = |is_unsafe: bool| {
        Body::try_new(
            1,
            is_unsafe,
            vec![u64_ty.clone(), u64_ty.clone()],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::Copy { local: 1 },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            "rust-path-v1::callee".into(),
        )
        .unwrap()
    };
    let caller = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), u64_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::Call {
                    callee: 0,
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
        "rust-path-v1::caller".into(),
    )
    .unwrap();
    assert_eq!(caller.profile_v2_trigger(), None);
    assert_eq!(callee(true).profile_v2_trigger(), None);

    let scope = || Scope::Crate { excluded_traits: BTreeSet::new() };
    let safe = Program::try_new(scope(), vec![callee(false), caller.clone()]).unwrap();
    assert_eq!(safe.mir_profile_version(), 1);
    let unsafe_callee = Program::try_new(scope(), vec![callee(true), caller.clone()]).unwrap();
    assert_eq!(unsafe_callee.mir_profile_version(), 2);
    // An `unsafe fn` body that no body calls does not select Profile v2.
    let uncalled = Program::try_new(scope(), vec![callee(true)]).unwrap();
    assert_eq!(uncalled.mir_profile_version(), 1);
    // Explicit Tree Borrows Profile v3 remains version 3 with an unsafe callee.
    let tb_unsafe = Program::try_new_with_aliasing_mode(
        scope(),
        false,
        PanicStrategy::Unwind,
        false,
        AliasingMode::TreeBorrowsV3,
        vec![callee(true), caller],
    )
    .unwrap();
    assert_eq!(tb_unsafe.mir_profile_version(), 3);
}

#[test]
fn tree_borrows_v3_unsafecell_ops_and_tb_local_facts() {
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });
    let uc_ty = Ty::Struct(
        StructTy::try_new_synthetic(
            "anneal:adt:v1:core::cell::UnsafeCell<u32>".into(),
            4,
            2,
            vec![0],
            vec![u32_ty.clone()],
        )
        .unwrap(),
    );
    let cell_ty = Ty::Struct(
        StructTy::try_new_synthetic(
            "anneal:adt:v1:core::cell::Cell<u32>".into(),
            4,
            2,
            vec![0],
            vec![uc_ty.clone()],
        )
        .unwrap(),
    );
    let ref_uc = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(uc_ty.clone()),
    };
    let mut_ptr_u32 = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u32_ty.clone()),
    };
    let blocks = vec![
        Block {
            statements: vec![],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::UnsafeCellGet {
                    inner: u32_ty.clone(),
                },
                args: vec![Operand::Copy { local: 1 }],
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
    ];
    // Profile v2 rejects UnsafeCell CoreCallOps.
    assert!(Body::try_new_with_mode(
        1,
        false,
        vec![mut_ptr_u32.clone(), ref_uc.clone()],
        blocks.clone(),
        "test::uc_get_v2_refused".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::NoAliasingV2,
    )
    .is_err());

    // TreeBorrowsV3 admits UnsafeCellGet + TbLocalFacts and renders
    // tbProgramMeta.
    let facts = crate::ir::TbLocalFacts {
        is_freeze: false,
        is_unpin: true,
        is_unsafe_unpin: true,
        freeze_spans: vec![crate::ir::TbFreezeSpan {
            offset: 0,
            size: 4,
            frozen: false,
        }],
        is_dyn_trait: false,
    };
    let body = Body::try_new_with_mode(
        1,
        false,
        vec![mut_ptr_u32, ref_uc],
        blocks,
        "test::uc_get_v3_ok".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::TreeBorrowsV3,
    )
    .unwrap()
    .with_tb_local_facts(vec![(1, facts.clone())])
    .unwrap();
    assert_eq!(body.tb_local_facts().len(), 1);

    // Rejects duplicate or out-of-bounds local indices in tb_local_facts.
    assert!(body.clone().with_tb_local_facts(vec![(9, facts.clone())]).is_err());
    assert!(body
        .clone()
        .with_tb_local_facts(vec![(1, facts.clone()), (1, facts.clone())])
        .is_err());

    // Profile v2 body rejects non-empty tb_local_facts.
    let v2_body = Body::try_new_with_mode(
        1,
        false,
        vec![u32_ty.clone(), u32_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 1 },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "test::v2_plain".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::NoAliasingV2,
    )
    .unwrap();
    assert!(v2_body.clone().with_tb_local_facts(vec![(1, facts)]).is_err());

    let prog_v3 = Program::try_new_with_aliasing_mode(
        Scope::SelectedUnit {
            roots: BTreeSet::from(["test::uc_get_v3_ok".into()]),
            instantiations: BTreeSet::new(),
        },
        false,
        PanicStrategy::Unwind,
        false,
        AliasingMode::TreeBorrowsV3,
        vec![body],
    )
    .unwrap();
    let rendered_v3 = crate::lean::render(&prog_v3);
    assert!(rendered_v3.contains("public import Trusted.MirSemantics.State"), "{rendered_v3}");
    let body0_section = rendered_v3
        .split("def program :")
        .next()
        .expect("body_0 section before program");
    assert!(
        body0_section.contains("tbMeta := { localFacts := [(1, { isFreeze := false,"),
        "{body0_section}"
    );
    assert!(rendered_v3.contains("def tbProgramMeta : Trusted.MirSemantics.TbProgramMeta :="), "{rendered_v3}");
    assert!(rendered_v3.contains("isFreeze := false"), "{rendered_v3}");
    assert!(rendered_v3.contains("CoreCallOp.unsafeCellGet"), "{rendered_v3}");

    // Profile v2 rendering stays free of State import, Body.tbMeta, and
    // tbProgramMeta.
    let prog_v2 = Program::try_new_with_aliasing_mode(
        Scope::SelectedUnit {
            roots: BTreeSet::from(["test::v2_plain".into()]),
            instantiations: BTreeSet::new(),
        },
        false,
        PanicStrategy::Unwind,
        false,
        AliasingMode::NoAliasingV2,
        vec![v2_body],
    )
    .unwrap();
    let rendered_v2 = crate::lean::render(&prog_v2);
    assert!(!rendered_v2.contains("Trusted.MirSemantics.State"), "{rendered_v2}");
    assert!(!rendered_v2.contains("tbMeta :="), "{rendered_v2}");
    assert!(!rendered_v2.contains("tbProgramMeta"), "{rendered_v2}");

    // Cell::get also requires TreeBorrowsV3.
    let ref_cell = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(cell_ty),
    };
    let cell_blocks = vec![
        Block {
            statements: vec![],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::CellGet {
                    inner: u32_ty.clone(),
                },
                args: vec![Operand::Copy { local: 1 }],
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
    ];
    assert!(Body::try_new_with_mode(
        1,
        false,
        vec![u32_ty.clone(), ref_cell.clone()],
        cell_blocks.clone(),
        "test::cell_get_v2".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::NoAliasingV2,
    )
    .is_err());
    assert!(Body::try_new_with_mode(
        1,
        false,
        vec![u32_ty, ref_cell],
        cell_blocks,
        "test::cell_get_v3".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::TreeBorrowsV3,
    )
    .is_ok());
}

#[test]
fn tree_borrows_v3_admits_intrinsics_in_mixed_ref_and_raw_ptr_body() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let ref_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    let const_u8 = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty.clone()),
    };
    let mut_u8 = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty.clone()),
    };
    let locals = vec![Ty::Unit, ref_slice, const_u8, mut_u8, usize_ty, Ty::Bool];
    let blocks = vec![Block {
        statements: vec![
            Statement::IntrinsicAssume {
                cond: Operand::Copy { local: 5 },
            },
            Statement::IntrinsicCopyNonoverlapping {
                elem: u8_ty,
                src: Operand::Copy { local: 2 },
                dst: Operand::Copy { local: 3 },
                count: Operand::Copy { local: 4 },
            },
        ],
        terminator: Terminator::Ret,
        cleanup: false,
    }];

    assert!(Body::try_new_with_mode(
        5,
        true,
        locals.clone(),
        blocks.clone(),
        "test::tb_mixed_intrinsics".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::NoAliasingV2,
    )
    .is_err());

    let tb_body = Body::try_new_with_mode(
        5,
        true,
        locals,
        blocks,
        "test::tb_mixed_intrinsics".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::TreeBorrowsV3,
    )
    .unwrap();
    let prog = Program::try_new_with_aliasing_mode(
        Scope::Crate {
            excluded_traits: BTreeSet::new(),
        },
        false,
        PanicStrategy::Abort,
        false,
        AliasingMode::TreeBorrowsV3,
        vec![tb_body],
    )
    .unwrap();
    assert_eq!(prog.mir_profile_version(), 3);
}

#[test]
fn profile_v2_reify_fn_ptr_unsafe_cast_const_and_call_indirect_validation() {
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });
    let fn_def_ty = Ty::FnDef { id: 11 };
    let fn_ptr_ty = Ty::FnPtr { id: 22 };
    let unsafe_fn_ptr_ty = Ty::FnPtr { id: 23 };

    let callee = Body::try_new(
        1,
        false,
        vec![u32_ty.clone(), u32_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 1 },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::indirect_callee".into(),
    )
    .unwrap();

    // Valid body exercising ReifyFnPtr, CastKind::UnsafeFnPointer,
    // ConstLit::FnPtr, and Terminator::CallIndirect.
    let valid_caller = Body::try_new(
        1,
        false,
        vec![
            u32_ty.clone(),
            u32_ty.clone(),
            fn_def_ty.clone(),
            fn_ptr_ty.clone(),
            unsafe_fn_ptr_ty.clone(),
            fn_ptr_ty.clone(),
        ],
        vec![
            Block {
                statements: vec![
                    Statement::Assign {
                        local: 2,
                        value: Rvalue::Use {
                            operand: Operand::Constant {
                                ty: fn_def_ty.clone(),
                                lit: ConstLit::ZeroSized,
                            },
                            with_retag: false,
                        },
                    },
                    Statement::Assign {
                        local: 3,
                        value: Rvalue::ReifyFnPtr {
                            callee: 0,
                            operand: Operand::Copy { local: 2 },
                            ty: fn_ptr_ty.clone(),
                        },
                    },
                    Statement::Assign {
                        local: 4,
                        value: Rvalue::Cast {
                            cast_kind: CastKind::UnsafeFnPointer,
                            operand: Operand::Copy { local: 3 },
                            ty: unsafe_fn_ptr_ty.clone(),
                        },
                    },
                    Statement::Assign {
                        local: 5,
                        value: Rvalue::Use {
                            operand: Operand::Constant {
                                ty: fn_ptr_ty.clone(),
                                lit: ConstLit::FnPtr { callee: 0 },
                            },
                            with_retag: false,
                        },
                    },
                ],
                terminator: Terminator::CallIndirect {
                    abi: AbiKind::Rust,
                    func: Operand::Copy { local: 4 },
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
        "rust-path-v1::indirect_caller".into(),
    )
    .unwrap();

    let prog = Program::try_new(
        Scope::Crate {
            excluded_traits: BTreeSet::new(),
        },
        vec![callee.clone(), valid_caller],
    )
    .unwrap();
    assert_eq!(prog.mir_profile_version(), 2);

    // Invalid: ReifyFnPtr with out-of-bounds callee fails Program::try_new.
    let oob_reify_caller = Body::try_new(
        0,
        false,
        vec![fn_ptr_ty.clone(), fn_def_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::ReifyFnPtr {
                    callee: 99,
                    operand: Operand::Copy { local: 1 },
                    ty: fn_ptr_ty.clone(),
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::oob_reify".into(),
    )
    .unwrap();
    let err = Program::try_new(
        Scope::Crate {
            excluded_traits: BTreeSet::new(),
        },
        vec![callee.clone(), oob_reify_caller],
    )
    .unwrap_err();
    assert!(err.contains("out of bounds"), "{err}");

    // Invalid: ConstLit::FnPtr with non-FnPtr constant type fails
    // Body::try_new.
    let bad_const_ty = Body::try_new(
        0,
        false,
        vec![u32_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Constant {
                        ty: u32_ty.clone(),
                        lit: ConstLit::FnPtr { callee: 0 },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::bad_const_fnptr".into(),
    )
    .unwrap_err();
    assert!(bad_const_ty.contains("Scalar"), "{bad_const_ty}");

    // Invalid: CallIndirect with non-FnPtr callee operand fails Body::try_new.
    let bad_call_callee = Body::try_new(
        1,
        false,
        vec![u32_ty.clone(), u32_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CallIndirect {
                    abi: AbiKind::Rust,
                    func: Operand::Copy { local: 1 },
                    args: vec![],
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
        "rust-path-v1::bad_call_indirect_callee".into(),
    )
    .unwrap_err();
    assert!(bad_call_callee.contains("FnPtr"), "{bad_call_callee}");

    // Invalid: UnsafeFnPointer cast from non-FnPtr fails Body::try_new.
    let bad_unsafe_cast = Body::try_new(
        1,
        false,
        vec![unsafe_fn_ptr_ty.clone(), u32_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Cast {
                    cast_kind: CastKind::UnsafeFnPointer,
                    operand: Operand::Copy { local: 1 },
                    ty: unsafe_fn_ptr_ty,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "rust-path-v1::bad_unsafe_fn_ptr_cast".into(),
    )
    .unwrap_err();
    assert!(bad_unsafe_cast.contains("FnPtr"), "{bad_unsafe_cast}");

    // Valid: CallIndirect with non-unwinding `extern "C"` and `extern "system"`
    // ABIs.
    for (abi, name, expected_lean_abi) in [
        (AbiKind::C { unwind: false }, "c_indirect", "(Trusted.MirAst.CallAbi.c false)"),
        (
            AbiKind::System { unwind: false },
            "sys_indirect",
            "(Trusted.MirAst.CallAbi.system false)",
        ),
    ] {
        let ffi_caller = Body::try_new(
            2,
            false,
            vec![u32_ty.clone(), fn_ptr_ty.clone(), u32_ty.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CallIndirect {
                        abi,
                        func: Operand::Copy { local: 1 },
                        args: vec![Operand::Copy { local: 2 }],
                        dst: 0,
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
            ],
            format!("rust-path-v1::{name}"),
        )
        .unwrap();
        let prog = Program::try_new(
            Scope::Crate { excluded_traits: BTreeSet::new() },
            vec![ffi_caller],
        )
        .unwrap();
        let lean = crate::lean::render(&prog);
        assert!(lean.contains(expected_lean_abi), "{lean}");
    }

    // Invalid: CallIndirect with unwinding foreign ABIs (`C-unwind` /
    // `system-unwind`) fails Body::try_new fail-closed.
    for abi in [AbiKind::C { unwind: true }, AbiKind::System { unwind: true }] {
        let err = Body::try_new(
            2,
            false,
            vec![u32_ty.clone(), fn_ptr_ty.clone(), u32_ty.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CallIndirect {
                        abi,
                        func: Operand::Copy { local: 1 },
                        args: vec![Operand::Copy { local: 2 }],
                        dst: 0,
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block { statements: vec![], terminator: Terminator::Ret, cleanup: false },
            ],
            "rust-path-v1::bad_unwinding_indirect".into(),
        )
        .unwrap_err();
        assert!(err.contains("unwinding foreign ABI"), "{err}");
    }
}

#[test]
fn tree_borrows_v3_body_tb_meta_emission_positive_and_negative() {
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let pair_ty = Ty::Struct(
        StructTy::try_new_synthetic(
            "anneal:adt:v1:test::MixedPair".into(),
            8,
            2,
            vec![0, 4],
            vec![u32_ty.clone(), u32_ty.clone()],
        )
        .unwrap(),
    );
    let ref_pair = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ty) };
    let ref_u32 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u32_ty.clone()) };
    let span_facts = crate::ir::TbLocalFacts {
        is_freeze: false,
        is_unpin: true,
        is_unsafe_unpin: true,
        freeze_spans: vec![
            crate::ir::TbFreezeSpan { offset: 0, size: 4, frozen: true },
            crate::ir::TbFreezeSpan { offset: 4, size: 4, frozen: false },
        ],
        is_dyn_trait: false,
    };
    let cell_facts = crate::ir::TbLocalFacts {
        is_freeze: false,
        is_unpin: true,
        is_unsafe_unpin: true,
        freeze_spans: Vec::new(),
        is_dyn_trait: false,
    };
    let non_freeze_body = Body::try_new_with_mode(
        1,
        false,
        vec![u32_ty.clone(), ref_pair],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Deref,
                                PlaceElem::Field { index: 0, ty: u32_ty.clone() },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "test::tb_meta_non_freeze".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::TreeBorrowsV3,
    )
    .unwrap()
    .with_tb_local_facts(vec![(1, span_facts)])
    .unwrap()
    .with_tb_struct_field_facts(vec![((7, 1), cell_facts)])
    .unwrap();

    let freeze_body = Body::try_new_with_mode(
        1,
        false,
        vec![u32_ty.clone(), ref_u32],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        "test::tb_meta_freeze".into(),
        BTreeSet::new(),
        AbiKind::Rust,
        AliasingMode::TreeBorrowsV3,
    )
    .unwrap();

    let prog = Program::try_new_with_aliasing_mode(
        Scope::SelectedUnit {
            roots: BTreeSet::from(["test::tb_meta_non_freeze".into(), "test::tb_meta_freeze".into()]),
            instantiations: BTreeSet::new(),
        },
        false,
        PanicStrategy::Abort,
        false,
        AliasingMode::TreeBorrowsV3,
        vec![non_freeze_body, freeze_body],
    )
    .unwrap();

    let rendered = crate::lean::render(&prog);
    let body0_start = rendered.find("def body_0 : Trusted.MirAst.Body :=").expect("body_0");
    let body1_start = rendered.find("def body_1 : Trusted.MirAst.Body :=").expect("body_1");
    let prog_start = rendered.find("def program : Trusted.MirAst.Program :=").expect("program");
    let body0 = &rendered[body0_start..body1_start];
    let body1 = &rendered[body1_start..prog_start];

    // Positive: `!Freeze` body embeds `tbMeta` directly on `Body` with both
    // `localFacts` (including per-byte `freezeSpans`) and `structFieldFacts`.
    assert!(body0.contains("tbMeta := { localFacts := [(1, { isFreeze := false,"), "{body0}");
    assert!(
        body0.contains(
            "freezeSpans := [{ offset := 0, size := 4, frozen := true }, \
             { offset := 4, size := 4, frozen := false }]"
        ),
        "{body0}"
    );
    assert!(body0.contains("structFieldFacts := [((7, 1), { isFreeze := false,"), "{body0}");

    // Negative: ordinary `Freeze` body omits `tbMeta` (using default
    // `{ localFacts := [] }`).
    assert!(!body1.contains("tbMeta :="), "{body1}");

    // Sharded capture emits `Body.tbMeta` inside `Captured.Shard_000` while
    // importing only `Trusted.MirAst`.
    let shard = crate::lean::render_shard_module(0, prog.bodies());
    assert!(shard.contains("public import Trusted.MirAst\n"), "{shard}");
    assert!(!shard.contains("Trusted.MirSemantics.State"), "{shard}");
    assert!(shard.contains("tbMeta := { localFacts := [(1, { isFreeze := false,"), "{shard}");
    assert!(shard.contains("structFieldFacts := [((7, 1), { isFreeze := false,"), "{shard}");
}
