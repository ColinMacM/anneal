// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure, I/O-free concrete Rust evaluator and pre-proof counterexample stepper
//! for MIR IR captured by `anneal-rustc-capture` (schema version 5, Profile v1
//! and Profile v2).
//!
//! Semantics align with `Trusted.MirSemantics`:
//! - Profile v1 executes scalar, enum, and overflow-pair bodies with
//!   multi-frame intra-crate `Call` (refusing `unsafe fn` callees) and pinned
//!   `core::num` `SysrootCall` frames.
//! - Profile v2 executes multi-frame pointer, reference, slice, heap,
//!   `RangeTo`/`RangeFrom`, `CoreCall`, `Assert`, `Drop`, and single-level
//!   `PartialTuple` bodies over explicit `CallerMemory`.
//! - Byte-level memory reads and writes (`MemoryState::{read_bytes,
//!   write_bytes, write_uninit}`) always resolve `alloc_id` first and check
//!   alignment even at size 0, matching `Trusted.MirSemantics.Memory`.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod counterexample;
pub mod eval;
pub mod ir;
pub mod memory;
pub mod ops;
pub mod panic_repro;
pub mod value;

pub use counterexample::{
    Counterexample, PROTOCOL_BOUNDARY_SLICE_LENS, ProbeConfig, ProbeReport, TraceLocation,
    probe_body, probe_body_with_policy, trace_location,
};
pub use eval::{
    CallReturnTarget, CoreCallOutcome, EvalConfig, EvalProfile, FrameState, LocalSlot,
    MachineState, Outcome, Query, StepEvent, StepOutcome, StepTrace, TerminalOut,
    body_call_admitted_v2, body_has_nested_ref_signature_v2, body_mixes_refs_and_raw_ptrs_v2,
    drop_glue_v2, eval_body, eval_body_auto, eval_body_by_identity, eval_body_with_caller_mem,
    eval_body_with_config, eval_body_with_query, exec_core_call_op,
    exec_core_call_with_mem_outcome, is_drop_handle_ref_v2, is_undefined_fault, sysroot_num_bin_op,
    sysroot_num_body, validate_body_entry, validate_body_in_program, validate_program_config,
};
pub use ir::{
    AdtEnumLayout, AdtEnumTy, AdtTagEncoding, AggregateKind, AssertKind, BinOp, Block, Body,
    CAPTURE_SCHEMA_VERSION, CallVia, CaptureInput, CastKind, ConstLit, CoreCallOp, EnumTagRepr,
    EnumTy, FloatWidth, Instantiation, IntTy, IntWidth, Manifest, Mutability, Operand,
    PanicStrategy, Place, Program, ProjectionElem, RodataByte, Rvalue, Scope, SimdElemTy,
    Statement, StdlibCrate, StructLayout, StructTy, SysrootNumKind, SysrootNumOp, Terminator, Ty,
    UnOp, UnwindAction,
};
pub use memory::{
    Allocation, CallerMemory, ISIZE_MAX_BYTES, LayoutData, MAX_HOST_ALLOC_BYTES,
    MAX_HOST_DECODE_NODES, MAX_HOST_ZST_ARRAY_ELEMS, MemPlace, MemoryState, RefAccessSpan,
    STRUCT_SIZE_BOUND, TargetEndian, VEC_CAP_OFFSET_V2, VEC_LEN_OFFSET_V2, VEC_NONE_NICHE_V2,
    VEC_PTR_OFFSET_V2, box_pointee_valid_in_mem, dangling_aligned, decode_val, deinit_indirect,
    encode_val, eval_const_lit, has_escaping_rodata_ptr, heap_buf_valid_in_mem, int_layout,
    is_ref_enum_ty_v2, is_slice_all_init, layout_of_ty, load_indirect, offset_is_aligned,
    overflow_pair_layout, owned_heap_buf_valid_in_mem, owned_tree_ok_v2, owned_valid_in_mem,
    ptr_add_in_mem, read_ptr_prov, rec_resolve_v2, rec_ty_wf_v2, ref_access_spans,
    ref_access_spans_list, ref_valid_in_mem, refs_stay_in_caller_mem, refs_valid_in_mem,
    refs_valid_in_mem_list, slice_from_raw_parts_check, slice_get_unchecked_check,
    spans_pairwise_disjoint, store_indirect, str_slice_utf8_in_mem, ty_has_heap_handle_v2,
    ty_has_nested_heap_handle_v2, unfold_rec_v2, valid_caller_memory, value_access_spans,
    value_access_spans_list,
};
pub use ops::{eval_bin_op, eval_int_to_int_cast, eval_un_op};
pub use panic_repro::{
    FindPanicReport, PanicCounterexample, find_panic_body, find_panic_body_with_policy,
    format_rust_panic_reproducer, minimize_panic_counterexample,
};
pub use value::{
    AllocByte, FaultDetail, FaultKind, OrderingVal, PtrVal, ScalarVal, UbClass, Val, WitnessClass,
    check_args_match, check_val, enum_admitted, is_array_eq_elem_supported, is_int_like_ty,
    is_owned_data_ty_v2, is_primitive_readable_ty, is_sized_no_ref_v2_ty, is_supported_local_ty,
    is_supported_v1_local_ty, is_supported_v2_data_ty, is_supported_v2_local_ty, is_unicode_scalar,
    is_zst_enum_ty, ty_needs_drop_v2, val_ty,
};
