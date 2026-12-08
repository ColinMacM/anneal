// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema v5 Profile-v2 ADT/heap/call IR serde parity and fail-closed tests.

use std::collections::HashSet;

use anneal_mir_eval::{eval::is_fake_ptr_metadata_local_v2, *};
use serde::{Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

fn rt<T: Serialize + DeserializeOwned + PartialEq + std::fmt::Debug>(wire: Value) -> T {
    let val: T = serde_json::from_value(wire.clone()).expect("deserialize wire JSON");
    assert_eq!(serde_json::to_value(&val).expect("re-serialize"), wire);
    val
}

fn rt_s<T: Serialize + DeserializeOwned + PartialEq + std::fmt::Debug>(raw: &str) -> T {
    rt(serde_json::from_str(raw).expect("valid JSON"))
}

const U8: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });

fn mk_struct(id: u32, fields: Vec<Ty>) -> Ty {
    let field_offsets = (0..fields.len()).collect();
    let layout = StructLayout { id, size: fields.len(), align_log2: 0, field_offsets };
    Ty::Struct(StructTy { layout, fields })
}

fn prog_of(body: Body, ver: u32) -> Program {
    let w = json!({"scope": {"kind": "crate"}, "bodies": [], "mir_profile_version": ver});
    let mut p: Program = serde_json::from_value(w).unwrap();
    p.bodies.push(body);
    p
}

fn body_of(local_tys: Vec<Ty>, statements: Vec<Statement>, terminator: Terminator) -> Body {
    let blocks = vec![Block { statements, terminator, cleanup: false }];
    Body { arg_count: 0, is_unsafe: false, local_tys, blocks, identity: "test::v2_ir".into() }
}

fn assert_v2_unsup(body: Body) {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let tr =
        eval_body_with_caller_mem(&prog_of(body, 2), 0, &[], CallerMemory::default(), 64, &cfg);
    assert!(matches!(tr.outcome, Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported));
}

#[test]
fn ty_adt_heap_and_rec_serde_predicates_and_fail_closed() {
    let u8_j = json!({"kind": "int", "width": "i8", "signed": false});
    let st: Ty = rt(
        json!({"kind":"struct","layout":{"id":11,"size":2,"align_log2":0,"field_offsets":[0,1]},"fields":[u8_j,{"kind":"bool"}]}),
    );
    let vec_u8: Ty = rt(json!({"kind": "vec", "elem": u8_j}));
    let box_sl: Ty = rt(json!({"kind": "box", "pointee": {"kind": "slice", "elem": u8_j}}));
    let rec: Ty = rt(
        json!({"kind":"rec_adt","id":7,"defn":{"kind":"struct","layout":{"id":7,"size":8,"align_log2":3,"field_offsets":[0]},"fields":[{"kind":"box","pointee":{"kind":"rec_self","id":7}}]}}),
    );
    let rec_self: Ty = rt_s(r#"{"kind":"rec_self","id":7}"#);
    let max = u128::MAX.to_string();
    let encs = [
        json!({"kind":"single"}),
        json!({"kind":"direct"}),
        json!({"kind":"niche","untagged":1,"first":0,"last":0,"start":max}),
    ];
    let enums: Vec<Ty> = encs.into_iter().enumerate().map(|(i, enc)| {
        let v0 = json!({"kind":"struct","layout":{"id":30,"size":16,"align_log2":4,"field_offsets":[]},"fields":[]});
        let v1 = json!({"kind":"struct","layout":{"id":31,"size":16,"align_log2":4,"field_offsets":[0]},"fields":[u8_j]});
        let lay = json!({"id":20+i,"size":16,"align_log2":4,"discr":{"width":"i128","signed":false},"discriminants":["0",max],"tag_offset":0,"tag":{"width":"i128","signed":false},"tag_valid_start":"0","tag_valid_end":max,"encoding":enc});
        rt(json!({"kind": "adt_enum", "layout": lay, "local": i == 1, "variants": [v0, v1]}))
    }).collect();

    let nz_u32: Ty = rt(json!({"kind": "non_zero", "width": "i32", "signed": false}));
    let f32_ty: Ty = rt(json!({"kind": "float", "width": "f32"}));
    let f64_ty: Ty = rt(json!({"kind": "float", "width": "f64"}));

    let all = [&st, &vec_u8, &box_sl, &rec, &rec_self, &enums[2], &nz_u32, &f32_ty, &f64_ty];
    let lays = [
        Some(LayoutData { size: 2, align_log2: 0 }),
        Some(LayoutData { size: 24, align_log2: 3 }),
        Some(LayoutData { size: 16, align_log2: 3 }),
        Some(LayoutData { size: 8, align_log2: 3 }),
        None,
        None,
        None,
        None,
        None,
    ];
    assert_eq!(all.into_iter().cloned().collect::<HashSet<Ty>>().len(), all.len());
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    for (&ty, want_lay) in all.iter().zip(lays) {
        assert_eq!(layout_of_ty(ty, true), want_lay);
        let err = eval_const_lit(ty, &ConstLit::ZeroSized).unwrap_err();
        assert_eq!(err.kind, FaultKind::Unsupported);
        let b = body_of(vec![Ty::Unit, ty.clone()], vec![], Terminator::Ret);
        let rep = probe_body(&prog_of(b.clone(), 2), 0, &ProbeConfig::default(), &cfg);
        if matches!(ty, Ty::RecSelf { .. } | Ty::NonZero(_) | Ty::Float { .. }) {
            assert_eq!(rep.unsupported_count, 1);
            assert_v2_unsup(b);
        } else {
            assert_eq!(rep.unsupported_count, 0);
            let tr = eval_body_with_caller_mem(
                &prog_of(b, 2),
                0,
                &[],
                CallerMemory::default(),
                64,
                &cfg,
            );
            assert!(matches!(
                tr.outcome,
                Outcome::Returned(TerminalOut::Returned { ret: Val::Unit, .. })
            ));
        }
    }

    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8) };
    let ptr_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8) };
    assert!(st.is_retag_noop() && vec_u8.is_retag_noop() && enums[0].is_retag_noop());
    assert!(nz_u32.is_retag_noop() && f32_ty.is_retag_noop() && f64_ty.is_retag_noop());
    assert!(!box_sl.is_retag_noop() && !rec.is_retag_noop() && !rec_self.is_retag_noop());
    assert!(!mk_struct(1, vec![ref_u8]).is_retag_noop() && !mk_struct(2, vec![Ty::Str]).is_sized());
    assert!(all.into_iter().all(Ty::is_sized));
    assert!(!st.has_ref_v2() && vec_u8.has_ref_v2() && box_sl.has_ref_v2() && rec.has_ref_v2());
    assert!(!nz_u32.has_ref_v2() && !f32_ty.has_ref_v2() && !f64_ty.has_ref_v2());
    assert!(!rec_self.has_ref_v2() && mk_struct(3, vec![vec_u8]).has_ref_v2());
    assert!(!st.has_raw_ptr_v2() && !rec_self.has_raw_ptr_v2());
    assert!(!nz_u32.has_raw_ptr_v2() && !f32_ty.has_raw_ptr_v2() && !f64_ty.has_raw_ptr_v2());
    assert!(Ty::Vec { elem: Box::new(ptr_u8.clone()) }.has_raw_ptr_v2());
    assert!(Ty::Box { pointee: Box::new(ptr_u8.clone()) }.has_raw_ptr_v2());
    assert!(mk_struct(4, vec![ptr_u8]).has_raw_ptr_v2());

    let ovf = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    let tup = Ty::Tuple { fields: vec![U8, Ty::Bool] };
    assert!(mk_struct(5, vec![ovf.clone()]).structural_eq(&mk_struct(5, vec![tup.clone()])));
    assert!(Ty::Vec { elem: Box::new(ovf) }.structural_eq(&Ty::Vec { elem: Box::new(tup) }));
    let Ty::AdtEnum(mut flipped) = enums[1].clone() else { unreachable!() };
    flipped.local = !flipped.local;
    assert!(enums[1].structural_eq(&Ty::AdtEnum(flipped)));
}

#[test]
fn rvalue_cast_stmt_term_core_calls_round_trip_and_fail_closed() {
    let u8_j = json!({"kind": "int", "width": "i8", "signed": false});
    let ity = json!({"width": "i32", "signed": false});
    let _: [CastKind; 3] = rt_s(r#"["box_as_raw_ptr","box_as_ref","transmute"]"#);
    for raw in [
        r#"{"kind":"place_mention_place","place":{"local":0,"projection":[]}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"cast","cast_kind":"box_as_raw_ptr","operand":{"kind":"constant","ty":{"kind":"int","width":"i8","signed":false},"lit":{"kind":"scalar","bits":"0"}},"ty":{"kind":"unit"}}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"cast","cast_kind":"box_as_ref","operand":{"kind":"constant","ty":{"kind":"int","width":"i8","signed":false},"lit":{"kind":"scalar","bits":"0"}},"ty":{"kind":"unit"}}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"cast","cast_kind":"transmute","operand":{"kind":"constant","ty":{"kind":"int","width":"i32","signed":false},"lit":{"kind":"scalar","bits":"0"}},"ty":{"kind":"float","width":"f32"}}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"aggregate_struct","ty":{"kind":"unit"},"fields":[]}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"aggregate_ordering","tag_bits":255}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"aggregate_adt_enum","ty":{"kind":"unit"},"variant_idx":1,"fields":[]}}"#,
    ] {
        assert_v2_unsup(body_of(vec![Ty::Unit], vec![rt_s(raw)], Terminator::Ret));
    }

    for raw in [
        r#"{"kind":"call_ne","eq_callee":2,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"ref_partial_eq","negate":true},"callee":3,"args":[],"dst":0,"target":1,"unwind":"terminate"}"#,
        r#"{"kind":"call_via","via":{"kind":"box_clone","pointee":{"kind":"bool"}},"callee":4,"args":[],"dst":0,"target":null,"unwind":"unreachable"}"#,
        r#"{"kind":"call_via","via":{"kind":"partial_ord","greater":false,"or_equal":true},"callee":5,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"drop","place":{"local":0,"projection":[]},"target":2,"unwind":"continue"}"#,
        r#"{"kind":"core_call","op":{"kind":"mem_size_of","ty":{"kind":"int","width":"i8","signed":false}},"args":[],"dst":{"local":0,"projection":[]},"target":0,"unwind":"continue"}"#,
        r#"{"kind":"core_call","op":{"kind":"vec_new","elem":{"kind":"int","width":"i8","signed":false}},"args":[],"dst":{"local":0,"projection":[]},"target":0,"unwind":"continue"}"#,
        r#"{"kind":"core_call","op":{"kind":"str_as_bytes"},"args":[],"dst":{"local":0,"projection":[]},"target":0,"unwind":"continue"}"#,
    ] {
        let b = body_of(vec![Ty::Unit], vec![], rt_s(raw));
        assert_v2_unsup(b.clone());
        let v1 = eval_body(&prog_of(b, 1), 0, &[], 16);
        assert!(matches!(v1.outcome, Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported));
    }
    let alias: Terminator = serde_json::from_str(r#"{"kind":"call_ne","eq_callee":0,"args":[],"dst_local":5,"target":1,"unwind":"continue"}"#).unwrap();
    assert!(matches!(alias, Terminator::CallNe { dst_local: 5, .. }));

    let mut ops: Vec<Value> = "slice_get_unchecked_range slice_get_unchecked_index str_as_bytes vec_len vec_push vec_resize vec_extend_from_slice vec_index vec_index_mut vec_deref vec_deref_mut vec_reserve box_from_vec box_deref box_deref_mut box_clone"
        .split_whitespace().map(|k| json!({"kind": k})).collect();
    let num = "num_next_multiple_of num_div_ceil num_checked_shl num_count_ones num_trailing_zeros num_next_power_of_two num_is_power_of_two non_zero_get non_zero_new non_zero_new_unchecked num_overflowing_mul";
    ops.extend(num.split_whitespace().map(|k| json!({"kind": k, "width": "i32", "signed": false})));
    for k in ["mem_size_of", "mem_zeroed", "default_val", "scalar_clone", "partial_eq_ne"] {
        ops.push(json!({"kind": k, "ty": u8_j}));
    }
    for k in ["try_branch_result", "from_residual_result"] {
        ops.push(json!({"kind": k, "ok": u8_j, "err": {"kind": "bool"}}));
    }
    for k in ["try_branch_option", "from_residual_option"] {
        ops.push(json!({"kind": k, "inner": u8_j}));
    }
    for k in ["vec_new", "vec_with_capacity"] {
        ops.push(json!({"kind": k, "elem": u8_j}));
    }
    ops.extend([
        json!({"kind": "mem_size_of_val", "pointee": u8_j}),
        json!({"kind": "ptr_cast", "mutability": "shared"}),
        json!({"kind": "ref_int_partial_eq", "int_ty": ity, "is_ne": true}),
        json!({"kind": "ref_int_ord_cmp", "int_ty": ity}),
        json!({"kind": "unit_partial_eq", "is_ne": false}),
        json!({"kind": "non_null_new_unchecked", "pointee": u8_j}),
        json!({"kind": "int_from_le_bytes", "int_ty": ity}),
        json!({"kind": "int_to_be_bytes", "int_ty": ity}),
        json!({"kind": "int_from_be_bytes", "int_ty": ity}),
        json!({"kind": "int_to_ne_bytes", "int_ty": ity}),
        json!({"kind": "int_from_ne_bytes", "int_ty": ity}),
        json!({"kind": "box_new", "pointee": u8_j}),
    ]);
    for wire in ops {
        let _: CoreCallOp = rt(wire);
    }

    let mk = |s: &str, t: &str| -> Body {
        serde_json::from_str(&format!(
            r#"{{"arg_count":1,"is_unsafe":false,"identity":"test::fake","local_tys":[{{"kind":"int","width":"isize","signed":false}},{{"kind":"ref","mutability":"shared","pointee":{{"kind":"slice","elem":{{"kind":"int","width":"i8","signed":false}}}}}},{{"kind":"raw_ptr","mutability":"shared","pointee":{{"kind":"slice","elem":{{"kind":"int","width":"i8","signed":false}}}}}}],"blocks":[{{"statements":[{{"kind":"assign","local":2,"value":{{"kind":"fake_address_of","place":{{"local":1,"projection":[{{"kind":"deref"}}]}}}}}},{{"kind":"assign","local":0,"value":{{"kind":"unary","op":"ptr_metadata","operand":{{"kind":"copy","local":2}}}}}},{s}],"terminator":{t}}}]}}"#
        )).unwrap()
    };
    let (nop, ret) = (r#"{"kind":"nop"}"#, r#"{"kind":"ret"}"#);
    let pm = r#"{"kind":"place_mention_place","place":{"local":2,"projection":[]}}"#;
    let dr =
        r#"{"kind":"drop","place":{"local":2,"projection":[]},"target":0,"unwind":"continue"}"#;
    assert!(is_fake_ptr_metadata_local_v2(&mk(nop, ret), 2));
    assert!(
        !is_fake_ptr_metadata_local_v2(&mk(pm, ret), 2)
            && !is_fake_ptr_metadata_local_v2(&mk(nop, dr), 2)
    );
}

#[test]
fn manifest_extra_v5_metadata_and_external_stub_decode_and_fail_closed() {
    let mut raw: Value =
        serde_json::from_str(include_str!("fixtures/schema_v5_golden.json")).unwrap();
    raw["configuration"]["allowed_unstable_features"] = json!(["raw_ref_op"]);
    raw["configuration"]["assumed_stubs"] = json!(["crate::ext_stub"]);
    raw["census"][0]["excluded_by"] = json!("core::fmt::Debug");
    raw["census"][0]["assumed_stub_reason"] = json!("external contract");
    raw["program"]["scope"] = json!({"kind": "crate", "excluded_traits": ["core::fmt::Debug"]});
    raw["program"]["bodies"].as_array_mut().unwrap().push(json!({"arg_count":0,"is_unsafe":false,"local_tys":[{"kind":"unit"}],"blocks":[],"identity":"rust-path-v1::ext_stub","is_external":true}));
    let inp = CaptureInput::from_json_str(&raw.to_string()).expect("decode manifest");
    assert_eq!(inp.manifest().expect("manifest").program.scope, Scope::Crate);
    assert_v2_unsup(inp.into_program().bodies.pop().unwrap());
}
