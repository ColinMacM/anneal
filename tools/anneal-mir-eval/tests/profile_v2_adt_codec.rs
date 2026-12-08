// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Schema v5 Profile v2 ADT/heap layouts, value
//! representations, and byte codecs (`Trusted.MirSemantics.{Layout,Bytes}`).

use anneal_mir_eval::{
    AdtEnumLayout, AdtEnumTy,
    AdtTagEncoding::{self, Direct, Niche, Single},
    AllocByte, Allocation, CallerMemory, FaultKind, ISIZE_MAX_BYTES, IntTy, IntWidth, LayoutData,
    MAX_HOST_ALLOC_BYTES, MAX_HOST_DECODE_NODES, MAX_HOST_ZST_ARRAY_ELEMS, MemPlace, MemoryState,
    Mutability, PtrVal, STRUCT_SIZE_BOUND, ScalarVal, SimdElemTy, StructLayout, StructTy,
    TargetEndian, Ty, VEC_CAP_OFFSET_V2, VEC_LEN_OFFSET_V2, VEC_NONE_NICHE_V2, VEC_PTR_OFFSET_V2,
    Val, check_val, decode_val, encode_val, is_ref_enum_ty_v2, layout_of_ty,
    owned_heap_buf_valid_in_mem, owned_valid_in_mem, rec_ty_wf_v2, ref_valid_in_mem,
    refs_valid_in_mem, refs_valid_in_mem_list,
};

const LE: TargetEndian = TargetEndian::Little;
const U8: IntTy = IntTy { width: IntWidth::I8, signed: false };
const I8: IntTy = IntTy { width: IntWidth::I8, signed: true };
const U16: IntTy = IntTy { width: IntWidth::I16, signed: false };
const U32: IntTy = IntTy { width: IntWidth::I32, signed: false };
const USIZE: IntTy = IntTy { width: IntWidth::Isize, signed: false };

fn st(id: u32, size: usize, align_log2: u32, offs: &[usize], fields: Vec<Ty>) -> Ty {
    let layout = StructLayout { id, size, align_log2, field_offsets: offs.to_vec() };
    Ty::Struct(StructTy { layout, fields })
}
fn adt(
    (id, size, align_log2, tag): (u32, usize, u32, IntTy),
    encoding: AdtTagEncoding,
    (tag_valid_start, tag_valid_end): (u128, u128),
    ds: &[u128],
    variants: Vec<Ty>,
) -> Ty {
    let layout = AdtEnumLayout {
        id,
        size,
        align_log2,
        tag_offset: 0,
        tag,
        discr: tag,
        encoding,
        tag_valid_start,
        tag_valid_end,
        discriminants: ds.to_vec(),
    };
    Ty::AdtEnum(Box::new(AdtEnumTy { layout, local: true, variants }))
}
fn opt(t: Ty) -> Ty {
    Ty::Option { elem: Box::new(t) }
}
fn bx(t: Ty) -> Ty {
    Ty::Box { pointee: Box::new(t) }
}
fn ptr(alloc_id: Option<u64>, offset_bytes: u64) -> PtrVal {
    PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }
}
fn sc(w: IntWidth, n: u128) -> Val {
    Val::Scalar(ScalarVal::new(w, false, n))
}
fn av(variant: usize, fs: Vec<Val>) -> Val {
    Val::AdtVal { variant, payload: Box::new(Val::Tuple(fs)) }
}
fn init_b(bs: &[u8], prov: Option<u64>) -> Vec<AllocByte> {
    bs.iter().map(|&byte| AllocByte::Init { byte, prov }).collect()
}
fn rt(ty: &Ty, v: &Val) -> Vec<AllocByte> {
    let bs = encode_val(LE, ty, v, true).unwrap();
    assert_eq!(decode_val(LE, ty, &bs, true).unwrap(), Some(v.clone()));
    bs
}

#[test]
fn struct_layout_padding_reordered_fields_and_decode_precedence() {
    let padded = st(1, 8, 2, &[0, 4], vec![Ty::Int(U8), Ty::Int(U32)]);
    assert_eq!(layout_of_ty(&padded, true), Some(LayoutData { size: 8, align_log2: 2 }));
    let val = Val::Tuple(vec![sc(IntWidth::I8, 0xAB), sc(IntWidth::I32, 0x1122_3344)]);
    let mut enc = rt(&padded, &val);
    assert_eq!(enc[0], AllocByte::Init { byte: 0xAB, prov: None });
    assert_eq!(&enc[1..4], &[AllocByte::Uninit; 3]);
    enc[2] = AllocByte::Init { byte: 0xEE, prov: None };
    assert_eq!(decode_val(LE, &padded, &enc, true).unwrap(), Some(val));
    enc[5] = AllocByte::Uninit;
    assert_eq!(decode_val(LE, &padded, &enc, true).unwrap(), None);

    // Reordered #[repr(Rust)] offsets and zerocopy-style [u8; 4] wrapper.
    let reord = st(2, 8, 2, &[4, 0], vec![Ty::Int(U32), Ty::Int(U8)]);
    let rv = Val::Tuple(vec![sc(IntWidth::I32, 7), sc(IntWidth::I8, 9)]);
    let rb = encode_val(TargetEndian::Big, &reord, &rv, true).unwrap();
    assert_eq!(decode_val(TargetEndian::Big, &reord, &rb, true).unwrap(), Some(rv));
    let wrap = st(3, 4, 0, &[0], vec![Ty::Array { elem: Box::new(Ty::Int(U8)), len: 4 }]);
    rt(&wrap, &Val::Tuple(vec![Val::Array(vec![sc(IntWidth::I8, 1); 4])]));

    for bad in [
        st(4, 4, 1, &[0, 1], vec![Ty::Int(U16), Ty::Int(U16)]),
        st(5, 8, 2, &[1], vec![Ty::Int(U32)]),
        st(6, 4, 2, &[2], vec![Ty::Int(U32)]),
        st(7, STRUCT_SIZE_BOUND as usize, 0, &[], vec![]),
        st(8, 0, 30, &[], vec![]),
    ] {
        assert_eq!(layout_of_ty(&bad, true), None);
    }
    let err = decode_val(LE, &Ty::RecSelf { id: 9 }, &[], true).unwrap_err();
    assert_eq!(err.kind, FaultKind::Unsupported);
}

#[test]
fn adt_enum_single_direct_and_niche_codecs() {
    let v_u16 = st(11, 2, 1, &[0], vec![Ty::Int(U16)]);
    let s_vs = vec![v_u16.clone(), st(12, 2, 1, &[0], vec![Ty::Never])];
    rt(&adt((10, 2, 1, U8), Single, (0, 0), &[0, 1], s_vs), &av(0, vec![sc(IntWidth::I16, 42)]));
    let b_vs = vec![v_u16, st(15, 2, 1, &[0], vec![Ty::Unit])];
    assert_eq!(layout_of_ty(&adt((13, 2, 1, U8), Single, (0, 0), &[0, 1], b_vs), true), None);

    // Direct encoding with signed i8 discriminants (-1 = 0xff, 1).
    let d_vs = vec![st(17, 4, 1, &[2], vec![Ty::Int(U16)]), st(18, 4, 1, &[1], vec![Ty::Int(U8)])];
    let direct = adt((16, 4, 1, I8), Direct, (0, 255), &[0xff, 1], d_vs);
    let mut db = rt(&direct, &av(0, vec![sc(IntWidth::I16, 9)]));
    assert_eq!(db[0], AllocByte::Init { byte: 0xff, prov: None });
    db[0] = AllocByte::Init { byte: 2, prov: None };
    assert_eq!(decode_val(LE, &direct, &db, true).unwrap(), None);

    // Niche encoding: pointer provenance {0} niche and wrapping valid range.
    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Int(U8)) };
    let p_enc = Niche { untagged: 0, first: 1, last: 1, start: 0 };
    let p_vs = vec![st(20, 8, 3, &[0], vec![ref_u8]), st(21, 8, 3, &[], vec![])];
    let ptr_niche = adt((19, 8, 3, USIZE), p_enc, (0, u128::from(u64::MAX)), &[0, 1], p_vs);
    rt(&ptr_niche, &av(0, vec![Val::Ptr(ptr(Some(7), 0))]));
    rt(&ptr_niche, &av(1, vec![]));
    let w_enc = Niche { untagged: 0, first: 1, last: 2, start: 254 };
    let z = st(24, 1, 0, &[], vec![]);
    let w_vs = vec![st(23, 1, 0, &[0], vec![Ty::Int(U8)]), z.clone(), z];
    let wrap = adt((22, 1, 0, U8), w_enc, (250, 5), &[0, 1, 2], w_vs);
    assert_eq!(decode_val(LE, &wrap, &init_b(&[255], None), true).unwrap(), Some(av(2, vec![])));
    assert_eq!(decode_val(LE, &wrap, &init_b(&[10], None), true).unwrap(), None);
}

#[test]
fn vec_box_rec_adt_option_and_serde_parity() {
    let vec_u8 = Ty::Vec { elem: Box::new(Ty::Int(U8)) };
    assert_eq!(layout_of_ty(&vec_u8, true), Some(LayoutData { size: 24, align_log2: 3 }));
    let vv = Val::Vec { ptr: ptr(Some(4), 16), cap: 32, len: 5 };
    let mut vb = rt(&vec_u8, &vv);
    assert_eq!(&vb[VEC_CAP_OFFSET_V2..8], &init_b(&32u64.to_le_bytes(), None));
    assert_eq!(&vb[VEC_PTR_OFFSET_V2..16], &init_b(&16u64.to_le_bytes(), Some(4)));
    assert_eq!(&vb[VEC_LEN_OFFSET_V2..24], &init_b(&5u64.to_le_bytes(), None));
    let hi = Val::Vec { ptr: ptr(Some(4), 0), cap: ISIZE_MAX_BYTES, len: 0 };
    assert_eq!(encode_val(LE, &vec_u8, &hi, true).unwrap_err().kind, FaultKind::Unsupported);
    vb[0..8].copy_from_slice(&init_b(&ISIZE_MAX_BYTES.to_le_bytes(), None));
    assert_eq!(decode_val(LE, &vec_u8, &vb, true).unwrap(), None);

    // Option<Vec<u8>>, Option<Box<[u8]>>, Box<str>, Option<bool|()|u32>.
    let none = Val::OptionVal(None);
    let ov_none = rt(&opt(vec_u8), &none);
    assert_eq!(&ov_none[0..8], &init_b(&VEC_NONE_NICHE_V2.to_le_bytes(), None));
    assert_eq!(&ov_none[8..24], &[AllocByte::Uninit; 16]);
    let opt_box = opt(bx(Ty::Slice { elem: Box::new(Ty::Int(U8)) }));
    let mut ob = rt(&opt_box, &none);
    assert_eq!(&ob[8..16], &[AllocByte::Uninit; 8]);
    ob[0] = AllocByte::Init { byte: 0, prov: Some(1) };
    assert_eq!(decode_val(LE, &opt_box, &ob, true).unwrap(), None);
    let bad_bs = decode_val(LE, &bx(Ty::Str), &init_b(&[0; 16], None), true).unwrap_err();
    assert_eq!(bad_bs.kind, FaultKind::Unsupported);
    assert_eq!(rt(&opt(Ty::Bool), &none), init_b(&[2], None));
    assert_eq!(rt(&opt(Ty::Unit), &none), init_b(&[0], None));
    assert_eq!(rt(&opt(Ty::Int(U32)), &none)[4..8], [AllocByte::Uninit; 4]);

    // RecAdt: struct Node { val: u32, next: Option<Box<Node>> } + Val serde.
    let node_s = st(30, 16, 3, &[0, 8], vec![Ty::Int(U32), opt(bx(Ty::RecSelf { id: 30 }))]);
    let node = Ty::RecAdt { id: 30, defn: Box::new(node_s) };
    let bptr = Val::BoxPtr { ptr: ptr(Some(9), 0), len: None };
    let nval = Val::Tuple(vec![sc(IntWidth::I32, 11), Val::OptionVal(Some(Box::new(bptr)))]);
    assert!(check_val(&nval, &node, true));
    rt(&node, &nval);
    let bv = Val::BoxPtr { ptr: ptr(Some(2), 0), len: Some(3) };
    for v in [vv, bv, av(1, vec![]), Val::Array(vec![sc(IntWidth::I8, 1)])] {
        assert_eq!(serde_json::from_str::<Val>(&serde_json::to_string(&v).unwrap()).unwrap(), v);
    }
}

#[test]
fn host_codec_zst_array_and_memory_cap_bounds() {
    let val = Val::Tuple(vec![sc(IntWidth::I8, 0)]);
    // Struct encoding succeeds at the exact host byte cap and fails closed
    // above it before allocating.
    let at_alloc = st(89, MAX_HOST_ALLOC_BYTES as usize, 0, &[0], vec![Ty::Int(U8)]);
    assert_eq!(encode_val(LE, &at_alloc, &val, true).unwrap().len(), MAX_HOST_ALLOC_BYTES as usize);
    for size in [1usize << 60, (MAX_HOST_ALLOC_BYTES as usize) * 2] {
        let huge = st(90, size, 0, &[0], vec![Ty::Int(U8)]);
        assert_eq!(encode_val(LE, &huge, &val, true).unwrap_err().kind, FaultKind::Unsupported);
    }

    // Array encoding fails closed above the host byte cap and ZST element cap.
    let arr = |elem: Ty, len: u64| Ty::Array { elem: Box::new(elem), len };
    let half_plus = st(91, (MAX_HOST_ALLOC_BYTES / 2 + 1) as usize, 0, &[0], vec![Ty::Int(U8)]);
    let pair_over = Val::Array(vec![val.clone(), val]);
    assert_eq!(
        encode_val(LE, &arr(half_plus, 2), &pair_over, true).unwrap_err().kind,
        FaultKind::Unsupported
    );
    let over_zst_v = Val::Array(vec![Val::Unit; (MAX_HOST_ZST_ARRAY_ELEMS + 1) as usize]);
    assert_eq!(
        encode_val(LE, &arr(Ty::Unit, MAX_HOST_ZST_ARRAY_ELEMS + 1), &over_zst_v, true)
            .unwrap_err()
            .kind,
        FaultKind::Unsupported
    );

    // Zero-sized array decoding accepts up to the host element bound, fails
    // closed above it (flat, nested, and wrapped in a sized struct array), and
    // rejects uninhabited arrays fast.
    let at_cap = decode_val(LE, &arr(Ty::Unit, MAX_HOST_ZST_ARRAY_ELEMS), &[], true).unwrap();
    assert!(matches!(at_cap, Some(Val::Array(vs)) if vs.len() as u64 == MAX_HOST_ZST_ARRAY_ELEMS));
    for over in [MAX_HOST_ZST_ARRAY_ELEMS + 1, 1u64 << 22] {
        assert_eq!(
            decode_val(LE, &arr(Ty::Unit, over), &[], true).unwrap_err().kind,
            FaultKind::Unsupported
        );
    }
    let nested = arr(arr(Ty::Unit, 1024), 1024);
    assert_eq!(decode_val(LE, &nested, &[], true).unwrap_err().kind, FaultKind::Unsupported);
    let wrap_zst =
        st(92, 1, 0, &[0, 1], vec![Ty::Int(U8), arr(Ty::Unit, MAX_HOST_ZST_ARRAY_ELEMS)]);
    let raw_256 = init_b(&[0u8; 256], None);
    assert_eq!(
        decode_val(LE, &arr(wrap_zst, 256), &raw_256, true).unwrap_err().kind,
        FaultKind::Unsupported
    );
    assert_eq!(decode_val(LE, &arr(Ty::Never, 1u64 << 40), &[], true).unwrap(), None);

    // `write_uninit` validates bounds before writing; `deallocate_stack` frees
    // backing bytes for callee-created allocations while retaining caller-owned
    // bytes so `extract_caller_memory` matches `Memory.lean:176-178, 449-451`.
    let caller_bytes = init_b(&42u32.to_le_bytes(), None);
    let cm = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 20,
            align_log2: 2,
            mutability: Mutability::Mut,
            bytes: caller_bytes.clone(),
            live: true,
        }],
    };
    let mut mem = MemoryState::entry_memory_with_caller(&cm).unwrap();
    let place = mem.try_allocate_stack(LayoutData { size: 4, align_log2: 2 }).unwrap();
    assert_eq!(place.alloc_id, 21);
    assert_eq!(mem.write_uninit(place, u64::MAX, 2).unwrap_err().kind, FaultKind::Undefined);
    mem.deallocate_stack(place).unwrap();
    let dead = mem.find(place.alloc_id).unwrap();
    assert!(!dead.live && dead.bytes.is_empty() && dead.align_log2 == 2);
    assert_eq!(mem.alloc_byte_len(place.alloc_id), Some(4));
    assert!(!check_val(
        &Val::Vec {
            ptr: PtrVal { alloc_id: None, offset_bytes: 8, width: IntWidth::Isize },
            cap: ISIZE_MAX_BYTES,
            len: 0
        },
        &Ty::Vec { elem: Box::new(Ty::Int(U8)) },
        true,
    ));
    mem.deallocate_stack(MemPlace { alloc_id: 20, offset: 0 }).unwrap();
    let dead_caller = mem.extract_caller_memory(&cm);
    assert!(!dead_caller.allocations[0].live && dead_caller.allocations[0].bytes == caller_bytes);
}

fn alloc(id: u64, align_log2: u32, mutability: Mutability, bytes: Vec<AllocByte>) -> Allocation {
    Allocation { alloc_id: id, align_log2, mutability, bytes, live: true }
}
fn mem_of(allocations: Vec<Allocation>) -> MemoryState {
    MemoryState::new(100, allocations)
}
fn rty(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}

#[test]
fn entry_mem_rec_chains_cycles_and_heap_buf_checks() {
    let node_s = st(30, 16, 3, &[0, 8], vec![Ty::Int(U32), opt(bx(Ty::RecSelf { id: 30 }))]);
    let node = Ty::RecAdt { id: 30, defn: Box::new(node_s) };
    assert!(rec_ty_wf_v2(None, &node) && !rec_ty_wf_v2(None, &Ty::RecSelf { id: 30 }));
    assert!(!rec_ty_wf_v2(Some(30), &node));
    let mk_node = |n, next: Option<u64>| {
        let nx = next.map(|id| Box::new(Val::BoxPtr { ptr: ptr(Some(id), 0), len: None }));
        Val::Tuple(vec![sc(IntWidth::I32, n), Val::OptionVal(nx)])
    };
    let (tail_v, head_v) = (mk_node(2, None), mk_node(1, Some(3)));
    let tail_bs = encode_val(LE, &node, &tail_v, true).unwrap();
    let head_bs = encode_val(LE, &node, &head_v, true).unwrap();
    let ok_mem = mem_of(vec![alloc(3, 3, Mutability::Mut, tail_bs)]);
    assert!(owned_valid_in_mem(&ok_mem, LE, true, &node, &head_v).is_ok());

    // Cyclic RecAdt (2 -> 3 -> 2) fails Undefined via visited-set cycle check.
    let cyc_bs = encode_val(LE, &node, &mk_node(2, Some(2)), true).unwrap();
    let cyc_mem =
        mem_of(vec![alloc(2, 3, Mutability::Mut, head_bs), alloc(3, 3, Mutability::Mut, cyc_bs)]);
    let cyc_box = Val::BoxPtr { ptr: ptr(Some(2), 0), len: None };
    assert_eq!(
        owned_valid_in_mem(&cyc_mem, LE, true, &bx(node.clone()), &cyc_box).unwrap_err().kind,
        FaultKind::Undefined
    );

    // Linear chain exceeding MAX_WALK_DEPTH fails closed as Unsupported.
    let mut deep_allocs = Vec::with_capacity(520);
    for id in 10u64..530 {
        let nxt = if id + 1 < 530 { Some(id + 1) } else { None };
        let bs = encode_val(LE, &node, &mk_node(id as u128, nxt), true).unwrap();
        deep_allocs.push(alloc(id, 3, Mutability::Mut, bs));
    }
    let deep_mem = MemoryState::new(1000, deep_allocs);
    assert_eq!(
        owned_valid_in_mem(
            &deep_mem,
            LE,
            true,
            &bx(node),
            &Val::BoxPtr { ptr: ptr(Some(10), 0), len: None }
        )
        .unwrap_err()
        .kind,
        FaultKind::Unsupported
    );

    // Exact owned heap buffer layout checks and Vec cap / len bounds.
    let buf_mem = mem_of(vec![
        alloc(10, 0, Mutability::Mut, init_b(&[1, 2, 3, 4], None)),
        alloc(11, 2, Mutability::Mut, init_b(&[1, 2, 3, 4], None)),
    ]);
    for (id, off, cap, len, ok) in [(10, 0, 4, 2, true), (10, 1, 3, 1, false), (11, 0, 4, 2, false)]
    {
        let r = owned_heap_buf_valid_in_mem(
            &buf_mem,
            LE,
            true,
            &Ty::Int(U8),
            ptr(Some(id), off),
            cap,
            len,
        );
        assert_eq!(r.is_ok(), ok);
    }
    let vec_u8 = Ty::Vec { elem: Box::new(Ty::Int(U8)) };
    let bad_cap = Val::Vec { ptr: ptr(Some(10), 0), cap: ISIZE_MAX_BYTES, len: 0 };
    assert_eq!(
        refs_valid_in_mem(&buf_mem, LE, &vec_u8, &bad_cap).unwrap_err().kind,
        FaultKind::Undefined
    );
    let len_over = Val::Vec { ptr: ptr(Some(10), 0), cap: 2, len: 3 };
    assert_eq!(
        refs_valid_in_mem(&buf_mem, LE, &vec_u8, &len_over).unwrap_err().kind,
        FaultKind::Undefined
    );
}

#[test]
fn entry_mem_live_zst_and_uninhabited_boundaries() {
    let (sh, mt) = (Mutability::Shared, Mutability::Mut);
    let zst_s = st(40, 0, 2, &[0], vec![Ty::Unit]);
    let uninh_s = st(41, 0, 0, &[0], vec![Ty::Never]);
    let mut dead = alloc(20, 2, sh, vec![]);
    dead.live = false;
    let mem = mem_of(vec![alloc(21, 2, sh, vec![AllocByte::Uninit; 4]), dead]);

    for (m, aid, off, ok) in [
        (mt, Some(21), 0, true),
        (sh, Some(20), 0, false),
        (sh, Some(99), 0, false),
        (sh, Some(21), 8, false),
        (sh, None, 4, true),
        (sh, None, 0, false),
        (sh, None, 2, false),
    ] {
        assert_eq!(ref_valid_in_mem(&mem, LE, m, &zst_s, &Val::Ptr(ptr(aid, off))).is_ok(), ok);
    }

    let (v_zst, v_un) =
        (Ty::Vec { elem: Box::new(zst_s.clone()) }, Ty::Vec { elem: Box::new(uninh_s.clone()) });
    assert!(
        refs_valid_in_mem(&mem, LE, &v_zst, &Val::Vec { ptr: ptr(None, 4), cap: 0, len: u64::MAX })
            .is_ok()
    );
    assert!(
        refs_valid_in_mem(&mem, LE, &v_un, &Val::Vec { ptr: ptr(None, 1), cap: 0, len: 0 }).is_ok()
    );
    assert!(
        refs_valid_in_mem(&mem, LE, &v_un, &Val::Vec { ptr: ptr(None, 1), cap: 0, len: 1 })
            .is_err()
    );
    assert!(
        refs_valid_in_mem(&mem, LE, &bx(zst_s), &Val::BoxPtr { ptr: ptr(None, 4), len: None })
            .is_ok()
    );
    assert!(
        refs_valid_in_mem(&mem, LE, &bx(Ty::Never), &Val::BoxPtr { ptr: ptr(None, 1), len: None })
            .is_err()
    );
    assert!(ref_valid_in_mem(&mem, LE, sh, &uninh_s, &Val::Ptr(ptr(None, 1))).is_err());

    let sl_uninh = Ty::Slice { elem: Box::new(uninh_s) };
    assert_eq!(
        ref_valid_in_mem(&mem, LE, sh, &sl_uninh, &Val::SlicePtr { ptr: ptr(None, 1), len: 1 })
            .unwrap_err()
            .kind,
        FaultKind::Undefined
    );
    assert!(
        ref_valid_in_mem(&mem, LE, sh, &sl_uninh, &Val::SlicePtr { ptr: ptr(None, 1), len: 0 })
            .is_ok()
    );

    let sl_unit = Ty::Slice { elem: Box::new(Ty::Unit) };
    assert!(
        ref_valid_in_mem(
            &mem,
            LE,
            sh,
            &sl_unit,
            &Val::SlicePtr { ptr: ptr(Some(21), 0), len: u64::MAX }
        )
        .is_ok()
    );
    let arr = |len: u64| Ty::Array { elem: Box::new(Ty::Unit), len };
    let box_ok = bx(arr(MAX_HOST_ZST_ARRAY_ELEMS));
    let box_over = bx(arr(1u64 << 22));
    let dang = Val::BoxPtr { ptr: ptr(None, 1), len: None };
    assert!(owned_valid_in_mem(&mem, LE, true, &box_ok, &dang).is_ok());
    assert_eq!(
        refs_valid_in_mem(&mem, LE, &box_over, &dang).unwrap_err().kind,
        FaultKind::Unsupported
    );

    const { assert!(5 * MAX_HOST_ZST_ARRAY_ELEMS > MAX_HOST_DECODE_NODES) };
    assert_eq!(
        refs_valid_in_mem_list(&mem, LE, &vec![box_ok; 5], &vec![dang; 5]).unwrap_err().kind,
        FaultKind::Unsupported
    );

    let simd_ok = Ty::Simd { elem: SimdElemTy::Int(U32), lanes: 4, align_log2: 4 };
    assert!(layout_of_ty(&simd_ok, true).is_none());
    assert_eq!(
        ref_valid_in_mem(&mem, LE, sh, &simd_ok, &Val::Ptr(ptr(Some(21), 0))).unwrap_err().kind,
        FaultKind::Unsupported
    );
}

#[test]
fn entry_mem_duplicate_buffer_zst_and_decode_order() {
    let (sh, mt) = (Mutability::Shared, Mutability::Mut);
    let v8 = Ty::Vec { elem: Box::new(Ty::Int(U8)) };
    let pair_vec = st(42, 48, 3, &[0, 24], vec![v8.clone(), v8.clone()]);
    let vh = Val::Vec { ptr: ptr(Some(21), 0), cap: 4, len: 4 };
    let pbs = encode_val(LE, &pair_vec, &Val::Tuple(vec![vh.clone(), vh]), true).unwrap();
    let dup_m = mem_of(vec![alloc(20, 3, mt, pbs), alloc(21, 0, mt, init_b(&[1, 2, 3, 4], None))]);
    assert_eq!(
        refs_valid_in_mem(&dup_m, LE, &rty(mt, pair_vec), &Val::Ptr(ptr(Some(20), 0)))
            .unwrap_err()
            .kind,
        FaultKind::Undefined
    );

    // Element decode `Unsupported` precedes layout-mismatch `Undefined`.
    let d_vs = vec![st(17, 4, 1, &[2], vec![Ty::Int(U16)]), st(18, 4, 1, &[1], vec![Ty::Int(U8)])];
    let direct = adt((16, 4, 1, I8), Direct, (0, 255), &[0xff, 1], d_vs);
    let mut bytes = init_b(&[1, 7, 0, 0, 0, 0, 0, 0], None);
    bytes[0] = AllocByte::Init { byte: 1, prov: Some(99) };
    let ord_m = mem_of(vec![alloc(71, 1, mt, bytes)]);
    assert_eq!(
        owned_heap_buf_valid_in_mem(&ord_m, LE, true, &direct, ptr(Some(71), 0), 1, 1)
            .unwrap_err()
            .kind,
        FaultKind::Unsupported
    );

    // Duplicate ZST provenance handle, `is_ref_enum_ty_v2`, and `Unsupported`
    // fail-closed guards for `Box<Struct(Box<()>, &u8)>` and non-ref-enum
    // `AdtEnum`.
    let box_unit = bx(Ty::Unit);
    let zst_h = Val::BoxPtr { ptr: ptr(Some(72), 0), len: None };
    let zst_m = mem_of(vec![alloc(72, 0, mt, Vec::new())]);
    assert_eq!(
        owned_valid_in_mem(
            &zst_m,
            LE,
            true,
            &Ty::Array { elem: Box::new(box_unit.clone()), len: 2 },
            &Val::Array(vec![zst_h.clone(), zst_h.clone()]),
        )
        .unwrap_err()
        .kind,
        FaultKind::Undefined
    );
    let ref_u8 = rty(sh, Ty::Int(U8));
    let pair_box_ref = st(92, 16, 3, &[0, 8], vec![box_unit, ref_u8]);
    let box_tup = bx(pair_box_ref.clone());
    let br_bs =
        encode_val(LE, &pair_box_ref, &Val::Tuple(vec![zst_h, Val::Ptr(ptr(Some(74), 0))]), true)
            .unwrap();
    let br_m = mem_of(vec![
        alloc(72, 0, mt, Vec::new()),
        alloc(73, 3, mt, br_bs),
        alloc(74, 0, sh, init_b(&[1], None)),
    ]);
    let br_v = Val::BoxPtr { ptr: ptr(Some(73), 0), len: None };
    assert_eq!(
        refs_valid_in_mem(&br_m, LE, &box_tup, &br_v).unwrap_err().kind,
        FaultKind::Unsupported
    );

    let ok_ref_enum = adt(
        (93, 8, 3, I8),
        Single,
        (0, 0),
        &[0],
        vec![st(94, 8, 3, &[0], vec![rty(sh, Ty::Int(U8))])],
    );
    assert!(is_ref_enum_ty_v2(&ok_ref_enum));
    let bad_enum = adt(
        (95, 8, 3, I8),
        Single,
        (0, 0),
        &[0],
        vec![st(96, 8, 3, &[0], vec![rty(mt, Ty::OverflowPair(U8))])],
    );
    assert!(!is_ref_enum_ty_v2(&bad_enum) && !is_ref_enum_ty_v2(&v8));
    let bad_v =
        Val::AdtVal { variant: 0, payload: Box::new(Val::Tuple(vec![Val::Ptr(ptr(None, 0))])) };
    assert_eq!(
        refs_valid_in_mem(&zst_m, LE, &bad_enum, &bad_v).unwrap_err().kind,
        FaultKind::Unsupported
    );
}
