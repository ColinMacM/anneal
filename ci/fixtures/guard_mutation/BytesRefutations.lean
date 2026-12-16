-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteWf

/-!
# Negative Refutations for `Trusted.MirSemantics.Bytes` Validity Guards

Exercises every scalar-validity, constant-width, type-check, padding-uninit,
byte-length, uninitialized-byte, and `validUtf8Go` RFC 3629 UTF-8 state
machine guard in `Trusted/MirSemantics/Bytes.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `bytes_invalid_bool_value`: a 1-byte `bool` scalar whose value is
`2` (neither `0` nor `1`) faults with `.undefined`. -/
theorem refute_bytes_invalid_bool_value :
    ReachesResult (mkConstRetProg .bool 2) queryEmpty (.fault .undefined) ∧
    ¬ WellFormed (mkConstRetProg .bool 2) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_invalid_char_surrogate`: a `char` constant holding surrogate
code point `0xD800` faults with `.undefined` rather than passing through
`Char.ofNat`. -/
theorem refute_bytes_invalid_char_surrogate :
    ReachesResult (mkConstRetProg .char 0xd800) queryEmpty
      (.fault .undefined) ∧
    ¬ WellFormed (mkConstRetProg .char 0xd800) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_invalid_ordering_tag`: a `core::cmp::Ordering` constant with
tag `2` (outside `{-1_i8, 0, 1}`) faults with `.undefined`. -/
theorem refute_bytes_invalid_ordering_tag :
    ReachesResult (mkConstRetProg .ordering 2) queryEmpty
      (.fault .undefined) ∧
    ¬ WellFormed (mkConstRetProg .ordering 2) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_invalid_enum_tag`: a `ReprU8 { A = 10, B = 20 }` constant
with tag `1` faults with `.undefined`. -/
theorem refute_bytes_invalid_enum_tag :
    ReachesResult (mkConstRetProg (.enum reprU8EnumTy) 1) queryEmpty
      (.fault .undefined) ∧
    ¬ WellFormed (mkConstRetProg (.enum reprU8EnumTy) 1) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program `StorageLive(_1: u32); _0 = copy _1; return`, used to test indirect
uninitialized-byte reads after `forceAllocation`. -/
noncomputable def progIndirectUninitRead : Program :=
  mkSingleBlockProg 0 [u32Ty, u32Ty]
    [.storageLive 1, .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]

/-- Guard `bytes_uninit_memory_read`: reading uninitialized bytes from an
indirect stack allocation via `initBytes?` / `decodeVal` / `loadIndirect`
faults with `.undefined`. -/
theorem refute_bytes_uninit_memory_read :
    (match initState progIndirectUninitRead queryEmpty with
     | .ok s₀ =>
       match evalStep progIndirectUninitRead 0 s₀ with
       | .step s₁ =>
         match forceAllocation progIndirectUninitRead s₁ 1 with
         | .ok (s₂, _) =>
           evalStep progIndirectUninitRead 0 s₂ = .fault .undefined
         | .error _ => False
       | _ => False
     | .error _ => False) :=
  rfl

/-- Guard `bytes_const_int_width_overflow`: a `u8` constant whose raw bit
pattern `256` exceeds 8 bits faults with `.unsupported`. -/
theorem refute_bytes_const_int_width_overflow :
    ReachesResult (mkConstRetProg u8Ty 256) queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed (mkConstRetProg u8Ty 256) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_const_bool_width_overflow`: a `bool` constant whose raw bit
pattern `257` exceeds 1 byte (even though its low byte is `1`) faults with
`.unsupported`. -/
theorem refute_bytes_const_bool_width_overflow :
    ReachesResult (mkConstRetProg .bool 257) queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed (mkConstRetProg .bool 257) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_const_char_width_overflow` (lockstep fault classification):
a `char` constant whose raw bit pattern `2^32 + 65` exceeds 4 bytes faults
with `.unsupported` rather than `.undefined`. -/
theorem refute_bytes_const_char_width_overflow :
    ReachesResult (mkConstRetProg .char (Nat.pow 2 32 + 65)) queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed (mkConstRetProg .char (Nat.pow 2 32 + 65)) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_const_ordering_width_overflow` (lockstep fault classification):
an `Ordering` constant whose raw bit pattern `256` exceeds 1 byte faults with
`.unsupported` rather than `.undefined`. -/
theorem refute_bytes_const_ordering_width_overflow :
    ReachesResult (mkConstRetProg .ordering 256) queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed (mkConstRetProg .ordering 256) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Program assigning a `ConstLit.zeroSized` literal to a scalar-tagged enum
local. -/
noncomputable def progZeroSizedScalarEnumConst : Program :=
  mkSingleBlockProg 0 [.enum reprU8EnumTy]
    [.assign ⟨0, []⟩ (.use (.constant ⟨.enum reprU8EnumTy, .zeroSized⟩))]

/-- Guard `bytes_const_zst_enum_requires_zst`: `ConstLit.zeroSized` at a
scalar-tagged enum faults with `.unsupported`. -/
theorem refute_bytes_const_zst_enum_requires_zst :
    ReachesResult progZeroSizedScalarEnumConst queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed progZeroSizedScalarEnumConst queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_const_scalar_enum_width_overflow`: a `ReprU8` constant whose
raw bit pattern `266` (`256 + 10`) exceeds its 1-byte tag width faults with
`.unsupported`. -/
theorem refute_bytes_const_scalar_enum_width_overflow :
    ReachesResult (mkConstRetProg (.enum reprU8EnumTy) 266) queryEmpty
      (.fault .unsupported) ∧
    ¬ WellFormed (mkConstRetProg (.enum reprU8EnumTy) 266) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_const_mismatched_lit_kind`: a `ConstLit.scalar` literal at
`.unit` faults with `.unsupported`. -/
theorem refute_bytes_const_mismatched_lit_kind :
    ReachesResult (mkConstRetProg .unit 0) queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed (mkConstRetProg .unit 0) queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_encode_val_checks_type`: `encodeVal` rejects a non-canonical
`u8` scalar (`bits = 256`) with `.unsupported`. -/
theorem refute_bytes_encode_val_checks_type :
    encodeVal .big u8Ty (u8Val 256) = .error .unsupported :=
  rfl

/-- Guard `bytes_encode_overflow_pair_padding_uninit`: `encodeVal` leaves the
tail padding bytes of an overflow pair `(u32, bool)` uninitialized rather than
zero-filled. -/
theorem refute_bytes_encode_overflow_pair_padding_uninit :
    encodeVal .big (.tuple [u32Ty, .bool]) (.tuple [u32Val 0, .bool false]) =
      .ok [.init 0 none, .init 0 none, .init 0 none, .init 0 none,
           .init 0 none, .uninit, .uninit, .uninit] :=
  rfl

/-- Guard `bytes_decode_never_returns_uninit`: `decodeVal` for uninhabited
`.never` returns `.ok none` so no valid value can be materialized. -/
theorem refute_bytes_decode_never_returns_uninit :
    decodeVal .big .never [] = .ok none :=
  rfl

/-- Guard `bytes_decode_length_mismatch`: `decodeVal` rejects a byte slice
whose length disagrees with `layoutOfTy u32Ty` (`1 ≠ 4`) with `.unsupported`.
-/
theorem refute_bytes_decode_length_mismatch :
    decodeVal .big u32Ty [.init 0 none] = .error .unsupported :=
  rfl

/-- Guard `bytes_decode_overflow_pair_length_mismatch`: `decodeVal` rejects a
byte slice whose length disagrees with `overflowPairLayout .i32` (`5 ≠ 8`) with
`.unsupported`. -/
theorem refute_bytes_decode_overflow_pair_length_mismatch :
    decodeVal .big (.tuple [u32Ty, .bool]) (List.replicate 5 (.init 0 none)) =
      .error .unsupported :=
  rfl

/-- Guard `bytes_decode_overflow_pair_uninit_bool`: `decodeVal` returns
`.ok none` when the `bool` byte of a `(u32, bool)` overflow pair is `.uninit`.
-/
theorem refute_bytes_decode_overflow_pair_uninit_bool :
    decodeVal .big (.tuple [u32Ty, .bool])
      [.init 0 none, .init 0 none, .init 0 none, .init 0 none,
       .uninit, .uninit, .uninit, .uninit] = .ok none :=
  rfl

/-- Single-variant zero-sized enum (`tagRepr := .zeroSized`). -/
noncomputable def zstScalarLitEnumTy : EnumTy := {
  id := 77
  discrWidth := .i8
  discrSigned := false
  tagRepr := .zeroSized
  discriminants := [0]
}

/-- Program assigning a `ConstLit.scalar` literal to a `.zeroSized` enum
local. -/
noncomputable def progScalarLitOnZstEnum : Program :=
  mkSingleBlockProg 0 [.enum zstScalarLitEnumTy]
    [.assign ⟨0, []⟩
      (.use (.constant ⟨.enum zstScalarLitEnumTy,
                        .scalar (BitVec.ofNat 128 5)⟩))]

/-- Guard `bytes_const_scalar_lit_on_zst_enum`: `evalConstLit` rejects a
`ConstLit.scalar` literal on a `.zeroSized` enum with `.unsupported`. -/
theorem refute_bytes_const_scalar_lit_on_zst_enum :
    ReachesResult progScalarLitOnZstEnum queryEmpty (.fault .unsupported) ∧
    ¬ WellFormed progScalarLitOnZstEnum queryEmpty :=
  refutes_wf_of_execFault (fuel := 1) rfl

/-- Guard `bytes_utf8_two_byte_lead_min`: an overlong two-byte encoding (lead
`0xC0` or `0xC1`) is rejected, while the shortest two-byte encodings `U+0080`
and `U+07FF` are accepted. -/
theorem refute_bytes_utf8_two_byte_lead_min :
    validUtf8Bytes [0xC1, 0xBF] = false ∧
    validUtf8Bytes [0xC2, 0x80] = true ∧
    validUtf8Bytes [0xDF, 0xBF] = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_utf8_e0_overlong`: the overlong three-byte encoding of `U+07FF`
(`E0 9F BF`) is rejected, while `U+0800` (`E0 A0 80`) is accepted. -/
theorem refute_bytes_utf8_e0_overlong :
    validUtf8Bytes [0xE0, 0x9F, 0xBF] = false ∧
    validUtf8Bytes [0xE0, 0xA0, 0x80] = true :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_utf8_ed_surrogate`: the UTF-16 surrogate `U+D800` (`ED A0 80`)
is rejected, while its neighbors `U+D7FF` (`ED 9F BF`) and `U+E000` (`EE 80 80`)
are accepted. -/
theorem refute_bytes_utf8_ed_surrogate :
    validUtf8Bytes [0xED, 0xA0, 0x80] = false ∧
    validUtf8Bytes [0xED, 0x9F, 0xBF] = true ∧
    validUtf8Bytes [0xEE, 0x80, 0x80] = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_utf8_f0_overlong`: the overlong four-byte encoding of `U+FFFF`
(`F0 8F BF BF`) is rejected, while `U+10000` (`F0 90 80 80`) and `U+1F600`
(`F0 9F 98 80`) are accepted. -/
theorem refute_bytes_utf8_f0_overlong :
    validUtf8Bytes [0xF0, 0x8F, 0xBF, 0xBF] = false ∧
    validUtf8Bytes [0xF0, 0x90, 0x80, 0x80] = true ∧
    validUtf8Bytes [0xF0, 0x9F, 0x98, 0x80] = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_utf8_f4_max`: `U+110000` (`F4 90 80 80`), one past the largest
code point, is rejected, while `U+10FFFF` (`F4 8F BF BF`) is accepted. -/
theorem refute_bytes_utf8_f4_max :
    validUtf8Bytes [0xF4, 0x90, 0x80, 0x80] = false ∧
    validUtf8Bytes [0xF4, 0x8F, 0xBF, 0xBF] = true :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_utf8_invalid_lead`: a lone continuation byte (`80`) and the
never-valid leads `F5` and `FF` are rejected. -/
theorem refute_bytes_utf8_invalid_lead :
    validUtf8Bytes [0x80] = false ∧
    validUtf8Bytes [0xF5, 0x80, 0x80, 0x80] = false ∧
    validUtf8Bytes [0xFF] = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_utf8_truncated`: a three-byte sequence cut short (`E2 82`) is
rejected, while the complete `U+20AC` (`E2 82 AC`) is accepted. -/
theorem refute_bytes_utf8_truncated :
    validUtf8Bytes [0xE2, 0x82] = false ∧
    validUtf8Bytes [0xE2, 0x82, 0xAC] = true :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_utf8_continuation_hi`: a continuation byte above `0xBF`
(`C2 C0`) is rejected. -/
theorem refute_bytes_utf8_continuation_hi :
    validUtf8Bytes [0xC2, 0xC0] = false ∧
    validUtf8Bytes [0xC2, 0xBF] = true :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_utf8_continuation_lo`: an ASCII byte in a continuation position
(`C2 7F`) is rejected. -/
theorem refute_bytes_utf8_continuation_lo :
    validUtf8Bytes [0xC2, 0x7F] = false ∧
    validUtf8Bytes [0xC2, 0x80] = true :=
  ⟨rfl, rfl⟩

/-- Memory whose allocation 1 is one 8-byte `Box<bool>` element pointing into
allocation 2, which does not exist. -/
def danglingInnerBoxMem : MemoryState := {
  allocations := [{
    allocId := 1
    alignLog2 := 3
    mutability := .mut
    bytes := List.replicate 8 (.init 0 (some 2))
    live := true
  }]
  nextAllocId := 3
}

/-- Memory whose allocation 1 holds an 8-byte struct whose only field is a
`Box<bool>` with a null, provenance-free pointer. -/
def nullBoxFieldMem : MemoryState := {
  allocations := [{
    allocId := 1
    alignLog2 := 3
    mutability := .shared
    bytes := List.replicate 8 (.init 0 none)
    live := true
  }]
  nextAllocId := 2
}

/-- Guard `bytes_owned_vec_elems_validated`: validating a `Vec<Box<bool>>`
checks the buffer of every element box, so a dangling element box faults. -/
theorem refute_bytes_owned_vec_elems_validated :
    (match ownedValidInMem danglingInnerBoxMem true (.vec (.box .bool))
        (.vec ⟨some 1, 0, .isize⟩ 1 1) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_owned_struct_fields_validated`: validating a struct checks
the buffer of a `Box` field. -/
theorem refute_bytes_owned_struct_fields_validated :
    (match ownedValidInMem emptyMemory true
        (.struct_ ⟨7, 8, 3, [0]⟩ [.box .bool])
        (.tuple [.boxPtr ⟨none, 0, .isize⟩ none]) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_owned_option_some_validated`: validating `Some(box)` checks
the box's buffer. -/
theorem refute_bytes_owned_option_some_validated :
    (match ownedValidInMem emptyMemory true (.option (.box .bool))
        (.optionVal (some (.boxPtr ⟨none, 0, .isize⟩ none))) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_ref_pointee_owned_validated`: a reference to a struct with a
`Box` field is valid only if the box's buffer is. -/
theorem refute_bytes_ref_pointee_owned_validated :
    (match refValidInMem nullBoxFieldMem .shared
        (.struct_ ⟨7, 8, 3, [0]⟩ [.box .bool]) (.ptr ⟨some 1, 0, .isize⟩) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_slice_owned_elems_validated`: a slice reference whose elements
are boxes is valid only if every element box's buffer is. -/
theorem refute_bytes_slice_owned_elems_validated :
    (match refValidInMem danglingInnerBoxMem .shared (.slice (.box .bool))
        (.slicePtr ⟨some 1, 0, .isize⟩ 1) with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_option_box_null_some_refused`: `Some` of a null box would
encode like `None`, so it is refused. -/
theorem refute_bytes_option_box_null_some_refused :
    (match encodeValV2 profileV2TargetEndian (.option (.box .bool))
        (.optionVal (some (.boxPtr ⟨none, 0, .isize⟩ none))) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `bytes_option_box_null_decode_refused`: zero pointer bytes with mixed
provenance (one byte carries allocation `1`) decode to a null box, the `None`
niche, so `Option<Box<i8>>` decoding refuses them as invalid instead of
returning `Some` of a value `encodeValV2` cannot re-encode. -/
theorem refute_bytes_option_box_null_decode_refused :
    (match decodeValV2 profileV2TargetEndian (.option (.box (.int .i8 false)))
        (.init 0 (some 1) :: List.replicate 7 (.init 0 none)) with
     | .ok none => True
     | _ => False) :=
  trivial

/-- A padded struct `{ a: u8, b: u16 }` (`b` at offset 2, so byte 1 is
padding). -/
def paddedElemTy : MirTy :=
  .struct_ ⟨5, 4, 1, [0, 2]⟩ [.int .i8 false, .int .i16 false]

/-- Memory whose allocation 1 is a one-element heap buffer of `bytes`. -/
def heapBufMem (bytes : List AllocByte) : MemoryState := {
  allocations := [{
    allocId := 1
    alignLog2 := 1
    mutability := .mut
    bytes := bytes
    live := true
  }]
  nextAllocId := 2
}

/-- Guard `bytes_heap_buf_elems_decoded`: a heap buffer of a padded struct
whose field `b` is partly uninitialized is not valid. -/
theorem refute_bytes_heap_buf_elems_decoded :
    (match heapBufValidInMem
        (heapBufMem [.init 1 none, .uninit, .uninit, .init 0 none]) false
        paddedElemTy ⟨some 1, 0, .isize⟩ 1 1 with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Anti-overreach canary: a heap buffer of a padded struct whose only
uninitialized byte is padding is valid. -/
theorem canary_bytes_heap_buf_padding_uninit :
    heapBufValidInMem
        (heapBufMem [.init 1 none, .uninit, .init 2 none, .init 0 none]) false
        paddedElemTy ⟨some 1, 0, .isize⟩ 1 1 = .ok () :=
  rfl

/-! ### Inline `.recSelf` fails closed -/

/-- Guard `bytes_v2_rec_self_decode`: decoding at an inline `.recSelf` faults
with `.unsupported`. -/
theorem refute_bytes_v2_rec_self_decode :
    decodeValV2 profileV2TargetEndian (.recSelf 7)
        [.init 0 none, .init 0 none, .init 0 none, .init 0 none,
          .init 0 none, .init 0 none, .init 0 none, .init 0 none] =
      .error .unsupported :=
  rfl

/-- Canary: encoding at an inline `.recSelf` faults with `.unsupported`
(`checkValV2` accepts no value at `.recSelf`). -/
theorem positive_bytes_v2_rec_self_encode_faults :
    encodeValV2 profileV2TargetEndian (.recSelf 7) .unit =
      .error .unsupported :=
  rfl

/-! ### Heap validity of self-recursive structs (`recOwnedValidV2`) -/

/-- A padding-free stand-in for `MemoryId`, a `struct Node` with fields
`tag: u64`, `id: u64`, and `parent: Option<Box<Node>>` (layout id `7`, fields
at `[16, 0, 8]`). -/
noncomputable def bRecDefn : MirTy :=
  .struct_ ⟨7, 24, 3, [16, 0, 8]⟩
    [.int .i64 false, .int .i64 false, .option (.box (.recSelf 7))]

/-- The closed recursive type of `bRecDefn`. -/
noncomputable def bRecTy : MirTy := .recAdt 7 bRecDefn

/-- A `u64` scalar value. -/
noncomputable def bU64 (n : Nat) : Val :=
  .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩

/-- A node value whose parent is the buffer `parent`, if any. -/
noncomputable def bRecNode (id : Nat) : Option AllocId → Val
  | none => .tuple [bU64 1, bU64 id, .optionVal none]
  | some a =>
    .tuple [bU64 1, bU64 id,
      .optionVal (some (.boxPtr ⟨some a, 0, .isize⟩ none))]

/-- The heap allocation `aid` holding the node `v`. -/
noncomputable def bRecAlloc (aid : AllocId) (v : Val) : Allocation := {
  allocId := aid
  alignLog2 := 3
  mutability := .mut
  bytes :=
    match encodeValV2 profileV2TargetEndian bRecDefn v with
    | .ok bs => bs
    | .error _ => []
}

/-- Buffer 1 is a root node; buffer 2's parent is buffer 1. -/
noncomputable def bRecChainMem : MemoryState := {
  allocations :=
    [bRecAlloc 1 (bRecNode 5 none), bRecAlloc 2 (bRecNode 6 (some 1))]
  nextAllocId := 3
}

/-- Buffer 1's parent is buffer 1, a cycle that safe Rust cannot build. -/
noncomputable def bRecLoopMem : MemoryState := {
  allocations := [bRecAlloc 1 (bRecNode 5 (some 1))]
  nextAllocId := 2
}

/-- Guard `bytes_v2_rec_owned_valid`: owned-data validity hands a recursive
struct to `recOwnedValidV2`, so a reference to a node on a cyclic parent chain
is invalid. -/
theorem refute_bytes_v2_rec_owned_valid :
    refValidInMem bRecLoopMem .shared bRecTy (.ptr ⟨some 1, 0, .isize⟩) =
      .error .undefined :=
  rfl

/-- Guard `bytes_v2_rec_walk_revisit`: entering a buffer twice is
`.undefined` (the walk does not merely run out of fuel). -/
theorem refute_bytes_v2_rec_walk_revisit :
    recOwnedValidV2 bRecLoopMem false bRecTy (bRecNode 7 (some 1)) =
      .error .undefined :=
  rfl

/-- Guard `bytes_v2_rec_walk_fuel`: running out of heap fuel fails closed. -/
theorem refute_bytes_v2_rec_walk_fuel :
    recOwnedValidAtV2 bRecChainMem false 1 [] bRecTy (bRecNode 7 (some 2)) =
      .error .unsupported :=
  rfl

/-- A recursive type whose back edge names `8`, not its binder `7`. -/
noncomputable def bRecUnboundTy : MirTy :=
  .recAdt 7 (.struct_ ⟨7, 16, 3, [0, 8]⟩
    [.int .i64 false, .option (.box (.recSelf 8))])

/-- Buffer 1 is a valid 16-byte node with no parent. -/
noncomputable def bRecUnboundMem : MemoryState := {
  allocations := [{
    allocId := 1
    alignLog2 := 3
    mutability := .mut
    bytes :=
      match encodeValV2 profileV2TargetEndian
          (.struct_ ⟨7, 16, 3, [0, 8]⟩
            [.int .i64 false, .option (.box (.recSelf 7))])
          (.tuple [bU64 5, .optionVal none]) with
      | .ok bs => bs
      | .error _ => []
  }]
  nextAllocId := 2
}

/-- Canary: a back edge that does not name the innermost binder is not
resolved, so the walk fails closed. -/
theorem positive_bytes_v2_rec_unbound_back_edge_faults :
    recOwnedValidV2 bRecUnboundMem false bRecUnboundTy
        (.tuple [bU64 6,
          .optionVal (some (.boxPtr ⟨some 1, 0, .isize⟩ none))]) =
      .error .unsupported :=
  rfl

/-- Guard `bytes_v2_rec_walk_inline_self`: an inline `.recSelf` is never
validated as data. -/
theorem refute_bytes_v2_rec_walk_inline_self :
    recOwnedValidV2 emptyMemory false (.recSelf 7) (bU64 0) =
      .error .unsupported :=
  rfl

/-- Anti-overreach canary: a node with a two-buffer parent chain is valid,
directly, as owned data, and behind a reference; two handles owning one
buffer are not. -/
theorem positive_bytes_v2_rec_chain_valid :
    recOwnedValidV2 bRecChainMem false bRecTy (bRecNode 7 (some 2)) = .ok () ∧
    ownedValidInMem bRecChainMem false bRecTy (bRecNode 7 (some 2)) = .ok () ∧
    refValidInMem bRecChainMem .shared bRecTy (.ptr ⟨some 2, 0, .isize⟩) =
      .ok () ∧
    recOwnedValidV2 bRecChainMem false
        (.struct_ ⟨9, 16, 3, [0, 8]⟩ [.box bRecTy, .box bRecTy])
        (.tuple [.boxPtr ⟨some 1, 0, .isize⟩ none,
          .boxPtr ⟨some 2, 0, .isize⟩ none]) = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `struct Tree { kids: Vec<Box<Tree>> }` (layout id `11`), whose back edge
sits under two handles. -/
noncomputable def bTreeDefn : MirTy :=
  .struct_ ⟨11, 24, 3, [0]⟩ [.vec (.box (.recSelf 11))]

/-- The closed recursive type of `bTreeDefn`. -/
noncomputable def bTreeTy : MirTy := .recAdt 11 bTreeDefn

/-- A tree whose children vector has buffer `p` and length `n`. -/
noncomputable def bTreeNode (p : PtrVal) (n : UInt64) : Val :=
  .tuple [.vec p n n]

/-- A tree whose children vector is the one-element buffer 1. -/
noncomputable def bTreeRoot : Val := bTreeNode ⟨some 1, 0, .isize⟩ 1

/-- The heap allocation `aid` holding the value `v` of type `ty`. -/
noncomputable def bTyAlloc (aid : AllocId) (ty : MirTy) (v : Val) :
    Allocation := {
  allocId := aid
  alignLog2 := 3
  mutability := .mut
  bytes :=
    match encodeValV2 profileV2TargetEndian ty v with
    | .ok bs => bs
    | .error _ => []
}

/-- Buffer 1 is a one-element children vector whose `Box` owns buffer 2, a
leaf. -/
noncomputable def bTreeMem : MemoryState := {
  allocations := [
    bTyAlloc 1 (.box bTreeTy) (.boxPtr ⟨some 2, 0, .isize⟩ none),
    bTyAlloc 2 bTreeDefn (bTreeNode ⟨none, 8, .isize⟩ 0)]
  nextAllocId := 3
}

/-- As `bTreeMem`, but buffer 2's children vector is buffer 1 again. -/
noncomputable def bTreeLoopMem : MemoryState := {
  allocations := [
    bTyAlloc 1 (.box bTreeTy) (.boxPtr ⟨some 2, 0, .isize⟩ none),
    bTyAlloc 2 bTreeDefn bTreeRoot]
  nextAllocId := 3
}

/-- Guard `bytes_v2_rec_resolve_nested`: a back edge under two handles
resolves to its binder, so the admitted (`recTyWfV2`) tree type has valid
non-empty values; a tree that owns itself is still invalid. -/
theorem refute_bytes_v2_rec_resolve_nested :
    recTyWfV2 none bTreeTy = true ∧
    recOwnedValidV2 bTreeMem false bTreeTy bTreeRoot = .ok () ∧
    refsValidInMem bTreeMem bTreeTy bTreeRoot = true ∧
    recOwnedValidV2 bTreeLoopMem false bTreeTy bTreeRoot =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Buffer 2's parent is buffer 99, which does not exist. -/
noncomputable def bRecDanglingMem : MemoryState := {
  allocations := [bRecAlloc 2 (bRecNode 6 (some 99))]
  nextAllocId := 3
}

/-- Guard `bytes_v2_rec_refs_valid`: entry, retag, return, and call validity
(`refsValidInMem`) checks the owned data of a by-value recursive struct,
directly and as a struct field, so a cyclic or dangling parent chain is
invalid. -/
theorem refute_bytes_v2_rec_refs_valid :
    refsValidInMem bRecLoopMem bRecTy (bRecNode 7 (some 1)) = false ∧
    refsValidInMem bRecDanglingMem bRecTy (bRecNode 7 (some 2)) = false ∧
    refsValidInMem bRecLoopMem (.struct_ ⟨9, 24, 3, [0]⟩ [bRecTy])
        (.tuple [bRecNode 7 (some 1)]) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Anti-overreach canary: a by-value node with a two-buffer parent chain
passes `refsValidInMem`, directly and as a struct field. -/
theorem positive_bytes_v2_rec_refs_valid_chain :
    refsValidInMem bRecChainMem bRecTy (bRecNode 7 (some 2)) = true ∧
    refsValidInMem bRecChainMem (.struct_ ⟨9, 24, 3, [0]⟩ [bRecTy])
        (.tuple [bRecNode 7 (some 2)]) = true :=
  ⟨rfl, rfl⟩

/-! ### The `Vec` handle's word order (`encodeVecHandleV2`) -/

/-- A `Vec<u8>` handle with distinct capacity, pointer, and length words. -/
def bVecHandle : Val := .vec ⟨some 3, 5, .isize⟩ 7 6

/-- Guards `bytes_vec_cap_offset`, `bytes_vec_ptr_offset`,
`bytes_vec_len_offset`, and `bytes_vec_encode_order`: a `Vec` handle
decodes to itself, its capacity is the word at offset 0 (`rustc`'s), and
the model's `Option<Vec<T>>` `None` decodes to `None`. -/
theorem refute_bytes_vec_word_order :
    decodeValV2 profileV2TargetEndian (.vec (.int .i8 false))
        (encodeVecHandleV2 profileV2TargetEndian ⟨some 3, 5, .isize⟩ 7 6) =
      .ok (some bVecHandle) ∧
    initBytes? ((encodeVecHandleV2 profileV2TargetEndian
        ⟨some 3, 5, .isize⟩ 7 6).take 8) =
      some (encodeUInt profileV2TargetEndian 8 7) ∧
    decodeValV2 profileV2TargetEndian (.option (.vec (.int .i8 false)))
        (encodeVecNoneV2 profileV2TargetEndian) =
      .ok (some (.optionVal none)) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Nested alias checks and nested spans -/

/-- Memory in which allocation 1 holds two `Vec<u8>` handles that both claim
ownership of non-empty allocation 2 (`cap = 1, len = 1`). -/
noncomputable def bDupInnerVecMem : MemoryState := {
  allocations := [
    { allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes :=
        encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 1 1 ++
          encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 1 1
      live := true },
    { allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 9 none]
      live := true }
  ]
  nextAllocId := 3
}

/-- Guard `bytes_v2_owned_nested_alias`: `ownedValidInMem` delegates all owned
types to `recOwnedValidV2`, rejecting a `Vec<Vec<u8>>` whose two inner `Vec<u8>`
elements own the same positive-capacity allocation. -/
theorem refute_bytes_v2_owned_nested_alias :
    ownedValidInMem bDupInnerVecMem true (.vec (.vec (.int .i8 false)))
      (.vec ⟨some 1, 0, .isize⟩ 2 2) = .error .undefined :=
  rfl

/-- Guard `bytes_v2_owned_array_alias`: `recOwnedWalkV2` walks `.array`
elements threading visited allocations, rejecting duplicate buffer ownership and
length mismatches. -/
theorem refute_bytes_v2_owned_array_alias :
    ownedValidInMem bDupInnerVecMem true (.array (.vec (.int .i8 false)) 2)
      (.array [.vec ⟨some 2, 0, .isize⟩ 1 1,
        .vec ⟨some 2, 0, .isize⟩ 1 1]) = .error .undefined ∧
    ownedValidInMem bDupInnerVecMem true (.array (.int .i8 false) 2)
      (.array [.scalar ⟨.i8, false, 0⟩]) = .error .undefined :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_v2_slice_owned_alias`: `refValidInMem` threads visited
allocations across slice elements, rejecting `&[Vec<u8>]` whose elements alias
one buffer. -/
theorem refute_bytes_v2_slice_owned_alias :
    refValidInMem bDupInnerVecMem .shared (.slice (.vec (.int .i8 false)))
      (.slicePtr ⟨some 1, 0, .isize⟩ 2) = .error .undefined :=
  rfl

/-- Guard `bytes_v2_rec_handle_spans`: `ownedHandleAccessSpans` unfolds
`.recAdt` so top-level owned buffers of a recursive struct conflict with
aliasing sibling handles. -/
theorem refute_bytes_v2_rec_handle_spans :
    spansPairwiseDisjoint
      (refAccessSpans (.tuple [bRecTy, .box (.int .i8 false)])
        (.tuple [bRecNode 7 (some 1), .boxPtr ⟨some 1, 0, .isize⟩ none])) =
      false :=
  rfl

/-- Guard `bytes_v2_nested_owned_spans`: `valueAccessSpans` includes strictly
nested heap buffers in `m` (depth >= 2) without duplicating depth-1 outer
handles. -/
theorem refute_bytes_v2_nested_owned_spans :
    spansPairwiseDisjoint
      (valueAccessSpans bRecChainMem (.tuple [bRecTy, .box bRecTy])
        (.tuple [bRecNode 7 (some 2), .boxPtr ⟨some 1, 0, .isize⟩ none])) =
      false ∧
    spansPairwiseDisjoint
      (valueAccessSpans bRecChainMem bRecTy (bRecNode 7 (some 2))) = true :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_vec_decode_high_bit_cap`: `decodeVecHandleV2` rejects a
`Vec` capacity word `>= 2^63` (violating `RawVecInner.cap : UsizeNoHighBit`),
so `decodeValV2` rejects `cap = 2^63` for both `Vec<()>` and `Option<Vec<()>>`
and `cap = 2^63 + 1` for `Option<Vec<()>>`, while decoding `vecNoneNicheV2`
(`u64::MAX`) as `Option<Vec<()>>::None` and `cap = 2^63 - 1` as `Some`. -/
theorem refute_bytes_vec_decode_high_bit_cap :
    decodeValV2 profileV2TargetEndian (.vec .unit)
        (encodeVecHandleV2 profileV2TargetEndian ⟨none, 1, .isize⟩
          (UInt64.ofNat (Nat.pow 2 63)) 0) = .ok none ∧
    decodeValV2 profileV2TargetEndian (.option (.vec .unit))
        (encodeVecHandleV2 profileV2TargetEndian ⟨none, 1, .isize⟩
          (UInt64.ofNat (Nat.pow 2 63)) 0) = .ok none ∧
    decodeValV2 profileV2TargetEndian (.option (.vec .unit))
        (encodeVecHandleV2 profileV2TargetEndian ⟨none, 1, .isize⟩
          (UInt64.ofNat (Nat.pow 2 63 + 1)) 0) = .ok none ∧
    decodeValV2 profileV2TargetEndian (.option (.vec .unit))
        (encodeVecNoneV2 profileV2TargetEndian) = .ok (some (.optionVal none)) ∧
    decodeValV2 profileV2TargetEndian (.option (.vec .unit))
        (encodeVecHandleV2 profileV2TargetEndian ⟨none, 1, .isize⟩
          (UInt64.ofNat (Nat.pow 2 63 - 1)) 0) =
      .ok (some (.optionVal (some (.vec ⟨none, 1, .isize⟩
        (UInt64.ofNat (Nat.pow 2 63 - 1)) 0)))) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `bytes_option_vec_none_niche_u64_max`: `Option<Vec<T>>::None`
encodes and decodes `rustc`'s actual `u64::MAX` (`0xff`×8) niche value
(`vecNoneNicheV2`), matching `ir::VEC_NONE_NICHE`. -/
theorem refute_bytes_option_vec_none_niche_u64_max :
    encodeVecNoneV2 profileV2TargetEndian =
      List.replicate 8 (.init 0xff none) ++ List.replicate 16 .uninit ∧
    decodeValV2 profileV2TargetEndian (.option (.vec (.int .i8 false)))
        (List.replicate 8 (.init 0xff none) ++ List.replicate 16 .uninit) =
      .ok (some (.optionVal none)) :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_heap_buf_zst_len_unbounded`: for zero-sized elements
(`lay.size = 0`), `heapBufValidInMem` does not bound `len <= cap`, so valid
`Vec<()>` values with `cap = 0` and `len >= 2^63` (up to `u64::MAX`) remain
admitted by `ValidEntryArgsV2`. -/
theorem refute_bytes_heap_buf_zst_len_unbounded :
    heapBufValidInMem MemoryState.empty true .unit
        ⟨none, 1, .isize⟩ 0 (UInt64.ofNat (Nat.pow 2 63)) = .ok () ∧
    ownedValidInMem MemoryState.empty true (.vec .unit)
        (.vec ⟨none, 1, .isize⟩ 0 (UInt64.ofNat (Nat.pow 2 63))) = .ok () ∧
    ownedValidInMem MemoryState.empty true (.vec .unit)
        (.vec ⟨none, 1, .isize⟩ 0 (UInt64.ofNat (Nat.pow 2 64 - 1))) =
      .ok () :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_v2_owned_zst_vec_cap_high_bit`: `recOwnedWalkV2` enforces
`cap < 2^63` even for zero-sized elements (`Vec<()>`), rejecting `cap = 2^63`
and `cap = 2^63 + 1` while accepting `cap = 0` and `cap = 2^63 - 1`. -/
theorem refute_bytes_v2_owned_zst_vec_cap_high_bit :
    ownedValidInMem MemoryState.empty true (.vec .unit)
        (.vec ⟨none, 1, .isize⟩ (UInt64.ofNat (Nat.pow 2 63)) 0) =
      .error .undefined ∧
    ownedValidInMem MemoryState.empty true (.vec .unit)
        (.vec ⟨none, 1, .isize⟩ (UInt64.ofNat (Nat.pow 2 63 + 1)) 0) =
      .error .undefined ∧
    ownedValidInMem MemoryState.empty true (.vec .unit)
        (.vec ⟨none, 1, .isize⟩ 0 0) = .ok () ∧
    ownedValidInMem MemoryState.empty true (.vec .unit)
        (.vec ⟨none, 1, .isize⟩ (UInt64.ofNat (Nat.pow 2 63 - 1)) 0) =
      .ok () :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### `Option` of plain data as a field -/

/-! ### Payload enums (`MirTy.adtEnum`) -/

/-- A `u16` value. -/
noncomputable def aU16 (n : Nat) : Val := .scalar ⟨.i16, false, BitVec.ofNat 128 n⟩

/-- A `u32` value. -/
noncomputable def aU32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

/-- `enum E { A(u32), B(u16), C(u32) }` with `rustc`'s layout: a direct `u16`
tag at offset 0 holding the discriminant. -/
noncomputable def aETy : MirTy :=
  .adtEnum ⟨1, 8, 2, .isize, true, [0, 1, 2], 0, .i16, false, 0, 2, .direct⟩
    [.struct_ ⟨11, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨12, 8, 2, [2]⟩ [.int .i16 false],
     .struct_ ⟨13, 8, 2, [4]⟩ [.int .i32 false]]

/-- `Result<u32, E>` with `rustc`'s layout: `Err` is untagged, and `Ok` is the
niche value `0xffff` of `E`'s tag, whose valid range becomes `0xffff..=2`. -/
noncomputable def aRTy : MirTy :=
  .adtEnum ⟨2, 8, 2, .isize, true, [0, 1], 0, .i16, false, 65535, 2,
    .niche 1 0 0 65535⟩
    [.struct_ ⟨21, 8, 2, [4]⟩ [.int .i32 false],
     .struct_ ⟨22, 8, 2, [0]⟩ [aETy]]

/-- A niche enum whose untagged variant holds a plain `u16` at the tag, with
niche `{5}` and valid range `0..=5`. No `rustc` layout puts a niche in a
plain integer; it tests the encoder's own check. -/
noncomputable def aNTy : MirTy :=
  .adtEnum ⟨3, 2, 1, .isize, true, [0, 1], 0, .i16, false, 0, 5,
    .niche 1 0 0 5⟩
    [.struct_ ⟨31, 2, 1, []⟩ [], .struct_ ⟨32, 2, 1, [0]⟩ [.int .i16 false]]

/-- Guard `bytes_adt_untagged_check`: the untagged variant writes no tag, so
its payload bytes at the tag must decode to it: a payload in the niche
(`5`) or outside the valid range (`9`) is refused, and `3` is accepted. -/
theorem refute_bytes_adt_untagged_check :
    encodeValV2 profileV2TargetEndian aNTy (.adtVal 1 (.tuple [aU16 5])) =
      .error .unsupported ∧
    encodeValV2 profileV2TargetEndian aNTy (.adtVal 1 (.tuple [aU16 9])) =
      .error .unsupported ∧
    encodeValV2 profileV2TargetEndian aNTy (.adtVal 1 (.tuple [aU16 3])) =
      .ok [.init 3 none, .init 0 none] :=
  ⟨rfl, rfl, rfl⟩

/-- `Ok(7)` and `Err(E::A(5))` of `Result<u32, E>`, as `rustc` lays them out. -/
theorem bytes_adt_result_encodings :
    encodeValV2 profileV2TargetEndian aRTy (.adtVal 0 (.tuple [aU32 7])) =
      .ok [.init 255 none, .init 255 none, .uninit, .uninit,
        .init 7 none, .init 0 none, .init 0 none, .init 0 none] ∧
    encodeValV2 profileV2TargetEndian aRTy
        (.adtVal 1 (.tuple [.adtVal 0 (.tuple [aU32 5])])) =
      .ok [.init 0 none, .init 0 none, .uninit, .uninit,
        .init 5 none, .init 0 none, .init 0 none, .init 0 none] :=
  ⟨rfl, rfl⟩

/-- A direct-tag enum `enum { A = 0, B = 2 }` with a `u8` tag whose valid
range `0..=2` contains the value `1` of no variant. -/
noncomputable def aE2Ty : MirTy :=
  .adtEnum ⟨9, 1, 0, .isize, true, [0, 2], 0, .i8, false, 0, 2, .direct⟩
    [.struct_ ⟨91, 1, 0, []⟩ [], .struct_ ⟨92, 1, 0, []⟩ []]

/-- Guard `bytes_adt_direct_unknown_tag`: a direct tag that is no variant's
discriminant is invalid, both outside the valid range (`3`) and inside it
(`1`). -/
theorem refute_bytes_adt_direct_unknown_tag :
    decodeValV2 profileV2TargetEndian aETy
        [.init 3 none, .init 0 none, .uninit, .uninit,
         .init 5 none, .init 0 none, .init 0 none, .init 0 none] =
      .ok none ∧
    decodeValV2 profileV2TargetEndian aE2Ty [.init 1 none] = .ok none ∧
    decodeValV2 profileV2TargetEndian aE2Ty [.init 2 none] =
      .ok (some (.adtVal 1 (.tuple []))) ∧
    decodeValV2 profileV2TargetEndian aETy
        [.init 2 none, .init 0 none, .uninit, .uninit,
         .init 5 none, .init 0 none, .init 0 none, .init 0 none] =
      .ok (some (.adtVal 2 (.tuple [aU32 5]))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `bytes_adt_niche_valid_range`: a niche-enum tag outside the niche
and outside the tag's valid range (`3`) is invalid, while `0xffff` (the
niche) is `Ok` and `0` (in range) is the untagged `Err`. -/
theorem refute_bytes_adt_niche_valid_range :
    decodeValV2 profileV2TargetEndian aRTy
        [.init 3 none, .init 0 none, .uninit, .uninit,
         .init 5 none, .init 0 none, .init 0 none, .init 0 none] =
      .ok none ∧
    decodeValV2 profileV2TargetEndian aNTy [.init 9 none, .init 0 none] =
      .ok none ∧
    decodeValV2 profileV2TargetEndian aRTy
        [.init 255 none, .init 255 none, .uninit, .uninit,
         .init 7 none, .init 0 none, .init 0 none, .init 0 none] =
      .ok (some (.adtVal 0 (.tuple [aU32 7]))) ∧
    decodeValV2 profileV2TargetEndian aRTy
        [.init 0 none, .init 0 none, .uninit, .uninit,
         .init 5 none, .init 0 none, .init 0 none, .init 0 none] =
      .ok (some (.adtVal 1 (.tuple [.adtVal 0 (.tuple [aU32 5])]))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A three-variant niche enum whose niche range `0..=2` contains its untagged
variant `1`, with a `u8` tag at offset 0, niche start `10`, and valid range
`10..=12`. -/
noncomputable def aN3Ty : MirTy :=
  .adtEnum ⟨4, 1, 0, .isize, true, [0, 1, 2], 0, .i8, false, 10, 12,
    .niche 1 0 2 10⟩
    [.struct_ ⟨41, 1, 0, []⟩ [], .struct_ ⟨42, 1, 0, []⟩ [],
     .struct_ ⟨43, 1, 0, []⟩ []]

/-- Guard `bytes_adt_niche_untagged_index`: the niche value of the untagged
variant (`11`) is not a valid encoding, while `12` is variant 2. -/
theorem refute_bytes_adt_niche_untagged_index :
    decodeValV2 profileV2TargetEndian aN3Ty [.init 11 none] = .ok none ∧
    decodeValV2 profileV2TargetEndian aN3Ty [.init 12 none] =
      .ok (some (.adtVal 2 (.tuple []))) :=
  ⟨rfl, rfl⟩

/-- A niche enum whose niche values wrap: untagged variant 0 holds a `u16` at
the tag (valid range `0..=0xfffe` plus the niche), niche variants `1..=2`,
niche start `0xffff`, so variant 2's tag is `0`. Again no `rustc` layout
puts a niche in a plain integer. -/
noncomputable def aWTy : MirTy :=
  .adtEnum ⟨5, 2, 1, .isize, true, [0, 1, 2], 0, .i16, false, 65535, 1,
    .niche 0 1 2 65535⟩
    [.struct_ ⟨51, 2, 1, [0]⟩ [.int .i16 false], .struct_ ⟨52, 2, 1, []⟩ [],
     .struct_ ⟨53, 2, 1, []⟩ []]

/-- Guard `bytes_adt_niche_rel_wrap`: the niche-relative index wraps at
`2^16`, so tag `0` decodes as variant 2 and variant 2 encodes to tag `0`. -/
theorem refute_bytes_adt_niche_rel_wrap :
    decodeValV2 profileV2TargetEndian aWTy [.init 0 none, .init 0 none] =
      .ok (some (.adtVal 2 (.tuple []))) ∧
    encodeValV2 profileV2TargetEndian aWTy (.adtVal 2 (.tuple [])) =
      .ok [.init 0 none, .init 0 none] ∧
    encodeValV2 profileV2TargetEndian aWTy (.adtVal 1 (.tuple [])) =
      .ok [.init 255 none, .init 255 none] :=
  ⟨rfl, rfl, rfl⟩

/-- `Result<Box<u8>, ()>`-shaped: `Ok` is untagged with a `Box` at offset 0,
and `Err` is the null niche of the pointer (a pointer niche `{0}`). -/
noncomputable def aPTy : MirTy :=
  .adtEnum ⟨6, 8, 3, .isize, true, [0, 1], 0, .isize, false, 0,
    18446744073709551615, .niche 0 1 1 0⟩
    [.struct_ ⟨61, 8, 3, [0]⟩ [.box (.int .i8 false)],
     .struct_ ⟨62, 8, 3, []⟩ []]

/-- Eight bytes of a pointer with provenance `aid` at offset 0. -/
noncomputable def aPtrBytes (aid : AllocId) : List AllocByte :=
  List.replicate 8 (.init 0 (some aid))

/-- Guard `bytes_adt_tag_provenance`: a tag with provenance is the untagged
variant only for a pointer niche `{0}` (a `Box` at offset 0 is not null);
for any other niche, or with provenance on only some bytes, it is
`.unsupported`. -/
theorem refute_bytes_adt_tag_provenance :
    adtDecodeVariantV2 profileV2TargetEndian
        ⟨6, 8, 3, .isize, true, [0, 1], 0, .isize, false, 0,
          18446744073709551615, .niche 0 1 1 0⟩ (aPtrBytes 7) = .ok (some 0) ∧
    adtDecodeVariantV2 profileV2TargetEndian
        ⟨6, 8, 3, .isize, true, [0, 1], 0, .isize, false, 0,
          18446744073709551615, .niche 0 1 1 5⟩ (aPtrBytes 7) =
      .error .unsupported ∧
    adtDecodeVariantV2 profileV2TargetEndian
        ⟨6, 8, 3, .isize, true, [0, 1], 0, .isize, false, 0,
          18446744073709551615, .niche 0 1 1 0⟩
        (.init 0 none :: List.replicate 7 (.init 0 (some 7))) =
      .error .unsupported :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `enum_adt_check_val`: an `.adtVal` checks against its variant's
payload struct, and an out-of-range variant does not check. -/
theorem refute_enum_adt_check_val :
    checkValV2 (.adtVal 3 (.tuple [aU32 1])) aETy = false ∧
    checkValV2 (.adtVal 1 (.tuple [aU32 1])) aETy = false ∧
    checkValV2 (.adtVal 1 (.tuple [aU16 1])) aETy = true :=
  ⟨rfl, rfl, rfl⟩

/-- A one-variant payload enum holding a `Vec<u8>`. -/
noncomputable def aVTy : MirTy :=
  .adtEnum ⟨7, 24, 3, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨71, 24, 3, [0]⟩ [.vec (.int .i8 false)]]

/-- Guard `state_adt_has_ref`: a payload enum holding a `Vec` counts as holding
a reference (no raw pointers may share its body); the remaining conjuncts are
canaries for `tyHasRawPtrV2` (guard `mem_v2_adt_raw_ptr_ty`, refuted in
`MemoryRefutations`) and `tyNeedsDropV2` (guard `alloc_adt_needs_drop`, refuted
in `AllocRefutations`). -/
theorem refute_state_adt_ref_and_drop :
    tyHasRefV2 aVTy = true ∧
    tyHasRawPtrV2 (.adtEnum ⟨8, 8, 3, .isize, true, [0], 0, .i8, false, 0, 0,
      .single⟩ [.struct_ ⟨81, 8, 3, [0]⟩ [.rawPtr .shared (.int .i8 false)]]) =
      true ∧
    tyNeedsDropV2 aVTy = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `enum_adt_owned_data`: a payload enum is owned data only when every
variant is, so one holding a reference is not. -/
theorem refute_enum_adt_owned_data :
    isOwnedDataTyV2 (.adtEnum ⟨8, 8, 3, .isize, true, [0], 0, .i8, false, 0, 0,
      .single⟩ [.struct_ ⟨81, 8, 3, [0]⟩ [.ref .shared (.int .i8 false)]]) =
      false ∧
    isOwnedDataTyV2 aVTy = true :=
  ⟨rfl, rfl⟩

/-- Guard `enum_adt_inhabited`: a payload enum is inhabited only when some
variant is, so one whose only variant holds a `!` is not. -/
theorem refute_enum_adt_inhabited :
    isInhabitedV2Ty (.adtEnum ⟨8, 8, 3, .isize, true, [0], 0, .i8, false, 0, 0,
      .single⟩ [.struct_ ⟨81, 8, 3, [0]⟩ [.never]]) = false ∧
    isInhabitedV2Ty aVTy = true :=
  ⟨rfl, rfl⟩

/-- Guards `bytes_adt_owned_valid` and `bytes_adt_refs_valid`: a payload enum
is valid only if its active variant is, so one holding a `Vec` whose buffer
does not exist is not. -/
theorem refute_bytes_adt_owned_valid :
    ownedValidInMem MemoryState.empty true aVTy
        (.adtVal 0 (.tuple [.vec ⟨some 9, 0, .isize⟩ 1 1])) = .error .undefined ∧
    refsValidInMem MemoryState.empty aVTy
        (.adtVal 0 (.tuple [.vec ⟨some 9, 0, .isize⟩ 1 1])) = false ∧
    ownedValidInMem bDupInnerVecMem true (.tuple [aVTy, aVTy])
        (.tuple [.adtVal 0 (.tuple [.vec ⟨some 2, 0, .isize⟩ 1 1]),
          .adtVal 0 (.tuple [.vec ⟨some 2, 0, .isize⟩ 1 1])]) =
      .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Canary (exercised alongside `bytes_ref_access_spans_ref_enum`):
`refAccessSpans` walks a payload enum's active variant so its top-level owned
buffers conflict with aliasing sibling handles. -/
theorem refute_bytes_adt_handle_spans :
    spansPairwiseDisjoint
      (refAccessSpans (.tuple [aVTy, .box (.int .i8 false)])
        (.tuple [.adtVal 0 (.tuple [.vec ⟨some 2, 0, .isize⟩ 1 1]),
          .boxPtr ⟨some 2, 0, .isize⟩ none])) = false :=
  rfl

/-- A one-variant payload enum holding a nested `Vec<Vec<u8>>`. -/
noncomputable def aNestedVecTy : MirTy :=
  .adtEnum ⟨9, 24, 3, .isize, true, [0], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨91, 24, 3, [0]⟩ [.vec (.vec (.int .i8 false))]]

/-- Allocation 1 holds one `Vec<u8>` handle pointing to allocation 2. -/
noncomputable def aNestedVecMem : MemoryState := {
  allocations := [
    { allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes :=
        encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 1 1
      live := true },
    { allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 9 none]
      live := true }
  ]
  nextAllocId := 3
}

/-- Value of `aNestedVecTy` owning outer allocation 1 and inner allocation 2. -/
noncomputable def aNestedVecVal : Val :=
  .adtVal 0 (.tuple [.vec ⟨some 1, 0, .isize⟩ 1 1])

/-- Guard `bytes_adt_nested_owned_spans`: `nestedOwnedWalkSpansV2` walks a
payload enum's active variant so depth-2 heap buffers conflict with aliasing
sibling handles without duplicating outer depth-1 handles. -/
theorem refute_bytes_adt_nested_owned_spans :
    spansPairwiseDisjoint
      (valueAccessSpans aNestedVecMem
        (.tuple [aNestedVecTy, .box (.int .i8 false)])
        (.tuple [aNestedVecVal, .boxPtr ⟨some 2, 0, .isize⟩ none])) = false ∧
    spansPairwiseDisjoint
      (valueAccessSpans aNestedVecMem aNestedVecTy aNestedVecVal) = true :=
  ⟨rfl, rfl⟩

/-- Recursive payload enum `enum R { Leaf(u8), Node(Box<Self>) }` (id `14`). -/
noncomputable def aRecEnumDefn : MirTy :=
  .adtEnum ⟨14, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨141, 16, 3, [8]⟩ [.int .i8 false],
     .struct_ ⟨142, 16, 3, [8]⟩ [.box (.recSelf 14)]]

/-- Closed recursive type of `aRecEnumDefn`. -/
noncomputable def aRecEnumTy : MirTy := .recAdt 14 aRecEnumDefn

/-- Value of `aRecEnumTy` holding `Node(Box(aid))` or `Leaf(n)`. -/
noncomputable def aRecEnumNode (next : Option AllocId) : Val :=
  match next with
  | none => .adtVal 0 (.tuple [.scalar ⟨.i8, false, 5⟩])
  | some aid => .adtVal 1 (.tuple [.boxPtr ⟨some aid, 0, .isize⟩ none])

/-- Two-node recursive payload enum chain: alloc 2 holds `Node(Box(1))` and
alloc 1 holds `Leaf(5)`. -/
noncomputable def aRecEnumChainMem : MemoryState := {
  allocations := [
    bTyAlloc 1 aRecEnumDefn (aRecEnumNode none),
    bTyAlloc 2 aRecEnumDefn (aRecEnumNode (some 1))
  ]
  nextAllocId := 3
}

/-- Guard `bytes_adt_rec_handle_spans`: `ownedHandleWalkAccessSpans` and
`nestedOwnedWalkSpansV2` walk `.recAdt _ (.adtEnum _ _)` so both top-level
`Box<Self>` buffers and depth-2 nested buffers conflict with aliasing sibling
handles without duplicating depth-1 spans. -/
theorem refute_bytes_adt_rec_handle_spans :
    spansPairwiseDisjoint
      (refAccessSpans (.tuple [aRecEnumTy, .box (.int .i8 false)])
        (.tuple [aRecEnumNode (some 2),
          .boxPtr ⟨some 2, 0, .isize⟩ none])) = false ∧
    spansPairwiseDisjoint
      (valueAccessSpans aRecEnumChainMem
        (.tuple [aRecEnumTy, .box (.int .i8 false)])
        (.tuple [aRecEnumNode (some 2),
          .boxPtr ⟨some 1, 0, .isize⟩ none])) = false ∧
    spansPairwiseDisjoint
      (valueAccessSpans aRecEnumChainMem aRecEnumTy
        (aRecEnumNode (some 2))) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ### Tuples lowered to structs (`(MemoryId, u64)`) -/

/-- `MemoryId` with `rustc`'s layout (24 bytes, align 8): `namespace` (a
one-byte stand-in) at 16, `id` at 0, `parent` at 8, and 7 bytes of padding. -/
noncomputable def tMemIdDefn : MirTy :=
  .struct_ ⟨7, 24, 3, [16, 0, 8]⟩
    [.int .i8 false, .int .i64 false, .option (.box (.recSelf 7))]

/-- The closed recursive type of `tMemIdDefn`. -/
noncomputable def tMemIdTy : MirTy := .recAdt 7 tMemIdDefn

/-- The tuple `(MemoryId, u64)` as capture lowers it: `rustc`'s 32-byte
layout with the `MemoryId` at 0 and the `u64` at 24 (measured with
`offset_of!` on `rustc` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). -/
noncomputable def tPairTy : MirTy :=
  .struct_ ⟨99, 32, 3, [0, 24]⟩ [tMemIdTy, .int .i64 false]

/-- The value `(MemoryId { namespace: 1, id, parent }, n)`. -/
noncomputable def tPairVal (id n : Nat) (parent : Option AllocId) : Val :=
  .tuple [.tuple [.scalar ⟨.i8, false, 1⟩, bU64 id,
      .optionVal (parent.map fun a => .boxPtr ⟨some a, 0, .isize⟩ none)],
    bU64 n]

/-- The little-endian bytes of `n` in `k` bytes, without provenance. -/
noncomputable def tLe : Nat → Nat → List AllocByte
  | 0, _ => []
  | k + 1, n => .init (UInt8.ofNat (n % 256)) none :: tLe k (n / 256)

/-- Canary: encoding `(MemoryId { 1, 5, Some(Box@3) }, 9)` puts every byte
where `rustc` does: `id` at 0..8, the `parent` pointer (with provenance) at
8..16, `namespace` at 16, uninitialized padding at 17..24, and the `u64` at
24..32; decoding gives the value back. -/
theorem positive_bytes_tuple_struct_bytes :
    encodeValV2 profileV2TargetEndian tPairTy (tPairVal 5 9 (some 3)) =
      .ok (tLe 8 5 ++ (List.replicate 8 (.init 0 (some 3))) ++
        [.init 1 none] ++ List.replicate 7 .uninit ++ tLe 8 9) ∧
    decodeValV2 profileV2TargetEndian tPairTy
        (tLe 8 5 ++ (List.replicate 8 (.init 0 (some 3))) ++
          [.init 1 none] ++ List.replicate 7 .uninit ++ tLe 8 9) =
      .ok (some (tPairVal 5 9 (some 3))) :=
  ⟨rfl, rfl⟩

/-! ### Arrays of owned data -/

/-- The `u8` type. -/
noncomputable def aU8 : MirTy := .int .i8 false

/-- A `Box<u8>` handle owning allocation `aid`. -/
noncomputable def aBox (aid : AllocId) : Val := .boxPtr ⟨some aid, 0, .isize⟩ none

/-- Allocations 1 and 2 each hold a `u8` owned by a `Box`. -/
noncomputable def aBoxMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 7 none] },
    { allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := [.init 8 none] }]
  nextAllocId := 3
}

/-- Guard `bytes_array_owned_each_elem`: an array that owns heap buffers is
valid only if every element is, so a dangling second `Box` is invalid. -/
theorem refute_bytes_array_owned_each_elem :
    ownedValidInMem aBoxMem false (.array (.box aU8) 2)
        (.array [aBox 1, aBox 99]) = .error .undefined :=
  rfl

/-- Guard `bytes_array_owned_len`: the array value must have `n` elements. -/
theorem refute_bytes_array_owned_len :
    ownedValidInMem aBoxMem false (.array (.box aU8) 2) (.array [aBox 1]) =
      .error .undefined :=
  rfl

/-- Guard `bytes_refs_valid_array`: entry, retag, return, and call validity
(`refsValidInMem`) checks an array of owned data element by element. -/
theorem refute_bytes_refs_valid_array :
    refsValidInMem aBoxMem (.array (.box aU8) 2) (.array [aBox 1, aBox 99]) =
      false ∧
    refsValidInMem aBoxMem (.array (.box aU8) 2) (.array [aBox 1]) = false :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_rec_walk_array_each_elem`: the recursive walk checks every
element of an array of recursive structs, so a dangling parent in the second
element is invalid. -/
theorem refute_bytes_rec_walk_array_each_elem :
    recOwnedValidV2 bRecChainMem false (.array bRecTy 2)
        (.array [bRecNode 7 (some 2), bRecNode 8 (some 99)]) =
      .error .undefined :=
  rfl

/-- Guard `bytes_array_owned_shape`: a non-array value at an array type that
owns heap buffers is invalid, in `ownedValidInMem` and so in
`refsValidInMem`. -/
theorem refute_bytes_array_owned_shape :
    ownedValidInMem aBoxMem false (.array (.box aU8) 2) .unit =
      .error .undefined ∧
    refsValidInMem aBoxMem (.array (.box aU8) 2) .unit = false :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_rec_walk_array_shape`: the recursive walk rejects a
non-array value at an array of recursive structs. -/
theorem refute_bytes_rec_walk_array_shape :
    recOwnedValidV2 bRecChainMem false (.array bRecTy 2) .unit =
      .error .undefined :=
  rfl

/-- Anti-overreach canary: arrays of owned data are owned data and local
types; two valid `Box`es, an empty array, and an array of recursive structs
with disjoint chains are valid; and two elements owning one buffer are not. -/
theorem positive_bytes_array_owned_valid :
    isOwnedDataTyV2 (.array (.box aU8) 2) = true ∧
    isSupportedV2LocalTy (.array bRecTy 10) = true ∧
    ownedValidInMem aBoxMem false (.array (.box aU8) 2)
        (.array [aBox 1, aBox 2]) = .ok () ∧
    ownedValidInMem aBoxMem false (.array (.box aU8) 0) (.array []) = .ok () ∧
    recOwnedValidV2 bRecChainMem false (.array bRecTy 2)
        (.array [bRecNode 7 (some 2), bRecNode 8 none]) = .ok () ∧
    recOwnedValidV2 bRecChainMem false (.array bRecTy 2)
        (.array [bRecNode 7 (some 2), bRecNode 8 (some 1)]) =
      .error .undefined :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Result<&bool, u8>`-shaped: `Ok` holds a `&bool` at offset 8, and `Err`
a `u8` at offset 1, behind a direct `u8` tag at offset 0. -/
noncomputable def rRefTy : MirTy :=
  .adtEnum ⟨7, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨71, 16, 3, [8]⟩ [.ref .shared .bool],
     .struct_ ⟨72, 16, 3, [1]⟩ [.int .i8 false]]

/-- Allocation 1 holds a live `bool` and allocation 4 a read-only `.rodata`
`bool`; allocation 9 does not exist. -/
noncomputable def rRefMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 1 none], live := true },
    { allocId := 4, alignLog2 := 0, mutability := .shared,
      bytes := [.init 1 none], live := true }]
  nextAllocId := 5
}

/-- The caller's memory: allocation 1 only. -/
noncomputable def rRefCaller : CallerMemory := {
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 1 none], live := true }]
}

/-- `Ok(r)` of `rRefTy` with `r` pointing into allocation `aid`. -/
noncomputable def rOk (aid : AllocId) : Val :=
  .adtVal 0 (.tuple [.ptr ⟨some aid, 0, .isize⟩])

/-- Guard `bytes_refs_valid_ref_enum`: a payload enum's reference fields are
validated through the active variant, so a dangling `Ok` reference is
invalid, while a valid one and an `Err` are valid. -/
theorem refute_bytes_refs_valid_ref_enum :
    refsValidInMem rRefMem rRefTy (rOk 9) = false ∧
    refsValidInMem rRefMem rRefTy (rOk 1) = true ∧
    refsValidInMem rRefMem rRefTy
      (.adtVal 1 (.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 3⟩])) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_refs_valid_ref_enum_shape`: a payload that is not a tuple of
the variant's fields is invalid. -/
theorem refute_bytes_refs_valid_ref_enum_shape :
    refsValidInMem rRefMem rRefTy (.adtVal 0 .unit) = false :=
  rfl

/-- Guard `bytes_ref_alloc_ids_ref_enum`: returning `Ok(&local)` of a callee
local (allocation 4 is not caller memory) is caught by
`refsStayInCallerMem`, which sees the reference through the enum. -/
theorem refute_bytes_ref_alloc_ids_ref_enum :
    refAllocIds rRefTy (rOk 4) = [4] ∧
    refsStayInCallerMem rRefCaller rRefTy (rOk 4) = false ∧
    refsStayInCallerMem rRefCaller rRefTy (rOk 1) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_ptr_or_ref_alloc_ids_ref_enum`: an `Ok` reference into a
callee `.rodata` allocation escapes (`hasEscapingRodataPtr`). -/
theorem refute_bytes_ptr_or_ref_alloc_ids_ref_enum :
    hasEscapingRodataPtr rRefCaller rRefMem rRefTy (rOk 4) = true ∧
    hasEscapingRodataPtr rRefCaller rRefMem rRefTy (rOk 1) = false :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_ref_access_spans_ref_enum`: an `Ok` reference contributes its
access span for the entry aliasing check. -/
theorem refute_bytes_ref_access_spans_ref_enum :
    refAccessSpans rRefTy (rOk 1) = [(false, 1, 0, 1)] :=
  rfl

/-- Guard `enum_v2_ref_enum_fields`: a payload enum with reference fields is
a local only when every field is a shared reference or heap-free owned data,
so `Result<&mut bool, u8>` and `Result<&bool, Box<u8>>` are not. -/
theorem refute_enum_v2_ref_enum_fields :
    isSupportedV2LocalTy
      (.adtEnum ⟨7, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
        [.struct_ ⟨71, 16, 3, [8]⟩ [.ref .mut .bool],
         .struct_ ⟨72, 16, 3, [1]⟩ [.int .i8 false]]) = false ∧
    isSupportedV2LocalTy
      (.adtEnum ⟨7, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
        [.struct_ ⟨71, 16, 3, [8]⟩ [.ref .shared .bool],
         .struct_ ⟨72, 16, 3, [8]⟩ [.box (.int .i8 false)]]) = false :=
  ⟨rfl, rfl⟩

/-- Anti-overreach canary: `Result<&bool, u8>` is a local but not owned
data, so it may not be a `Vec` element, a pointee, or an `Option` payload. -/
theorem positive_enum_v2_ref_enum_local_only :
    isSupportedV2LocalTy rRefTy = true ∧
    isOwnedDataTyV2 rRefTy = false ∧
    isSupportedV2LocalTy (.vec rRefTy) = false ∧
    isSupportedV2LocalTy (.ref .shared rRefTy) = false ∧
    isSupportedV2LocalTy (.option rRefTy) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `enum E { A, B(u8) }`: a direct `u8` tag at offset 0 and `B`'s `u8` at
offset 1. -/
noncomputable def tryETy : MirTy :=
  .adtEnum ⟨11, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨111, 2, 0, []⟩ [], .struct_ ⟨112, 2, 0, [1]⟩ [.int .i8 false]]

/-- `Result<Infallible, E>`: `rustc`'s `Variants::Single { index: 1 }`, so
the layout is `E`'s and only `Err` exists. -/
noncomputable def tryResTy : MirTy :=
  .adtEnum ⟨12, 2, 0, .isize, true, [0, 1], 0, .i8, false, 1, 1, .single⟩
    [.struct_ ⟨121, 2, 0, [0]⟩ [.never], .struct_ ⟨122, 2, 0, [0]⟩ [tryETy]]

/-- `Option<Infallible>`: `Variants::Single { index: 0 }`, zero-sized. -/
noncomputable def tryOptTy : MirTy :=
  .adtEnum ⟨13, 0, 0, .isize, true, [0, 1], 0, .i8, false, 0, 0, .single⟩
    [.struct_ ⟨131, 0, 0, []⟩ [], .struct_ ⟨132, 0, 0, [0]⟩ [.never]]

/-- `ControlFlow<Result<Infallible, E>, u8>`: `Continue` (0) is tagged with
niche value 2 in `E`'s tag byte, and `Break` (1) is untagged. -/
noncomputable def tryCfTy : MirTy :=
  .adtEnum ⟨14, 2, 0, .isize, true, [0, 1], 0, .i8, false, 0, 2,
      .niche 1 0 0 2⟩
    [.struct_ ⟨141, 2, 0, [1]⟩ [.int .i8 false],
     .struct_ ⟨142, 2, 0, [0]⟩ [tryResTy]]

/-- `E::B(n)`. -/
noncomputable def tryEB (n : Nat) : Val :=
  .adtVal 1 (.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩])

/-- Anti-overreach canary, matching `rustc`'s bytes (`transmute` on
x86_64): `Err(E::B(9)) : Result<Infallible, E>` is `[1, 9]`,
`None : Option<Infallible>` is no bytes, and
`ControlFlow::Break(Err(E::B(7)))` and `ControlFlow::Continue(3)` are
`[1, 7]` and `[2, 3]`; the residuals have layouts and decode to their
inhabited variants. -/
theorem positive_bytes_try_residual_layouts :
    layoutOfTyV2 tryResTy = some ⟨2, 0⟩ ∧
    layoutOfTyV2 tryOptTy = some ⟨0, 0⟩ ∧
    layoutOfTyV2 tryCfTy = some ⟨2, 0⟩ ∧
    encodeValV2 profileV2TargetEndian tryResTy
        (.adtVal 1 (.tuple [tryEB 9])) = .ok [.init 1 none, .init 9 none] ∧
    encodeValV2 profileV2TargetEndian tryOptTy (.adtVal 0 (.tuple [])) =
      .ok [] ∧
    encodeValV2 profileV2TargetEndian tryCfTy
        (.adtVal 1 (.tuple [.adtVal 1 (.tuple [tryEB 7])])) =
      .ok [.init 1 none, .init 7 none] ∧
    encodeValV2 profileV2TargetEndian tryCfTy
        (.adtVal 0 (.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 3⟩])) =
      .ok [.init 2 none, .init 3 none] ∧
    decodeValV2 profileV2TargetEndian tryResTy [.init 1 none, .init 9 none] =
      .ok (some (.adtVal 1 (.tuple [tryEB 9]))) ∧
    decodeValV2 profileV2TargetEndian tryOptTy [] =
      .ok (some (.adtVal 0 (.tuple []))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `bytes_adt_single_index`: an untagged enum holds the variant its
layout names, so `Result<Infallible, E>`'s bytes are an `Err`. -/
theorem refute_bytes_adt_single_index :
    adtDecodeVariantV2 profileV2TargetEndian
        ⟨12, 2, 0, .isize, true, [0, 1], 0, .i8, false, 1, 1, .single⟩
        [.init 1 none, .init 9 none] = .ok (some 1) :=
  rfl

/-- Guard `bytes_v2_never_no_value`: `!` has no value, so decoding it gives
none, and an `Ok(Infallible)` cannot be checked into existence. -/
theorem refute_bytes_v2_never_no_value :
    decodeValV2 profileV2TargetEndian .never [] = .ok none ∧
    checkValV2 .unit .never = false :=
  ⟨rfl, rfl⟩

/-! ### Self-aliasing handle/buffer exclusion (`refValidInMem`, `ptrValidInMemFromV2`) -/

/-- Allocation 1 is a 24-byte `Vec<u64>` handle (`cap = len = 3`) whose buffer
pointer points back to allocation 1 itself (self-aliasing handle/buffer). -/
noncomputable def selfAliasVecMem : MemoryState := {
  allocations := [
    { allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 1, 0, .isize⟩ 3 3
      live := true }
  ]
  nextAllocId := 2
}

/-- Allocation 1 is an 8-byte `Box<u64>` handle whose buffer pointer points
back to allocation 1 itself (self-aliasing handle/buffer). -/
noncomputable def selfAliasBoxMem : MemoryState := {
  allocations := [
    { allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (.init 0 (some 1))
      live := true }
  ]
  nextAllocId := 2
}

/-- Allocation 2 holds a pointer to self-aliasing allocation 1 (for testing
`&&Box<u64>` / `& &mut Vec<u64>` via `ptrValidInMemFromV2`). -/
noncomputable def nestedSelfAliasVecMem : MemoryState := {
  allocations := [
    { allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 1, 0, .isize⟩ 3 3
      live := true },
    { allocId := 2
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (.init 0 (some 1))
      live := true }
  ]
  nextAllocId := 3
}

/-- Allocation 2 holds a pointer to self-aliasing `Box<u64>` allocation 1. -/
noncomputable def nestedSelfAliasBoxMem : MemoryState := {
  allocations := [
    { allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (.init 0 (some 1))
      live := true },
    { allocId := 2
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (.init 0 (some 1))
      live := true }
  ]
  nextAllocId := 3
}

/-- Distinct-allocation `Vec<u64>` (handle in 1, buffer in 2) and dangling
zero-capacity `Vec<u64>` (handle in 3, `cap = len = 0`, no provenance) for
anti-overreach positive controls. -/
noncomputable def distinctAndZeroCapVecMem : MemoryState := {
  allocations := [
    { allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 1 1
      live := true },
    { allocId := 2
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (.init 42 none)
      live := true },
    { allocId := 3
      alignLog2 := 3
      mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨none, 8, .isize⟩ 0 0
      live := true },
    { allocId := 4
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (.init 0 (some 1))
      live := true }
  ]
  nextAllocId := 5
}

/-- Guard `bytes_v2_ref_valid_self_alias_ptr`: `refValidInMem` seeds the
owned-buffer visited list with `[aid]`, rejecting self-aliasing `&mut Vec<u64>`,
`&Vec<u64>`, `&mut Box<u64>`, and `&Box<u64>` while still accepting distinct
allocations and dangling zero-capacity handles. -/
theorem refute_bytes_v2_ref_valid_self_alias_ptr :
    refValidInMem selfAliasVecMem .mut (.vec (.int .i64 false))
        (.ptr ⟨some 1, 0, .isize⟩) = .error .undefined ∧
    refValidInMem selfAliasVecMem .shared (.vec (.int .i64 false))
        (.ptr ⟨some 1, 0, .isize⟩) = .error .undefined ∧
    refValidInMem selfAliasBoxMem .mut (.box (.int .i64 false))
        (.ptr ⟨some 1, 0, .isize⟩) = .error .undefined ∧
    refValidInMem selfAliasBoxMem .shared (.box (.int .i64 false))
        (.ptr ⟨some 1, 0, .isize⟩) = .error .undefined ∧
    refValidInMem distinctAndZeroCapVecMem .mut (.vec (.int .i64 false))
        (.ptr ⟨some 1, 0, .isize⟩) = .ok () ∧
    refValidInMem distinctAndZeroCapVecMem .mut (.vec (.int .i64 false))
        (.ptr ⟨some 3, 0, .isize⟩) = .ok () :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `bytes_v2_ref_valid_self_alias_slice`: `refValidInMem` seeds the
slice owned-buffer walk with `[a.allocId]`, rejecting `&mut [Vec<u64>]`,
`&[Vec<u64>]`, and `&mut [Box<u64>]` whose element buffer aliases the slice's
own backing allocation, while still accepting distinct-allocation slices. -/
theorem refute_bytes_v2_ref_valid_self_alias_slice :
    refValidInMem selfAliasVecMem .mut (.slice (.vec (.int .i64 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 1) = .error .undefined ∧
    refValidInMem selfAliasVecMem .shared (.slice (.vec (.int .i64 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 1) = .error .undefined ∧
    refValidInMem selfAliasBoxMem .mut (.slice (.box (.int .i64 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 1) = .error .undefined ∧
    refValidInMem distinctAndZeroCapVecMem .mut (.slice (.vec (.int .i64 false)))
        (.slicePtr ⟨some 1, 0, .isize⟩ 1) = .ok () :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `bytes_v2_ptr_valid_self_alias_nested`: `ptrValidInMemFromV2` seeds
the owned-buffer visited list with `aid :: outerVis`, rejecting self-aliasing
`& &mut Vec<u64>` and `&&Box<u64>` while still accepting distinct-allocation
nested references. -/
theorem refute_bytes_v2_ptr_valid_self_alias_nested :
    refValidInMem nestedSelfAliasVecMem .shared
        (.ref .mut (.vec (.int .i64 false))) (.ptr ⟨some 2, 0, .isize⟩) =
      .error .undefined ∧
    refValidInMem nestedSelfAliasBoxMem .shared
        (.ref .shared (.box (.int .i64 false))) (.ptr ⟨some 2, 0, .isize⟩) =
      .error .undefined ∧
    ptrValidInMemFromV2 selfAliasVecMem true [] (.vec (.int .i64 false))
        ⟨some 1, 0, .isize⟩ = .error .undefined ∧
    refValidInMem distinctAndZeroCapVecMem .shared
        (.ref .mut (.vec (.int .i64 false))) (.ptr ⟨some 4, 0, .isize⟩) =
      .ok () :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Memory forming a 2-cycle across a two-level `& &mut Vec<u64>`:
allocation 2 holds `&mut Vec<u64>` pointing to allocation 1, and allocation 1
holds a `Vec<u64>` handle (`cap = len = 1`) whose owned heap buffer points back
to allocation 2. -/
noncomputable def nestedTwoCycleVecMem : MemoryState := {
  allocations := [
    { allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 1 1
      live := true },
    { allocId := 2
      alignLog2 := 3
      mutability := .mut
      bytes := List.replicate 8 (.init 0 (some 1))
      live := true }
  ]
  nextAllocId := 3
}

/-- Guard `bytes_v2_ref_valid_nested_outer_alias`: `refValidInMem` forwards the
outer reference allocation `[aid]` into `ptrValidInMemFromV2`, rejecting a
2-cycle where the inner `Vec<u64>` owns the outer reference's allocation while
accepting distinct-allocation `& &mut Vec<u64>`. -/
theorem refute_bytes_v2_ref_valid_nested_outer_alias :
    refValidInMem nestedTwoCycleVecMem .shared
        (.ref .mut (.vec (.int .i64 false))) (.ptr ⟨some 2, 0, .isize⟩) =
      .error .undefined ∧
    refValidInMem distinctAndZeroCapVecMem .shared
        (.ref .mut (.vec (.int .i64 false))) (.ptr ⟨some 4, 0, .isize⟩) =
      .ok () :=
  ⟨rfl, rfl⟩

/-- Memory where allocation 1 holds a `Vec<u8>` handle (`cap = len = 1`) whose
buffer is allocation 2, and allocation 3 holds a disjoint `u8` byte. -/
noncomputable def crossArgVecMem : MemoryState := {
  allocations := [
    { allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 1 1
      live := true },
    { allocId := 2
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 99 none]
      live := true },
    { allocId := 3
      alignLog2 := 0
      mutability := .mut
      bytes := [.init 7 none]
      live := true }
  ]
  nextAllocId := 4
}

/-- Guard `bytes_v2_nested_spans_ref_ptr`: `valueAccessSpansList` traverses
owned buffers behind `.ref` pointer arguments, rejecting `(&mut Vec<u8>, &[u8])`
and `(&Vec<u8>, &mut [u8])` when the slice aliases the `Vec`'s buffer, while
accepting disjoint arguments. -/
theorem refute_bytes_v2_nested_spans_ref_ptr :
    let u8Ty : MirTy := .int .i8 false
    spansPairwiseDisjoint
      (valueAccessSpansList crossArgVecMem
        [.ref .mut (.vec u8Ty), .ref .shared (.slice u8Ty)]
        [.ptr ⟨some 1, 0, .isize⟩, .slicePtr ⟨some 2, 0, .isize⟩ 1]) = false ∧
    spansPairwiseDisjoint
      (valueAccessSpansList crossArgVecMem
        [.ref .shared (.vec u8Ty), .ref .mut (.slice u8Ty)]
        [.ptr ⟨some 1, 0, .isize⟩, .slicePtr ⟨some 2, 0, .isize⟩ 1]) = false ∧
    spansPairwiseDisjoint
      (valueAccessSpansList crossArgVecMem
        [.ref .mut (.vec u8Ty), .ref .shared (.slice u8Ty)]
        [.ptr ⟨some 1, 0, .isize⟩, .slicePtr ⟨some 3, 0, .isize⟩ 1]) = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_v2_nested_spans_ref_slice`: `valueAccessSpansList` traverses
owned buffers behind `.ref` slice elements, rejecting `(&mut [Vec<u8>], &[u8])`
when the second slice aliases an element's buffer, while accepting disjoint
slices and safe shared `(&[Vec<u8>], &[u8])`. -/
theorem refute_bytes_v2_nested_spans_ref_slice :
    let u8Ty : MirTy := .int .i8 false
    spansPairwiseDisjoint
      (valueAccessSpansList crossArgVecMem
        [.ref .mut (.slice (.vec u8Ty)), .ref .shared (.slice u8Ty)]
        [.slicePtr ⟨some 1, 0, .isize⟩ 1, .slicePtr ⟨some 2, 0, .isize⟩ 1]) =
      false ∧
    spansPairwiseDisjoint
      (valueAccessSpansList crossArgVecMem
        [.ref .shared (.slice (.vec u8Ty)), .ref .shared (.slice u8Ty)]
        [.slicePtr ⟨some 1, 0, .isize⟩ 1, .slicePtr ⟨some 2, 0, .isize⟩ 1]) =
      true ∧
    spansPairwiseDisjoint
      (valueAccessSpansList crossArgVecMem
        [.ref .mut (.slice (.vec u8Ty)), .ref .shared (.slice u8Ty)]
        [.slicePtr ⟨some 1, 0, .isize⟩ 1, .slicePtr ⟨some 3, 0, .isize⟩ 1]) =
      true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_v2_nested_spans_ref_mut_narrow`: shared `&Vec<u8>` emits a
shared buffer span (not mutable), so safe Rust `(&Vec<u8>, &[u8])` and
`(&Vec<u8>, &Vec<u8>)` remain disjoint-admissible. -/
theorem refute_bytes_v2_nested_spans_ref_mut_narrow :
    let u8Ty : MirTy := .int .i8 false
    spansPairwiseDisjoint
      (valueAccessSpansList crossArgVecMem
        [.ref .shared (.vec u8Ty), .ref .shared (.slice u8Ty)]
        [.ptr ⟨some 1, 0, .isize⟩, .slicePtr ⟨some 2, 0, .isize⟩ 1]) = true ∧
    spansPairwiseDisjoint
      (valueAccessSpansList crossArgVecMem
        [.ref .shared (.vec u8Ty), .ref .shared (.vec u8Ty)]
        [.ptr ⟨some 1, 0, .isize⟩, .ptr ⟨some 1, 0, .isize⟩]) = true :=
  ⟨rfl, rfl⟩

/-! ### Owned-footprint tree (`ownedTreeOkV2`) -/

/-- `struct S { v: Vec<u64> }`: one 24-byte, 8-aligned field. -/
noncomputable def heldVecTy : MirTy :=
  .struct_ ⟨11, 24, 3, [0]⟩ [.vec (.int .i64 false)]

/-- A `Vec<u64>` with capacity 3 and length 0 whose buffer is allocation
`aid`. -/
noncomputable def vecIn (aid : AllocId) : Val := .vec ⟨some aid, 0, .isize⟩ 3 0

/-- Allocation `aid`: 24 bytes `bytes`, 8-aligned, mutable, live. -/
noncomputable def alloc24 (aid : AllocId) (bytes : List AllocByte) :
    Allocation :=
  ⟨aid, 3, .mut, bytes, true⟩

/-- The bytes of `S { v: vecIn aid }`. -/
noncomputable def heldVecBytes (aid : AllocId) : List AllocByte :=
  match encodeValV2 profileV2TargetEndian heldVecTy (.tuple [vecIn aid]) with
  | .ok bs => bs
  | .error _ => []

/-- Allocation `1` holds an `S` whose `Vec`'s buffer is allocation `1`
itself (a valid empty buffer of three `u64`s). -/
noncomputable def selfOwnedMem : MemoryState :=
  { allocations := [alloc24 1 (heldVecBytes 1)], nextAllocId := 2 }

/-- Allocation `1` is an unused 24-byte buffer; allocation `2` holds an `S`
whose `Vec`'s buffer is allocation `1`. -/
noncomputable def ownedBufMem : MemoryState :=
  { allocations := [alloc24 1 (List.replicate 24 .uninit),
      alloc24 2 (heldVecBytes 1)], nextAllocId := 3 }

/-- Guard `bytes_owned_tree_self`: a `&mut S` whose `Vec` owns the allocation
that holds `S` (so dropping the `Vec` frees `*self`) is not a valid owned
forest. -/
theorem refute_bytes_owned_tree_self :
    ownedTreeOkV2 selfOwnedMem [.ref .mut heldVecTy]
      [.ptr ⟨some 1, 0, .isize⟩] = false :=
  rfl

/-- Guard `bytes_owned_tree_pair_footprints`: two `Vec<u64>` arguments that
own the same buffer are not a valid owned forest. -/
theorem refute_bytes_owned_tree_pair_footprints :
    ownedTreeOkV2 ownedBufMem [.vec (.int .i64 false), .vec (.int .i64 false)]
      [vecIn 1, vecIn 1] = false :=
  rfl

/-- Guard `bytes_owned_tree_by_value_root`: a `Vec` passed by value is an
ownership root, so a second owner of its buffer (here a `&mut S` whose field
owns it) is refused. -/
theorem refute_bytes_owned_tree_by_value_root :
    ownedTreeOkV2 ownedBufMem [.vec (.int .i64 false), .ref .mut heldVecTy]
      [vecIn 1, .ptr ⟨some 2, 0, .isize⟩] = false :=
  rfl

/-- Guard `bytes_owned_tree_other_span`: a shared reference into the buffer
of a `Vec` passed by value (a borrow of a moved owner) is refused. -/
theorem refute_bytes_owned_tree_other_span :
    ownedTreeOkV2 ownedBufMem
      [.vec (.int .i64 false), .ref .shared (.int .i64 false)]
      [vecIn 1, .ptr ⟨some 1, 0, .isize⟩] = false :=
  rfl

/-- Guard `bytes_owned_tree_own_span`: a `&mut u64` into the buffer of a
`Vec` passed by value after it is refused. -/
theorem refute_bytes_owned_tree_own_span :
    ownedTreeOkV2 ownedBufMem
      [.ref .mut (.int .i64 false), .vec (.int .i64 false)]
      [.ptr ⟨some 1, 0, .isize⟩, vecIn 1] = false :=
  rfl

/-- Guard `bytes_owned_tree_shared_pairs` (anti-overreach): two shared
references to the same `S` reach the same buffer, which safe Rust allows, so
the forest condition admits them. -/
theorem refute_bytes_owned_tree_shared_pairs :
    ownedTreeOkV2 ownedBufMem [.ref .shared heldVecTy, .ref .shared heldVecTy]
      [.ptr ⟨some 2, 0, .isize⟩, .ptr ⟨some 2, 0, .isize⟩] = true :=
  rfl

/-- Guard `bytes_owned_tree_str_root`: a `&str` pointing into a buffer uniquely
owned by a `&mut S` (holding a `Vec`) is refused by `ownedTreeOkV2`. -/
theorem refute_bytes_owned_tree_str_root :
    ownedTreeOkV2 ownedBufMem
      [.ref .mut heldVecTy, .ref .shared .str]
      [.ptr ⟨some 2, 0, .isize⟩, .slicePtr ⟨some 1, 0, .isize⟩ 0] = false :=
  rfl

/-- Allocations `1` and `2` are unused 24-byte buffers; allocation `3` holds
two `Vec<u64>` handles, at offsets 0 and 24, that own them. -/
noncomputable def twoFieldMem : MemoryState :=
  { allocations := [alloc24 1 (List.replicate 24 .uninit),
      alloc24 2 (List.replicate 24 .uninit),
      ⟨3, 3, .mut,
        encodeVecHandleV2 profileV2TargetEndian ⟨some 1, 0, .isize⟩ 3 0 ++
          encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 3 0,
        true⟩], nextAllocId := 4 }

/-- Anti-overreach canary: two `&mut` to different fields of one allocation,
each a `Vec<u64>` that owns its own buffer, are a valid owned forest, as safe
Rust's disjoint field borrows produce. -/
theorem canary_bytes_owned_tree_mut_fields :
    ownedTreeOkV2 twoFieldMem
      [.ref .mut (.vec (.int .i64 false)), .ref .mut (.vec (.int .i64 false))]
      [.ptr ⟨some 3, 0, .isize⟩, .ptr ⟨some 3, 24, .isize⟩] = true :=
  rfl

/-! ### Slice references validate each element, not each byte

`refValidInMem` requires every byte of a `&[uN]` to be initialized, but
decodes each element of any other slice, so padding may stay uninitialized
while every byte an element's value is read from may not. -/

/-- Memory whose allocation 1 (`alignLog2 = 3`, so aligned for every element
type below) holds `bytes`. -/
def sliceMem (bytes : List AllocByte) : MemoryState := {
  allocations := [{
    allocId := 1
    alignLog2 := 3
    mutability := .shared
    bytes := bytes
    live := true
  }]
  nextAllocId := 2
}

/-- Validate a shared slice of `len` elements of `elem` at offset 0 of
`sliceMem bytes`. -/
noncomputable def sliceRefValid (elem : MirTy) (bytes : List AllocByte)
    (len : UInt64) : Except FaultKind Unit :=
  refValidInMem (sliceMem bytes) .shared (.slice elem)
    (.slicePtr ⟨some 1, 0, .isize⟩ len)

/-- Guard `bytes_ref_slice_int_all_init`: a `&[u16]` with an uninitialized
byte is not valid. -/
theorem refute_bytes_ref_slice_int_all_init :
    (match sliceRefValid (.int .i16 false) [.init 1 none, .uninit] 1 with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_ref_slice_bool_decoded`: a `&[bool]` whose element byte is
uninitialized is not valid. -/
theorem refute_bytes_ref_slice_bool_decoded :
    (match sliceRefValid .bool [.uninit] 1 with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_ref_slice_char_decoded`: a `&[char]` with one uninitialized
byte of its four is not valid. -/
theorem refute_bytes_ref_slice_char_decoded :
    (match sliceRefValid .char
        [.init 65 none, .init 0 none, .init 0 none, .uninit] 1 with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_ref_slice_enum_tag_decoded`: a slice of a fieldless enum
whose tag byte is uninitialized is not valid. -/
theorem refute_bytes_ref_slice_enum_tag_decoded :
    (match sliceRefValid (.enum reprU8EnumTy) [.uninit] 1 with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_ref_slice_adt_tag_decoded`: a slice of a payload enum whose
tag is uninitialized is not valid, even though its payload bytes are. -/
theorem refute_bytes_ref_slice_adt_tag_decoded :
    (match sliceRefValid aETy
        [.uninit, .uninit, .uninit, .uninit,
         .init 5 none, .init 0 none, .init 0 none, .init 0 none] 1 with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_ref_slice_field_decoded`: a slice of a padded struct whose
field `b` is partly uninitialized is not valid. -/
theorem refute_bytes_ref_slice_field_decoded :
    (match sliceRefValid paddedElemTy
        [.init 1 none, .uninit, .uninit, .init 0 none] 1 with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Guard `bytes_ref_slice_ref_elem_unsupported`: a slice of references is
outside the supported element types and fails closed, so its uninitialized
pointer bytes are never decoded. -/
theorem refute_bytes_ref_slice_ref_elem_unsupported :
    (match sliceRefValid (.ref .shared .bool) (List.replicate 8 .uninit) 1 with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Anti-overreach canary: an empty slice of `!` is valid, also when its
pointer has provenance. -/
theorem canary_bytes_ref_slice_zst_empty :
    sliceRefValid .never [] 0 = .ok () :=
  rfl

/-- A slice of `Box<bool>` whose pointer bytes are uninitialized is not valid.
Both `validateSliceElemsV2` and the later `decodeElemsV2` reject it, so no
single guard owns this case. -/
theorem bytes_ref_slice_box_ptr_uninit :
    (match sliceRefValid (.box .bool) (List.replicate 8 .uninit) 1 with
     | .error .undefined => True
     | _ => False) :=
  trivial

/-- Anti-overreach canary: a slice of a padded struct whose only
uninitialized byte is padding is valid. -/
theorem canary_bytes_ref_slice_padding_uninit :
    sliceRefValid paddedElemTy
        [.init 1 none, .uninit, .init 2 none, .init 0 none] 1 = .ok () :=
  rfl

/-- Anti-overreach canary: a slice of `E` holding `E::A(5)` and then
`E::B(7)` is valid although every byte that neither variant reads (2-3 of
`A`, 4-7 of `B`) is uninitialized. -/
theorem canary_bytes_ref_slice_enum_padding_uninit :
    sliceRefValid aETy
        [.init 0 none, .init 0 none, .uninit, .uninit,
         .init 5 none, .init 0 none, .init 0 none, .init 0 none,
         .init 1 none, .init 0 none, .init 7 none, .init 0 none,
         .uninit, .uninit, .uninit, .uninit] 2 = .ok () :=
  rfl

/-- Guard `bytes_v2_ptr_or_ref_alloc_ids_option`: returning `Some` of a
`*const u8` or a `&u8` into a callee-allocated `.rodata` allocation faults
with `.fault .unsupported`, because `ptrOrRefAllocIds` looks through the
`Option` payload. -/
theorem refute_step_v2_return_rodata_option_ptr :
    let roMem : MemoryState := {
      allocations := [{
        allocId := 1
        alignLog2 := 0
        mutability := .shared
        bytes := [.init 1 none]
        live := true
      }]
      nextAllocId := 2
    }
    let bb : BasicBlock :=
      { statements := [], terminator := .return_, cleanup := false }
    let ptrBody : Body := {
      argumentCount := 0
      locals := [.option (.rawPtr .shared (.int .i8 false))]
      basicBlocks := [bb]
    }
    let refBody : Body := {
      argumentCount := 0
      locals := [.option (.ref .shared (.int .i8 false))]
      basicBlocks := [bb]
    }
    let frame : FrameState := {
      defId := 0
      blockIdx := 0
      stmtIdx := 0
      locals :=
        [.immediate (some (.optionVal (some (.ptr ⟨some 1, 0, .isize⟩))))]
    }
    (match evalTerminatorV2 ptrBody bb frame roMem { allocations := [] } with
     | .fault .unsupported => True
     | _ => False) ∧
    (match evalTerminatorV2 refBody bb frame roMem { allocations := [] } with
     | .fault .unsupported => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Guard `bytes_v2_slice_uninhabited_elem`: `refValidInMem` rejects
positive-length `&[!]` and `&mut [!]` slices (both provenance-free dangling
pointers and provenance-backed allocations) with `.error .undefined`. -/
theorem refute_bytes_v2_slice_uninhabited_elem :
    let mutMem : MemoryState := {
      allocations := [{
        allocId := 2
        alignLog2 := 0
        mutability := .mut
        bytes := []
        live := true
      }]
      nextAllocId := 3
    }
    refValidInMem MemoryState.empty .shared (.slice .never)
      (.slicePtr ⟨none, 1, .isize⟩ 1) = .error .undefined ∧
    refValidInMem MemoryState.empty .mut (.slice .never)
      (.slicePtr ⟨none, 1, .isize⟩ 2) = .error .undefined ∧
    refValidInMem mutMem .shared (.slice .never)
      (.slicePtr ⟨some 2, 0, .isize⟩ 1) = .error .undefined ∧
    refValidInMem mutMem .mut (.slice .never)
      (.slicePtr ⟨some 2, 0, .isize⟩ 1) = .error .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Helper memory holding a live outer `&u32` slot (allocId 2) pointing to a
live initialized `u32` (allocId 1, value `7`) and a second outer slot
(allocId 3) pointing to a dead `u32` allocation (allocId 4). -/
private noncomputable def nestedU32Mem : MemoryState :=
  let liveInnerPtrBytes : List AllocByte :=
    [.init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
     .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1)]
  let deadInnerPtrBytes : List AllocByte :=
    [.init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4),
     .init 0 (some 4), .init 0 (some 4), .init 0 (some 4), .init 0 (some 4)]
  { allocations := [
      { allocId := 1, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := true },
      { allocId := 2, alignLog2 := 3, mutability := .mut,
        bytes := liveInnerPtrBytes, live := true },
      { allocId := 3, alignLog2 := 3, mutability := .shared,
        bytes := deadInnerPtrBytes, live := true },
      { allocId := 4, alignLog2 := 2, mutability := .shared,
        bytes := [.init 7 none, .init 0 none, .init 0 none, .init 0 none],
        live := false }
    ],
    nextAllocId := 5 }

/-- Guard `bytes_v2_ref_valid_shared_int_ref_mut_only_shared`: `refValidInMem`
rejects `&mut (&u32)` with `.unsupported` even on a live `.mut` outer
allocation holding a valid inner `&u32`. -/
theorem refute_bytes_v2_ref_valid_shared_int_ref_mut_only_shared :
    (match refValidInMem nestedU32Mem .mut (.ref .shared (.int .i32 false))
        (.ptr ⟨some 2, 0, .isize⟩) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Guard `bytes_v2_ref_valid_nested_inner_ref`: `refValidInMem` on a live
`&&u32` whose inner `&u32` points to a dead allocation faults `.undefined`. -/
theorem refute_bytes_v2_ref_valid_nested_inner_ref :
    (match refValidInMem nestedU32Mem .shared (.ref .shared (.int .i32 false))
        (.ptr ⟨some 3, 0, .isize⟩) with
     | .error .undefined => True
     | _ => False) ∧
    (match refValidInMem nestedU32Mem .shared (.ref .shared (.int .i32 false))
        (.ptr ⟨some 2, 0, .isize⟩) with
     | .ok () => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Allocation 1 holds a live `bool`; allocation 2 a `&bool` pointing at it
and allocation 3 a `&bool` pointing at the missing allocation 9. -/
private noncomputable def nestedBoolMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .shared,
      bytes := [.init 1 none], live := true },
    { allocId := 2, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 1)), live := true },
    { allocId := 3, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 9)), live := true }]
  nextAllocId := 4
}

/-- Guard `bytes_v2_ref_valid_nested_inner`: a `&&bool` is valid only if the
`&bool` it points at is, so one whose inner reference dangles is invalid. -/
theorem refute_bytes_v2_ref_valid_nested_inner :
    refValidInMem nestedBoolMem .shared (.ref .shared .bool)
        (.ptr ⟨some 3, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedBoolMem .shared (.ref .shared .bool)
        (.ptr ⟨some 2, 0, .isize⟩) = .ok () :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_v2_ref_valid_nested_shared_only`: a two-level reference is
only ever shared, so `&mut &bool` validity is `.unsupported` even over valid
memory. -/
theorem refute_bytes_v2_ref_valid_nested_shared_only :
    (match refValidInMem nestedBoolMem .mut (.ref .shared .bool)
        (.ptr ⟨some 2, 0, .isize⟩) with
     | .error .unsupported => True
     | _ => False) :=
  trivial

/-- Allocation 1 holds a live `bool` in mutable memory and allocation 4 one in
shared memory; allocation 2 holds a reference to allocation 1 and allocation 3
one to allocation 4. -/
private noncomputable def nestedMutBoolMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 1 none], live := true },
    { allocId := 2, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 1)), live := true },
    { allocId := 3, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 4)), live := true },
    { allocId := 4, alignLog2 := 0, mutability := .shared,
      bytes := [.init 1 none], live := true }]
  nextAllocId := 5
}

/-- Guard `bytes_v2_ref_valid_nested_inner_mut_alloc`: a `& &mut bool` whose
inner reference points into shared memory is invalid, while one pointing into
mutable memory is valid, and a `& &mut ()` (ZST pointee) pointing into live
shared memory is valid (matching `refValidInMem` for `&mut ()`). -/
theorem refute_bytes_v2_ref_valid_nested_inner_mut_alloc :
    refValidInMem nestedMutBoolMem .shared (.ref .mut .bool)
        (.ptr ⟨some 3, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedMutBoolMem .shared (.ref .mut .bool)
        (.ptr ⟨some 2, 0, .isize⟩) = .ok () ∧
    refValidInMem nestedMutBoolMem .shared (.ref .mut .unit)
        (.ptr ⟨some 3, 0, .isize⟩) = .ok () :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_v2_ref_valid_nested_inner_mut_checked`: the mutable-memory
check applies to an inner `&mut bool` but not to an inner `&bool`, which may
point into shared memory. -/
theorem refute_bytes_v2_ref_valid_nested_inner_mut_checked :
    refValidInMem nestedMutBoolMem .shared (.ref .mut .bool)
        (.ptr ⟨some 3, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedMutBoolMem .shared (.ref .shared .bool)
        (.ptr ⟨some 3, 0, .isize⟩) = .ok () :=
  ⟨rfl, rfl⟩

/-- Allocation 1 is the shared-memory heap buffer of the `Box<bool>` handle in
allocation 5, and allocation 6 holds a reference to that handle. -/
private noncomputable def nestedBoxMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .shared,
      bytes := [.init 1 none], live := true },
    { allocId := 5, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 1)), live := true },
    { allocId := 6, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 5)), live := true }]
  nextAllocId := 7
}

/-- Guard `bytes_v2_ref_valid_nested_inner_mut_heap`: the inner `&mut Box<bool>`
of a `& &mut Box<bool>` must own a mutable heap buffer, as `&mut Box<bool>`
must, so one whose buffer is in shared memory is invalid, while the inner
`&Box<bool>` of a `&&Box<bool>` may own a shared one. -/
theorem refute_bytes_v2_ref_valid_nested_inner_mut_heap :
    refValidInMem nestedBoxMem .shared (.ref .mut (.box .bool))
        (.ptr ⟨some 6, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedBoxMem .shared (.ref .shared (.box .bool))
        (.ptr ⟨some 6, 0, .isize⟩) = .ok () ∧
    refValidInMem nestedBoxMem .mut (.box .bool) (.ptr ⟨some 5, 0, .isize⟩) =
      .error .undefined :=
  ⟨rfl, rfl, rfl⟩

/-- Reading `*x` of a `& &mut bool` local re-validates the inner `&mut bool`:
it faults when that reference points into shared memory or dangles. -/
theorem refute_step_v2_deref_copy_mut_ref_invalid :
    (match readPlaceV2 [.unit, .ref .shared (.ref .mut .bool)]
        [.immediate none, .immediate (some (.ptr ⟨some 3, 0, .isize⟩))]
        nestedMutBoolMem false ⟨1, [.deref]⟩ with
     | .error .undefined => True
     | _ => False) ∧
    (match readPlaceV2 [.unit, .ref .shared (.ref .mut .bool)]
        [.immediate none, .immediate (some (.ptr ⟨some 3, 0, .isize⟩))]
        nestedBoolMem false ⟨1, [.deref]⟩ with
     | .error .undefined => True
     | _ => False) :=
  ⟨trivial, trivial⟩

/-- Anti-overreach canary: reading `*x` of a `& &mut bool` local copies out
the valid inner `&mut bool`, as a match guard on `&mut self` does. -/
theorem positive_step_v2_deref_copy_mut_ref :
    (match readPlaceV2 [.unit, .ref .shared (.ref .mut .bool)]
        [.immediate none, .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]
        nestedMutBoolMem false ⟨1, [.deref]⟩ with
     | .ok (ty, some (.ptr p), _, _) =>
       MirTy.beq ty (.ref .mut .bool) &&
         (match p.allocId with | some 1 => true | _ => false)
     | _ => false) = true :=
  rfl

/-- Anti-overreach canary: reading `*x` of a `&&bool` local copies out the
valid inner `&bool`. -/
theorem positive_step_v2_deref_copy_shared_ref :
    (match readPlaceV2 [.unit, .ref .shared (.ref .shared .bool)]
        [.immediate none, .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]
        nestedBoolMem false ⟨1, [.deref]⟩ with
     | .ok (ty, some (.ptr p), _, _) =>
       MirTy.beq ty (.ref .shared .bool) &&
         (match p.allocId with | some 1 => true | _ => false)
     | _ => false) = true :=
  rfl

/-- Canary: no place dereferences twice, so `&**x` of a `&&bool` local is not
an address Profile v2 computes. -/
theorem canary_step_v2_place_addr_double_deref :
    (match placeAddrV2 [.unit, .ref .shared (.ref .shared .bool)]
        [.immediate none, .immediate (some (.ptr ⟨some 2, 0, .isize⟩))]
        nestedBoolMem true 1 [.deref, .deref] with
     | .error _ => True
     | .ok _ => False) :=
  trivial

/-- Anti-overreach canary: empty `&[] : &[!]` (`len = 0`) and positive-length
inhabited ZST `&[()]` slices remain valid under `refValidInMem`. -/
theorem positive_bytes_v2_slice_empty_never_and_zst_unit :
    refValidInMem MemoryState.empty .shared (.slice .never)
      (.slicePtr ⟨none, 1, .isize⟩ 0) = .ok () ∧
    refValidInMem MemoryState.empty .shared (.slice .unit)
      (.slicePtr ⟨none, 1, .isize⟩ 3) = .ok () :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_v2_eval_const_lit_nonzero_zero`: `evalConstLitV2` faults
`.undefined` on the all-zero bit pattern for `MirTy.nonZero`. -/
theorem refute_bytes_v2_eval_const_lit_nonzero_zero :
    evalConstLitV2 (.nonZero .i32 false) (.scalar (BitVec.ofNat 128 0)) =
      .error .undefined :=
  rfl

/-- Memory for nested wide-reference (`&&str`, `&&[u8]`, `& &mut [u8]`)
refutations:
- allocation 1: 2-byte mutable buffer `[65, 66]` (`"AB"`);
- allocation 2: 2-byte shared buffer `[65, 66]`;
- allocation 3: 16-byte slot holding a wide pointer `(alloc 1, off 0, len 2)`;
- allocation 4: 16-byte slot holding a wide pointer `(alloc 2, off 0, len 2)`;
- allocation 5: 16-byte slot holding an OOB wide pointer
  `(alloc 1, off 0, len 3)`;
- allocation 6: 8-byte (too-short) slot holding only the pointer half of a wide
  reference. -/
private noncomputable def nestedWideRefMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 0, mutability := .mut,
      bytes := [.init 65 none, .init 66 none], live := true },
    { allocId := 2, alignLog2 := 0, mutability := .shared,
      bytes := [.init 65 none, .init 66 none], live := true },
    { allocId := 3, alignLog2 := 3, mutability := .shared,
      bytes := List.replicate 8 (.init 0 (some 1)) ++
        [.init 2 none] ++ List.replicate 7 (.init 0 none),
      live := true },
    { allocId := 4, alignLog2 := 3, mutability := .shared,
      bytes := List.replicate 8 (.init 0 (some 2)) ++
        [.init 2 none] ++ List.replicate 7 (.init 0 none),
      live := true },
    { allocId := 5, alignLog2 := 3, mutability := .shared,
      bytes := List.replicate 8 (.init 0 (some 1)) ++
        [.init 3 none] ++ List.replicate 7 (.init 0 none),
      live := true },
    { allocId := 6, alignLog2 := 3, mutability := .shared,
      bytes := List.replicate 8 (.init 0 (some 1)), live := true }]
  nextAllocId := 7
}

/-- Guards `bytes_v2_ref_valid_nested_str_shared_only`,
`bytes_v2_ref_valid_nested_str_slot_bounds`,
`bytes_v2_ref_valid_nested_str_inner`, and
`bytes_v2_ref_valid_nested_str_inner_mut`: `&&str` and `& &mut str` admit only
a shared outer reference to a live 16-byte slot holding a valid inner `str`
reference whose mutability matches the inner backing allocation. -/
theorem refute_bytes_v2_ref_valid_nested_str :
    refValidInMem nestedWideRefMem .mut (.ref .shared .str)
        (.ptr ⟨some 4, 0, .isize⟩) = .error .unsupported ∧
    refValidInMem nestedWideRefMem .mut (.ref .mut .str)
        (.ptr ⟨some 3, 0, .isize⟩) = .error .unsupported ∧
    refValidInMem nestedWideRefMem .shared (.ref .shared .str)
        (.ptr ⟨some 6, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedWideRefMem .shared (.ref .shared .str)
        (.ptr ⟨some 5, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedWideRefMem .shared (.ref .mut .str)
        (.ptr ⟨some 4, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedWideRefMem .shared (.ref .mut .str)
        (.ptr ⟨some 3, 0, .isize⟩) = .ok () ∧
    refValidInMem nestedWideRefMem .shared (.ref .shared .str)
        (.ptr ⟨some 4, 0, .isize⟩) = .ok () :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `bytes_v2_ref_valid_nested_slice_shared_only`,
`bytes_v2_ref_valid_nested_slice_slot_bounds`,
`bytes_v2_ref_valid_nested_slice_inner`, and
`bytes_v2_ref_valid_nested_slice_inner_mut`: `&&[u8]` and `& &mut [u8]` admit
only a shared outer reference to a live 16-byte slot holding a valid inner
slice reference whose mutability matches the inner backing allocation. -/
theorem refute_bytes_v2_ref_valid_nested_slice :
    refValidInMem nestedWideRefMem .mut (.ref .shared (.slice (.int .i8 false)))
        (.ptr ⟨some 4, 0, .isize⟩) = .error .unsupported ∧
    refValidInMem nestedWideRefMem .shared
        (.ref .shared (.slice (.ref .shared (.int .i8 false))))
        (.ptr ⟨some 4, 0, .isize⟩) = .error .unsupported ∧
    refValidInMem nestedWideRefMem .shared (.ref .shared (.slice (.int .i8 false)))
        (.ptr ⟨some 6, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedWideRefMem .shared (.ref .shared (.slice (.int .i8 false)))
        (.ptr ⟨some 5, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedWideRefMem .shared (.ref .mut (.slice (.int .i8 false)))
        (.ptr ⟨some 4, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedWideRefMem .shared (.ref .mut (.slice (.int .i8 false)))
        (.ptr ⟨some 3, 0, .isize⟩) = .ok () ∧
    refValidInMem nestedWideRefMem .shared (.ref .shared (.slice (.int .i8 false)))
        (.ptr ⟨some 4, 0, .isize⟩) = .ok () :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Memory where allocation 2 is a 16-byte (align 8) `&[Box<[u64]>]` slot
pointing at allocation 1 (a 1-element slice of `Box<[u64]>`), whose
`Box<[u64]>` has length 2 (`2 * 8 = 16` bytes, align 8) and cycles back to the
outer slot allocation 2. Allocation 3 holds a distinct 16-byte `[u64; 2]`
buffer, allocation 4 holds a `Box<[u64]>` pointing at allocation 3 (`len = 2`),
and allocation 5 holds `&[Box<[u64]>]` pointing at allocation 4 (`len = 1`). -/
private noncomputable def nestedSliceBoxAliasMem : MemoryState := {
  allocations := [
    { allocId := 1, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 2)) ++
        [.init 2 none] ++ List.replicate 7 (.init 0 none),
      live := true },
    { allocId := 2, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 1)) ++
        [.init 1 none] ++ List.replicate 7 (.init 0 none),
      live := true },
    { allocId := 3, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 16 (.init 7 none), live := true },
    { allocId := 4, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 3)) ++
        [.init 2 none] ++ List.replicate 7 (.init 0 none),
      live := true },
    { allocId := 5, alignLog2 := 3, mutability := .mut,
      bytes := List.replicate 8 (.init 0 (some 4)) ++
        [.init 1 none] ++ List.replicate 7 (.init 0 none),
      live := true }]
  nextAllocId := 6
}

/-- Guard `bytes_v2_ref_valid_nested_slice_outer_alias`: a heap buffer owned by
an element of `&&[Box<[u64]>]` cannot alias the outer reference slot. -/
theorem refute_bytes_v2_ref_valid_nested_slice_outer_alias :
    refValidInMem nestedSliceBoxAliasMem .shared
        (.ref .shared (.slice (.box (.slice (.int .i64 false)))))
        (.ptr ⟨some 2, 0, .isize⟩) = .error .undefined ∧
    refValidInMem nestedSliceBoxAliasMem .shared
        (.ref .shared (.slice (.box (.slice (.int .i64 false)))))
        (.ptr ⟨some 5, 0, .isize⟩) = .ok () :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_v2_eval_const_lit_float_width`: `evalConstLitV2` refuses a
`MirTy.float` literal wider than the float, and keeps an in-range bit pattern
(here a quiet NaN) exactly. -/
theorem refute_bytes_v2_eval_const_lit_float_width :
    evalConstLitV2 (.float .f32) (.scalar (BitVec.ofNat 128 0x100000000)) =
      .error .unsupported ∧
    evalConstLitV2 (.float .f32) (.scalar (BitVec.ofNat 128 0x7fc00001)) =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 0x7fc00001⟩) :=
  ⟨rfl, rfl⟩

noncomputable def vtBytesAlloc : Allocation := {
  allocId := 1
  alignLog2 := 2
  mutability := .mut
  bytes := [.init 1, .init 0, .init 0, .init 0]
  live := true
}

noncomputable def vtBytesMem : MemoryState := {
  allocations := [vtBytesAlloc]
  nextAllocId := 2
}

/-- Guard `bytes_v2_dyn_ref_valid_trait_id`: `refValidInMemWithVTables` rejects
a vtable whose `traitId` (`1`) differs from the static `.dynTrait 0` type. -/
theorem refute_bytes_v2_dyn_ref_valid_trait_id :
    let vtWrongTrait : VTableDesc := {
      traitId := 1
      concreteTy := .int .i32 false
      size := 4
      alignLog2 := 2
      methods := []
    }
    refValidInMemWithVTables [vtWrongTrait] vtBytesMem .shared (.dynTrait 0)
      (.dynPtr ⟨some 1, 0, .isize⟩ 0) = .error .undefined :=
  rfl

/-- Guard `bytes_v2_dyn_ref_valid_layout`: `refValidInMemWithVTables` rejects a
vtable whose declared `size` (`8`) disagrees with
`layoutOfTyV2 (.int .i32 false)`. -/
theorem refute_bytes_v2_dyn_ref_valid_layout :
    let vtBadSize : VTableDesc := {
      traitId := 0
      concreteTy := .int .i32 false
      size := 8
      alignLog2 := 2
      methods := []
    }
    refValidInMemWithVTables [vtBadSize] vtBytesMem .shared (.dynTrait 0)
      (.dynPtr ⟨some 1, 0, .isize⟩ 0) = .error .undefined :=
  rfl

/-- Guard `bytes_v2_decode_dyn_ptr_prov_zero`: `decodePtrLikeV2` rejects wide
`dynTrait` pointer bytes whose metadata word lacks reserved provenance `0`. -/
theorem refute_bytes_v2_decode_dyn_ptr_prov_zero :
    let ptrBytes : List AllocByte := [
      .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
      .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1)
    ]
    let forgedMetaBytes : List AllocByte := [
      .init 0 none, .init 0 none, .init 0 none, .init 0 none,
      .init 0 none, .init 0 none, .init 0 none, .init 0 none
    ]
    decodePtrLikeV2 profileV2TargetEndian (.dynTrait 0)
      (ptrBytes ++ forgedMetaBytes) = .ok none :=
  rfl

/-- Guard `bytes_v2_raw_dyn_and_meta_vtable_valid`: `refsValidInMemWithVTables`
rejects out-of-bounds or trait-mismatched vtable IDs on `*const dyn Trait` and
`DynMetadata<dyn Trait>`. -/
theorem refute_bytes_v2_raw_dyn_and_meta_vtable_valid :
    let vt0 : VTableDesc := {
      traitId := 0
      concreteTy := .int .i32 false
      size := 4
      alignLog2 := 2
      methods := []
    }
    refsValidInMemWithVTables [vt0] vtBytesMem
      (.rawPtr .shared (.dynTrait 0)) (.dynPtr ⟨some 1, 0, .isize⟩ 1) = false ∧
    refsValidInMemWithVTables [vt0] vtBytesMem
      (.dynMetadata 0) (.dynMeta 1) = false :=
  ⟨rfl, rfl⟩

/-- Guard `bytes_v2_owned_roots_dyn_trait`: `ownedTreeOkWithVTablesV2` rejects
both (1) a ZST `&dyn Trait` pointing into an allocation owned by a `Box<u32>`
entry argument, and (2) a `&dyn Trait` whose concrete `Box<u32>` pointee owns
the allocation it lives in (`ownedRootSelfOkV2`). -/
theorem refute_bytes_v2_owned_roots_dyn_trait :
    let vtZst : VTableDesc := {
      traitId := 0
      concreteTy := .unit
      size := 0
      alignLog2 := 0
      methods := []
    }
    let vtBox : VTableDesc := {
      traitId := 0
      concreteTy := .box (.int .i32 false)
      size := 8
      alignLog2 := 3
      methods := []
    }
    let selfBoxAlloc : Allocation := {
      allocId := 1
      alignLog2 := 3
      mutability := .mut
      bytes := [
        .init 8 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
        .init 0 (some 1), .init 0 (some 1), .init 0 (some 1), .init 0 (some 1),
        .init 42 none, .init 0 none, .init 0 none, .init 0 none,
        .init 0 none, .init 0 none, .init 0 none, .init 0 none
      ]
      live := true
    }
    let selfBoxMem : MemoryState := {
      allocations := [selfBoxAlloc]
      nextAllocId := 2
    }
    ownedTreeOkWithVTablesV2 [vtZst] vtBytesMem
      [.ref .shared (.dynTrait 0), .box (.int .i32 false)]
      [.dynPtr ⟨some 1, 0, .isize⟩ 0, .boxPtr ⟨some 1, 0, .isize⟩ none] = false ∧
    ownedTreeOkWithVTablesV2 [vtBox] selfBoxMem
      [.ref .shared (.dynTrait 0)]
      [.dynPtr ⟨some 1, 0, .isize⟩ 0] = false :=
  ⟨rfl, rfl⟩

/-- Guards `bytes_ref_valid_fmt_formatter_mut_only` and
`bytes_ref_valid_fmt_formatter_alloc_live_mut`: `refValidInMem` refuses
`&Formatter` as `.unsupported`, faults `.undefined` on dead/immutable/OOB
`&mut Formatter`, and admits a live mutable allocation with at least 1 byte. -/
theorem refute_bytes_ref_valid_fmt_formatter :
    let mem : MemoryState :=
      { allocations :=
          [ { allocId := 1, alignLog2 := 3, mutability := .mut,
              bytes := [.init 0 none], live := true },
            { allocId := 2, alignLog2 := 3, mutability := .shared,
              bytes := [.init 0 none], live := true },
            { allocId := 3, alignLog2 := 3, mutability := .mut,
              bytes := [.init 0 none], live := false } ],
        nextAllocId := 4 }
    refValidInMem mem .shared .fmtFormatter (.ptr ⟨some 1, 0, .isize⟩) =
      .error .unsupported ∧
    refValidInMem mem .mut .fmtFormatter (.ptr ⟨some 2, 0, .isize⟩) =
      .error .undefined ∧
    refValidInMem mem .mut .fmtFormatter (.ptr ⟨some 3, 0, .isize⟩) =
      .error .undefined ∧
    refValidInMem mem .mut .fmtFormatter (.ptr ⟨some 1, 0, .isize⟩) =
      .ok () :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `bytes_v2_ref_valid_mut_str_mut_alloc`: non-empty `&mut str` requires
a mutable backing allocation, while `&str` accepts a shared allocation. -/
theorem refute_bytes_v2_ref_valid_mut_str_mut_alloc :
    refValidInMem nestedWideRefMem .mut .str
        (.slicePtr ⟨some 2, 0, .isize⟩ 2) = .error .undefined ∧
    refValidInMem nestedWideRefMem .mut .str
        (.slicePtr ⟨some 1, 0, .isize⟩ 2) = .ok () ∧
    refValidInMem nestedWideRefMem .shared .str
        (.slicePtr ⟨some 2, 0, .isize⟩ 2) = .ok () :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `bytes_adt_empty_decode_none`: `adtDecodeVariantV2` returns `.ok none`
(faulting `.undefined` in callers) for `.empty`-encoded uninhabited enums. -/
theorem refute_bytes_adt_empty_decode_none :
    adtDecodeVariantV2 profileV2TargetEndian
      ⟨76, 0, 4, .isize, true, [], 0, .i8, false, 0, 0, .empty⟩ [] =
      .ok none :=
  rfl

/-- Guard `bytes_adt_uninhabited_variant_decode_none`: decoding an uninhabited
variant carrying an oversized `FieldsShape::Union` payload (`B(u64, Empty)`
inside a 4-byte `Direct` enum) returns `.ok none` (UB) rather than failing
`.unsupported`, while inhabited variant `A(u8)` decodes normally. -/
theorem refute_bytes_adt_uninhabited_variant_decode_none :
    let ty : MirTy :=
      .adtEnum ⟨77, 4, 1, .isize, true, [0, 1, 2], 0, .i8, false, 0, 2,
          .direct⟩
        [.struct_ ⟨771, 4, 1, [1]⟩ [.int .i8 false],
         .struct_ ⟨772, 4, 1, [0, 0]⟩ [.int .i64 false, .never],
         .struct_ ⟨773, 4, 1, [2]⟩ [.int .i16 false]]
    decodeValV2 profileV2TargetEndian ty
      [.init 1 none, .init 0 none, .init 0 none, .init 0 none] =
      .ok none ∧
    decodeValV2 profileV2TargetEndian ty
      [.init 0 none, .init 7 none, .init 0 none, .init 0 none] =
      .ok (some (.adtVal 0 (.tuple [.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩]))) :=
  ⟨rfl, rfl⟩

/-- Guards `bytes_decode_simd_admitted_guard` and
`bytes_encode_simd_lane_check`: `decodeValV2` rejects non-admitted SIMD
descriptors (`size = 12` not divisible by `align = 16`) and `encodeSimdLaneV2`
rejects signedness-mismatched integer lanes. -/
theorem refute_bytes_simd_guards :
    let badSimdTy : MirTy := .simd (.int .i32 false) 3 4
    let bytes12 : List AllocByte := List.replicate 12 (AllocByte.init 0 none)
    let signedLane : Val := .scalar ⟨.i32, true, BitVec.ofNat 128 1⟩
    decodeValV2 .little badSimdTy bytes12 = .error .unsupported ∧
    encodeSimdLaneV2 .little (.int .i32 false) signedLane =
      .error .unsupported :=
  ⟨rfl, rfl⟩
/-- Guard `bytes_v2_eval_const_lit_fnptr_null`: `evalConstLitV2` faults
`.undefined` on a null `MirTy.fnPtr` literal, and accepts a non-zero 64-bit
scalar literal and a zero-sized `MirTy.fnDef` literal. -/
theorem refute_bytes_v2_eval_const_lit_fnptr_null :
    evalConstLitV2 (.fnPtr 7) (.scalar (BitVec.ofNat 128 0)) =
      .error .undefined ∧
    evalConstLitV2 (.fnPtr 7) (.scalar (BitVec.ofNat 128 0x1000)) =
      .ok (.scalar ⟨.isize, false, BitVec.ofNat 128 0x1000⟩) ∧
    evalConstLitV2 (.fnDef 11) .zeroSized = .ok .unit :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `bytes_v2_eval_const_lit_fnptr_overflow` and
`bytes_v2_decode_fnptr_zero_prov_null`: `ConstLit.fnPtr` refuses 64-bit
overflowing body ids, and decoding zero bytes with reserved symbolic provenance
`some 0` as `.fnPtr` faults `.undefined`. -/
theorem refute_bytes_v2_fnptr_zero_prov_guards :
    let zeroProvZero8 : List AllocByte := List.replicate 8 (.init 0 (some 0))
    let zeroProvOne8 : List AllocByte :=
      .init 1 (some 0) :: List.replicate 7 (.init 0 (some 0))
    evalConstLitV2 (.fnPtr 7) (.fnPtr (Nat.pow 2 64)) = .error .unsupported ∧
    evalConstLitV2 (.fnPtr 7) (.fnPtr 0) =
      .ok (.ptr ⟨some 0, UInt64.ofNat 1, .isize⟩) ∧
    decodeValV2 .little (.fnPtr 7) zeroProvZero8 = .error .undefined ∧
    decodeValV2 .little (.fnPtr 7) zeroProvOne8 =
      .ok (some (.ptr ⟨some 0, UInt64.ofNat 1, .isize⟩)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `union_data_bytes_reject_prov`: a pointer-free union (here
`MaybeUninit<u64>`) never holds pointer bytes, so decoding pointer bytes at it
fails closed with `.unsupported`; only pointer-bearing unions keep them. -/
theorem refute_union_data_bytes_reject_prov :
    let muU64 : MirTy :=
      .union_ ⟨78, 8, 3, [0, 0]⟩ [.unit, .struct_ ⟨79, 8, 3, [0]⟩ [.int .i64 false]]
    decodeValV2 profileV2TargetEndian muU64
      (List.replicate 8 (AllocByte.init 0 (some 1))) = .error .unsupported :=
  rfl

end GuardMutation
