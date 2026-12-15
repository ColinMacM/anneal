-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.Simd.Layout
public import Anneal.Simd.Codec

public section

namespace Anneal.Simd.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.Simd

/-!
# Decoupled End-to-End SIMD Canaries (`Anneal.Simd.Canaries`)

Positive and single-cause negative kernel-checked witnesses exercising
`MirTy.simd`, `CoreCallOp.{simdSplat, simdFromArray, simdToArray}`, the
lane-wise `CoreCallOp.simd{Add, ..., Ge}` intrinsics,
`layoutOfTyV2`, `evalPtrToPtrCastV2`, `encodeValV2`/`decodeValV2`,
`evalTransmuteV2`, and `memZeroed` purely by kernel `rfl` reduction.
-/

@[expose] def simdU32x4 : MirTy := portableSimdTy (.int .i32 false) 4 4

@[expose] def simdU32x3Packed : MirTy := portableSimdTy (.int .i32 false) 3 2

@[expose] def u32Val (n : Nat) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩

@[expose] def i32Val (n : Nat) : Val :=
  .scalar ⟨.i32, true, BitVec.ofNat 128 n⟩

@[expose] def u8Ptr : PtrVal := ⟨some 1, 0, .isize⟩

/-! ## 1. Positive Canaries: `zerocopy` `KnownLayout` Pointer Casts -/

/-- Pointer casts `*mut u8 -> *mut T` succeed identically for all 10
`google/zerocopy --cfg feature="simd"` `x86_64` vector types (matching
`KnownLayout::raw_from_ptr_len`'s `bytes.cast::<Self>()`). -/
theorem canary_zerocopy_x86_64_simd_ptr_casts :
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m128Ty) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m128dTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m128iTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m256Ty) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m256dTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m256iTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m512Ty) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m512dTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m512iTy) = .ok (.ptr u8Ptr) ∧
    evalPtrToPtrCastV2 (.rawPtr .mut (.int .i8 false)) (.ptr u8Ptr)
      (.rawPtr .mut m512bhTy) = .ok (.ptr u8Ptr) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Positive Canaries: Portable SIMD Ops, Codec & Transmute -/

/-- `Simd<u32, 4>` and packed `Simd<u32, 3>` admit `layoutOfTyV2`, `simdSplat`,
`simdFromArray`, `simdToArray`, byte encode/decode round-trip, `memZeroed`, and
transmutes with `[u32; 4]` / `[u8; 16]`. -/
theorem canary_portable_simd_ops_and_codec :
    let v4 := Val.array [u32Val 0x04030201, u32Val 0x08070605,
      u32Val 0x0c0b0a09, u32Val 0x100f0e0d]
    let v3 := Val.array [u32Val 7, u32Val 7, u32Val 7]
    layoutOfTyV2 simdU32x4 = some ⟨16, 4⟩ ∧
    layoutOfTyV2 simdU32x3Packed = some ⟨12, 2⟩ ∧
    execCoreCallOp MemoryState.empty (.simdSplat simdU32x3Packed)
      [(.int .i32 false, u32Val 7)] simdU32x3Packed = .ok v3 ∧
    execCoreCallOp MemoryState.empty (.simdFromArray simdU32x4)
      [(.array (.int .i32 false) 4, v4)] simdU32x4 = .ok v4 ∧
    execCoreCallOp MemoryState.empty (.simdToArray simdU32x4)
      [(simdU32x4, v4)] (.array (.int .i32 false) 4) = .ok v4 ∧
    (match encodeValV2 .little simdU32x4 v4 with
      | .ok bs => decodeValV2 .little simdU32x4 bs = .ok (some v4)
      | .error _ => False) ∧
    execCoreCallOp MemoryState.empty (.memZeroed simdU32x4) [] simdU32x4 =
      .ok (.array [u32Val 0, u32Val 0, u32Val 0, u32Val 0]) ∧
    evalTransmuteV2 MemoryState.empty simdU32x4 v4 (.array (.int .i32 false) 4) =
      .ok v4 ∧
    evalTransmuteV2 MemoryState.empty (.array (.int .i32 false) 4) v4 simdU32x4 =
      .ok v4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Float-lane SIMD (`__m128` = 4 × `f32`, preserving exact NaN bit patterns)
round-trips identically through `encodeValV2` / `decodeValV2` and transmutes to
`[f32; 4]`. -/
theorem canary_m128_float_bits_roundtrip :
    let nanBits : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 0x7fc00001⟩
    let oneBits : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 0x3f800000⟩
    let vec := Val.array [nanBits, oneBits, nanBits, oneBits]
    (match encodeValV2 .little m128Ty vec with
      | .ok bs => decodeValV2 .little m128Ty bs = .ok (some vec)
      | .error _ => False) ∧
    evalTransmuteV2 MemoryState.empty m128Ty vec (.array (.float .f32) 4) =
      .ok vec :=
  ⟨rfl, rfl⟩

/-! ## 3. Single-Cause Negative Fail-Closed Canaries -/

/-- Single-cause rejections for invalid SIMD descriptors, uninitialized bytes,
mismatched lane counts, and mistyped `CoreCallOp` arguments. -/
theorem canary_simd_negative_fail_closed :
    let zeroLanes : MirTy := .simd (.int .i32 false) 0 2
    let tooManyLanes : MirTy := .simd (.int .i8 false) 32769 0
    let padded3x4 : MirTy := .simd (.int .i32 false) 3 4
    let underAligned : MirTy := .simd (.int .i32 false) 4 1
    let overAligned : MirTy := .simd (.int .i8 false) 16 30
    let uninit16 : List AllocByte :=
      .uninit :: List.replicate 15 (AllocByte.init 0 none)
    let short15 : List AllocByte := List.replicate 15 (AllocByte.init 0 none)
    layoutOfTyV2 zeroLanes = none ∧
    layoutOfTyV2 tooManyLanes = none ∧
    layoutOfTyV2 padded3x4 = none ∧
    layoutOfTyV2 underAligned = none ∧
    layoutOfTyV2 overAligned = none ∧
    decodeValV2 .little simdU32x4 uninit16 = .ok none ∧
    decodeValV2 .little simdU32x4 short15 = .error .unsupported ∧
    checkValV2 (.array [u32Val 1, u32Val 2, u32Val 3]) simdU32x4 = false ∧
    execCoreCallOp MemoryState.empty (.simdSplat simdU32x4)
      [(.int .i32 true, i32Val 1)] simdU32x4 = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdFromArray simdU32x4)
      [(.array (.int .i32 false) 3, .array [u32Val 1, u32Val 2, u32Val 3])]
      simdU32x4 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Lane-wise `core::intrinsics::simd` Binary Intrinsics -/

@[expose] def simdI32x4 : MirTy := portableSimdTy (.int .i32 true) 4 4

@[expose] def u32x4Val (a b c d : Nat) : Val :=
  .array [u32Val a, u32Val b, u32Val c, u32Val d]

@[expose] def i32x4Val (a b c d : Nat) : Val :=
  .array [i32Val a, i32Val b, i32Val c, i32Val d]

/-- Run the lane-wise intrinsic `op` on two operands of vector type `ty`. -/
@[expose] noncomputable def simdBin (op : CoreCallOp) (ty : MirTy) (l r : Val)
    (dstTy : MirTy) : Except FaultKind Val :=
  execCoreCallOp MemoryState.empty op [(ty, l), (ty, r)] dstTy

/-- Integer lanes use wrapping `simd_{add, sub, mul}`, truncating signed
`simd_{div, rem}`, arithmetic `simd_shr` on signed lanes, and bitwise
`simd_{and, or, xor}`, matching `Miri.Interpreter.IntrinsicSimd.eval`. Signed
`i32` lanes are written as their 32-bit two's-complement patterns
(`0xFFFFFFF9` is `-7`). -/
theorem canary_simd_lanewise_arith_bitwise_shift :
    simdBin (.simdAdd simdU32x4) simdU32x4 (u32x4Val 0xFFFFFFFF 1 2 3)
      (u32x4Val 1 1 1 1) simdU32x4 = .ok (u32x4Val 0 2 3 4) ∧
    simdBin (.simdSub simdU32x4) simdU32x4 (u32x4Val 0 5 6 7)
      (u32x4Val 1 1 1 1) simdU32x4 = .ok (u32x4Val 0xFFFFFFFF 4 5 6) ∧
    simdBin (.simdMul simdU32x4) simdU32x4 (u32x4Val 0x80000000 3 0 1)
      (u32x4Val 2 3 9 1) simdU32x4 = .ok (u32x4Val 0 9 0 1) ∧
    simdBin (.simdDiv simdI32x4) simdI32x4
      (i32x4Val 0xFFFFFFF9 7 9 100) (i32x4Val 2 0xFFFFFFFE 3 10) simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFD 0xFFFFFFFD 3 10) ∧
    simdBin (.simdRem simdI32x4) simdI32x4
      (i32x4Val 0xFFFFFFF9 7 9 100) (i32x4Val 2 0xFFFFFFFE 3 7) simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFF 1 0 2) ∧
    simdBin (.simdShl simdU32x4) simdU32x4 (u32x4Val 1 1 3 0xFFFFFFFF)
      (u32x4Val 31 0 2 4) simdU32x4 =
      .ok (u32x4Val 0x80000000 1 12 0xFFFFFFF0) ∧
    simdBin (.simdShr simdI32x4) simdI32x4 (i32x4Val 0xFFFFFFF8 8 0x80000000 1)
      (i32x4Val 1 1 31 0) simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFC 4 0xFFFFFFFF 1) ∧
    simdBin (.simdShr simdU32x4) simdU32x4 (u32x4Val 0xFFFFFFF8 8 0x80000000 1)
      (u32x4Val 1 1 31 0) simdU32x4 = .ok (u32x4Val 0x7FFFFFFC 4 1 1) ∧
    simdBin (.simdAnd simdU32x4) simdU32x4 (u32x4Val 0xF0 0xFF 0 1)
      (u32x4Val 0x3C 0x0F 7 1) simdU32x4 = .ok (u32x4Val 0x30 0x0F 0 1) ∧
    simdBin (.simdOr simdU32x4) simdU32x4 (u32x4Val 0xF0 0xFF 0 1)
      (u32x4Val 0x3C 0x0F 7 1) simdU32x4 = .ok (u32x4Val 0xFC 0xFF 7 1) ∧
    simdBin (.simdXor simdU32x4) simdU32x4 (u32x4Val 0xF0 0xFF 0 1)
      (u32x4Val 0x3C 0x0F 7 1) simdU32x4 = .ok (u32x4Val 0xCC 0xF0 7 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Comparisons return `!0` (all ones) for true and `0` for false in a signed
or unsigned mask vector with the operand's lane width, and compare signed
lanes as signed integers (`-1 < 1`) and unsigned lanes as unsigned
(`0xFFFFFFFF > 1`). -/
theorem canary_simd_lanewise_comparison_masks :
    let l := u32x4Val 0xFFFFFFFF 1 2 3
    let r := u32x4Val 1 1 3 2
    simdBin (.simdEq simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0 0xFFFFFFFF 0 0) ∧
    simdBin (.simdNe simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFF 0 0xFFFFFFFF 0xFFFFFFFF) ∧
    simdBin (.simdLt simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0 0 0xFFFFFFFF 0) ∧
    simdBin (.simdLt simdI32x4) simdI32x4 (i32x4Val 0xFFFFFFFF 1 2 3)
      (i32x4Val 1 1 3 2) simdI32x4 = .ok (i32x4Val 0xFFFFFFFF 0 0xFFFFFFFF 0) ∧
    simdBin (.simdLe simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0 0xFFFFFFFF 0xFFFFFFFF 0) ∧
    simdBin (.simdGt simdU32x4) simdU32x4 l r simdI32x4 =
      .ok (i32x4Val 0xFFFFFFFF 0 0 0xFFFFFFFF) ∧
    simdBin (.simdGe simdU32x4) simdU32x4 l r simdU32x4 =
      .ok (u32x4Val 0xFFFFFFFF 0xFFFFFFFF 0 0xFFFFFFFF) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A zero divisor lane, signed `i32::MIN / -1` or `i32::MIN % -1`, and a shift
amount that is at least the lane width or negative are undefined behavior;
float lanes, a mask of another lane width, and an operand whose type is not
`ty` fail closed. -/
theorem canary_simd_lanewise_ub_and_fail_closed :
    simdBin (.simdDiv simdU32x4) simdU32x4 (u32x4Val 1 2 3 4)
      (u32x4Val 1 1 0 1) simdU32x4 = .error .undefined ∧
    simdBin (.simdRem simdU32x4) simdU32x4 (u32x4Val 1 2 3 4)
      (u32x4Val 1 0 1 1) simdU32x4 = .error .undefined ∧
    simdBin (.simdDiv simdI32x4) simdI32x4 (i32x4Val 0 0 0 0x80000000)
      (i32x4Val 1 1 1 0xFFFFFFFF) simdI32x4 = .error .undefined ∧
    simdBin (.simdRem simdI32x4) simdI32x4 (i32x4Val 0x80000000 0 0 0)
      (i32x4Val 0xFFFFFFFF 1 1 1) simdI32x4 = .error .undefined ∧
    simdBin (.simdShl simdU32x4) simdU32x4 (u32x4Val 1 1 1 1)
      (u32x4Val 0 1 32 1) simdU32x4 = .error .undefined ∧
    simdBin (.simdShr simdI32x4) simdI32x4 (i32x4Val 1 1 1 1)
      (i32x4Val 0 0xFFFFFFFF 1 1) simdI32x4 = .error .undefined ∧
    simdBin (.simdAdd m128Ty) m128Ty (u32x4Val 0 0 0 0) (u32x4Val 0 0 0 0)
      m128Ty = .error .unsupported ∧
    simdBin (.simdEq simdU32x4) simdU32x4 (u32x4Val 0 0 0 0)
      (u32x4Val 0 0 0 0) (.simd (.int .i16 true) 4 3) = .error .unsupported ∧
    execCoreCallOp MemoryState.empty (.simdAdd simdU32x4)
      [(simdU32x4, u32x4Val 0 0 0 0), (simdI32x4, i32x4Val 0 0 0 0)]
      simdU32x4 = .error .unsupported :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Simd.Canaries

end
