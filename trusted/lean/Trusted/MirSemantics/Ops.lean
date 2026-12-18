-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.BitVec.BasicAux
-- `Char.toNat` is not transitively re-exported in Lean 4 `module` mode.
public import Init.Data.Char.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# Scalar Arithmetic and Operator Semantics (`Trusted.MirSemantics.Ops`)

Pure bitvector/integer helpers, scalar decoding and truncation, and binary and
unary operator evaluation rules for $M_{\text{anneal}}$.
-/

/-- Euclidean integer modulo (`x % m` with `m > 0`) over
`Init.Data.Int.Basic`, matching Rust's `rem_euclid` used for shift-amount
masking in `compiler/rustc_const_eval/src/interpret/operator.rs`
(`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "let rem = shift_amount.rem_euclid(l_bits.into());" -/
noncomputable def intEmod : Int → Int → Int
  | .ofNat m, n => .ofNat (Nat.mod m (Int.natAbs n))
  | .negSucc m, n =>
    Int.subNatNat (Int.natAbs n) (Nat.succ (Nat.mod m (Int.natAbs n)))

/-- Truncated integer division towards zero (`intTdiv`) over
`Init.Data.Int.Basic`, matching Rust's integer `/` operator
(`i128::overflowing_div` / `u128::overflowing_div` in
`compiler/rustc_const_eval/src/interpret/operator.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`). -/
noncomputable def intTdiv : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (Nat.div m n)
  | .ofNat m, .negSucc n => Int.neg (.ofNat (Nat.div m (Nat.succ n)))
  | .negSucc m, .ofNat n => Int.neg (.ofNat (Nat.div (Nat.succ m) n))
  | .negSucc m, .negSucc n => .ofNat (Nat.div (Nat.succ m) (Nat.succ n))

/-- Truncated integer remainder towards zero (`intTmod`) over
`Init.Data.Int.Basic`, matching Rust's integer `%` operator
(`i128::overflowing_rem` / `u128::overflowing_rem` in
`compiler/rustc_const_eval/src/interpret/operator.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`). -/
noncomputable def intTmod : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (Nat.mod m n)
  | .ofNat m, .negSucc n => .ofNat (Nat.mod m (Nat.succ n))
  | .negSucc m, .ofNat n => Int.neg (.ofNat (Nat.mod (Nat.succ m) n))
  | .negSucc m, .negSucc n =>
    Int.neg (.ofNat (Nat.mod (Nat.succ m) (Nat.succ n)))

/-- Arithmetic right shift on `Int` over `Init.Data.Nat.Bitwise.Basic`,
matching `l.checked_shr(shift_amount)` in
`compiler/rustc_const_eval/src/interpret/operator.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`). -/
noncomputable def intShiftRight : Int → Nat → Int
  | .ofNat n, s => .ofNat (Nat.shiftRight n s)
  | .negSucc n, s => .negSucc (Nat.shiftRight n s)

/-- Left shift on `Int` over `Init.Data.Nat.Bitwise.Basic`, matching
`l.checked_shl(shift_amount)` in
`compiler/rustc_const_eval/src/interpret/operator.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`). -/
noncomputable def intShiftLeft : Int → Nat → Int
  | .ofNat n, s => .ofNat (Nat.shiftLeft n s)
  | .negSucc n, s => .negSucc ((Nat.shiftLeft (n + 1) s) - 1)

/-- Bitwise complement (`!x = -x - 1`) on mathematical `Int`, matching
`UnOp::Not` in `compiler/rustc_const_eval/src/interpret/operator.rs`
(`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`). -/
noncomputable def intNot : Int → Int
  | .ofNat n => .negSucc n
  | .negSucc n => .ofNat n

/-- Extract `len` bits starting at bit `start` (`BitVec.extractLsb'`) using
only `Init.Data.BitVec.BasicAux`. -/
noncomputable def bvExtractLsb' {n : Nat} (start len : Nat) (x : BitVec n) :
    BitVec len :=
  BitVec.ofNat len (Nat.shiftRight x.toNat start)

/-- Extract bits `hi` down to `lo` inclusive (`BitVec.extractLsb`). -/
noncomputable def bvExtractLsb {n : Nat} (hi lo : Nat) (x : BitVec n) :
    BitVec (hi - lo + 1) :=
  bvExtractLsb' lo (hi - lo + 1) x

/-- Two's-complement signed integer interpretation of `BitVec n`
(`BitVec.toInt`). -/
noncomputable def bvToInt {n : Nat} (x : BitVec n) : Int :=
  if 2 * x.toNat < Nat.pow 2 n then
    Int.ofNat x.toNat
  else
    Int.ofNat x.toNat - Int.ofNat (Nat.pow 2 n)

/-- Wrap mathematical `Int` into `BitVec n` (`BitVec.ofInt`). -/
noncomputable def bvOfInt (n : Nat) (i : Int) : BitVec n :=
  BitVec.ofNat n (intEmod i (Int.ofNat (Nat.pow 2 n))).toNat

/-- Zero-extend `BitVec w` to width `v` (`BitVec.zeroExtend` for `w ≤ v`). -/
noncomputable def bvZeroExtend {w : Nat} (v : Nat) (x : BitVec w) : BitVec v :=
  BitVec.ofNat v x.toNat

/-- Sign-extend `BitVec w` to width `v` (`BitVec.signExtend`). -/
noncomputable def bvSignExtend {w : Nat} (v : Nat) (x : BitVec w) : BitVec v :=
  bvOfInt v (bvToInt x)

/-- Truncate a 128-bit bitvector to the low `w.bitWidth` bits, zero-extended
back to `BitVec 128`, matching `rustc_abi::Size::truncate`
(`compiler/rustc_abi/src/lib.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and `Miri.ABI.Size.truncate`
(`vendor/lean-miri/Miri/ABI/Size.lean`):

> "pub fn truncate(self, value: u128) -> u128" -/
noncomputable def truncateBits (w : IntWidth) (value : BitVec 128) :
    BitVec 128 :=
  let low := bvExtractLsb (w.bitWidth - 1) 0 value
  bvZeroExtend 128 low

/-- Sign-extend the low `w.bitWidth` bits of `value` to a mathematical `Int`,
matching `rustc_abi::Size::sign_extend` (`compiler/rustc_abi/src/lib.rs`,
`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.ABI.Size.signExtend` (`vendor/lean-miri/Miri/ABI/Size.lean`):

> "pub fn sign_extend(self, value: u128) -> i128" -/
noncomputable def signExtendBits (w : IntWidth) (value : BitVec 128) : Int :=
  let low := bvExtractLsb (w.bitWidth - 1) 0 value
  bvToInt (bvSignExtend 128 low)

/-- Bitwise AND on `BitVec 128` over `Init.Data.Nat.Bitwise.Basic`. -/
noncomputable def bvAnd (x y : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (Nat.land x.toNat y.toNat)

/-- Bitwise OR on `BitVec 128` over `Init.Data.Nat.Bitwise.Basic`. -/
noncomputable def bvOr (x y : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (Nat.lor x.toNat y.toNat)

/-- Bitwise XOR on `BitVec 128` over `Init.Data.Nat.Bitwise.Basic`. -/
noncomputable def bvXor (x y : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (Nat.xor x.toNat y.toNat)

/-- Minimum signed integer representable at width `w` (`-2^(w.bitWidth - 1)`),
matching `rustc_abi::Size::signed_int_min` (`compiler/rustc_abi/src/lib.rs`,
`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.ABI.Size.signedIntMin` (`vendor/lean-miri/Miri/ABI/Size.lean`):

> "pub fn signed_int_min(&self) -> i128" -/
noncomputable def signedMinInt (w : IntWidth) : Int :=
  Neg.neg (HPow.hPow (2 : Int) (w.bitWidth - 1))

namespace ScalarVal

/-- Check that `v.bits` fits within `v.width.bitWidth` bits
(`truncateBits v.width v.bits == v.bits`), matching `ScalarInt::check_data`
(`compiler/rustc_middle/src/ty/consts/int.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "debug_assert_eq!(self.size().truncate(self.data), { self.data }, ...);" -/
noncomputable def wf (v : ScalarVal) : Bool :=
  truncateBits v.width v.bits == v.bits

end ScalarVal

/-- Decode the mathematical integer value of `sv` after masking to `sv.width`
bits, matching `ScalarInt::to_int` and `ScalarInt::to_uint`
(`compiler/rustc_middle/src/ty/consts/int.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.IntegerOps.decode`
(`vendor/lean-miri/Miri/Interpreter/IntegerOps.lean`). -/
noncomputable def decodeScalar (sv : ScalarVal) : Int :=
  let trunc := truncateBits sv.width sv.bits
  if sv.signed then
    signExtendBits sv.width trunc
  else
    Int.ofNat trunc.toNat

/-- Truncate mathematical integer `value` to `(w, s)` and report whether
truncation was lossy, matching `ScalarInt::truncate_from_int` and
`ScalarInt::truncate_from_uint` (`compiler/rustc_middle/src/ty/consts/int.rs`,
`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.IntegerOps.truncate`
(`vendor/lean-miri/Miri/Interpreter/IntegerOps.lean`):

> "pub fn truncate_from_uint(i: impl Into<u128>, size: Size) -> (Self, bool)"
> "pub fn truncate_from_int(i: impl Into<i128>, size: Size) -> (Self, bool)"

In the signed branch, `wrapped := bvToInt (bvOfInt 128 value)` always lies in
$[-2^{127}, 2^{127})$; the explicit range guard is unreachable and retained for
syntactic lockstep with `Miri.Memory.ScalarInt.truncateFromInt`. -/
noncomputable def truncateScalar (w : IntWidth) (s : Bool) (value : Int) :
    Except FaultKind (ScalarVal × Bool) :=
  if s then
    let wrapped := bvToInt (bvOfInt 128 value)
    if decide (wrapped < Neg.neg (HPow.hPow (2 : Int) 127)) ||
        decide (wrapped ≥ HPow.hPow (2 : Int) 127) then
      .error .unsupported
    else
      let raw := bvOfInt 128 wrapped
      let trunc := truncateBits w raw
      let decoded := signExtendBits w trunc
      .ok (⟨w, s, trunc⟩, decoded != wrapped)
  else
    let raw := bvOfInt 128 value
    let trunc := truncateBits w raw
    .ok (⟨w, s, trunc⟩, trunc != raw)

/-- Evaluate a bit-shift operator (`.shl`, `.shr`, `.shlUnchecked`,
`.shrUnchecked`) in lockstep with
`compiler/rustc_const_eval/src/interpret/operator.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.IntegerOps.shift`
(`vendor/lean-miri/Miri/Interpreter/IntegerOps.lean`):

> "let rem = shift_amount.rem_euclid(l_bits.into());
> (rem, rem != shift_amount)"
> "if overflow && let Some(intrinsic) = throw_ub_on_overflow {
>     throw_ub!(ShiftOverflow { ... });
> }"
> (`compiler/rustc_const_eval/src/interpret/operator.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`) -/
noncomputable def evalShiftOp (op : BinOp) (w : IntWidth) (s : Bool)
    (l r : Int) : Except FaultKind Val :=
  let amount := intEmod r (Int.ofNat w.bitWidth)
  let overflow := amount != r
  let result := match op with
    | .shl | .shlUnchecked => intShiftLeft l amount.toNat
    | _ => intShiftRight l amount.toNat
  match truncateScalar w s result with
  | .error k => .error k
  | .ok (res, _) =>
    if overflow && op.isUnchecked then
      .error .undefined
    else
      .ok (.scalar res)

/-- Evaluate an integer arithmetic operator (`.add`, `.sub`, `.mul`, `.div`,
`.rem`, `.addUnchecked`, `.subUnchecked`, `.mulUnchecked`,
`.addWithOverflow`, `.subWithOverflow`, `.mulWithOverflow`) in lockstep with
`compiler/rustc_const_eval/src/interpret/operator.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.IntegerOps.arithmetic`
(`vendor/lean-miri/Miri/Interpreter/IntegerOps.lean`):

> "// We need a special check for overflowing Rem and Div since they are *UB*
> // on overflow, which can happen with \"int_min $OP -1\"."
> (`compiler/rustc_const_eval/src/interpret/operator.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

An overflowing operator (`op.isOverflowing`) never faults on overflow and
returns the pair `(wrapped, overflowed)` as `.tuple [.scalar wrapped,
.bool overflowed]`, matching `BinOp::AddWithOverflow`'s documented result:

> "Like `Add`, but returns `(T, bool)` of both the wrapped result
> and a bool indicating whether it overflowed."
> (`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`) -/
noncomputable def evalArithOp (op : BinOp) (w : IntWidth) (s : Bool)
    (l r : Int) : Except FaultKind Val :=
  let isDivOrRem := match op with | .div | .rem => true | _ => false
  if isDivOrRem && r == 0 then
    .error .undefined
  else if s && isDivOrRem && (l == signedMinInt w && r == Neg.neg 1) then
    .error .undefined
  else
    let res? : Option Int := match op with
      | .add | .addUnchecked | .addWithOverflow => some (l + r)
      | .sub | .subUnchecked | .subWithOverflow => some (l - r)
      | .mul | .mulUnchecked | .mulWithOverflow => some (l * r)
      | .div => some (intTdiv l r)
      | .rem => some (intTmod l r)
      | _ => none
    match res? with
    | none => .error .unsupported
    | some result =>
      let hostOverflow : Bool :=
        if s then
          decide (result < Neg.neg (HPow.hPow (2 : Int) 127)) ||
            decide (result ≥ HPow.hPow (2 : Int) 127)
        else
          decide (result < 0) || decide (result ≥ HPow.hPow (2 : Int) 128)
      match truncateScalar w s result with
      | .error k => .error k
      | .ok (val, lossy) =>
        if (hostOverflow || lossy) && op.isUnchecked then
          .error .undefined
        else if op.isOverflowing then
          .ok (.tuple [.scalar val, .bool (hostOverflow || lossy)])
        else
          .ok (.scalar val)

/-- Three-way comparison of mathematical integers, matching `Ord::cmp` on
integers (`library/core/src/cmp.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) as `BinOp::Cmp` evaluates it
(`compiler/rustc_middle/src/mir/syntax.rs`):

> "[`Rvalue::BinaryOp`]`(BinOp::Cmp, A, B)` returns
> - `Ordering::Less` (`-1_i8`, as a Scalar) if `A < B`
> - `Ordering::Equal` (`0_i8`, as a Scalar) if `A == B`
> - `Ordering::Greater` (`+1_i8`, as a Scalar) if `A > B`" -/
noncomputable def cmpOrderingOfInt (l r : Int) : OrderingVal :=
  if decide (l < r) then
    .less
  else if decide (l = r) then
    .equal
  else
    .greater

/-- Evaluate a binary operator across all 6 integer widths (`i8`..`i128`,
`isize`), signedness modes, shift operators, and booleans in lockstep with
`compiler/rustc_const_eval/src/interpret/operator.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.IntegerOps.{binary, binaryBool}`:

> "pub fn binary_op(&self, bin_op: mir::BinOp, left: &ImmTy<'tcx,
> M::Provenance>, right: &ImmTy<'tcx, M::Provenance>) -> InterpResult<'tcx,
> ImmTy<'tcx, M::Provenance>>"
> (`compiler/rustc_const_eval/src/interpret/operator.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

- Non-shift integer ops require matching `(width, signed)`.
- Shift ops (`.shl`, `.shr`, `.shlUnchecked`, `.shrUnchecked`) accept any
  integer RHS `(r.width, r.signed)`, mask the shift amount modulo `w.bitWidth`,
  fault with `.undefined` on `.shlUnchecked`/`.shrUnchecked` when `r < 0`
  or `r ≥ w.bitWidth`, and perform arithmetic right shift on signed `l`.
- Signed `.div` and `.rem` fault with `.undefined` on `INT_MIN / -1` and
  `INT_MIN % -1` as well as `r == 0`.
- `.addWithOverflow`, `.subWithOverflow`, and `.mulWithOverflow` return
  `.tuple [.scalar wrapped, .bool overflowed]` (`evalArithOp`).
- `.cmp` on integers and on `char`s returns `.ordering` (`cmpOrderingOfInt`);
  `.cmp` on `bool` returns `.error .unsupported`, matching
  `Miri.Interpreter.IntegerOps.binaryBool`.
- On `char` operands, only the six comparisons and `.cmp` are defined
  (`Miri.Interpreter.IntegerOps.binaryChar`), comparing Unicode scalar values;
  every other operator returns `.error .unsupported`. -/
noncomputable def evalBinOp (op : BinOp) (lhs rhs : Val) :
    Except FaultKind Val :=
  match lhs, rhs with
  | .scalar l, .scalar r =>
    let lInt := decodeScalar l
    let rInt := decodeScalar r
    let w := l.width
    let s := l.signed
    if op.isShift then
      evalShiftOp op w s lInt rInt
    else if !(IntWidth.beq l.width r.width && (l.signed == r.signed)) then
      .error .unsupported
    else
      match op with
      | .eq => .ok (.bool (lInt == rInt))
      | .ne => .ok (.bool (lInt != rInt))
      | .lt => .ok (.bool (decide (lInt < rInt)))
      | .le => .ok (.bool (decide (lInt ≤ rInt)))
      | .gt => .ok (.bool (decide (lInt > rInt)))
      | .ge => .ok (.bool (decide (lInt ≥ rInt)))
      | .cmp => .ok (.ordering (cmpOrderingOfInt lInt rInt))
      | .bitAnd =>
        let lb := truncateBits w l.bits
        let rb := truncateBits r.width r.bits
        .ok (.scalar ⟨w, s, truncateBits w (bvAnd lb rb)⟩)
      | .bitOr =>
        let lb := truncateBits w l.bits
        let rb := truncateBits r.width r.bits
        .ok (.scalar ⟨w, s, truncateBits w (bvOr lb rb)⟩)
      | .bitXor =>
        let lb := truncateBits w l.bits
        let rb := truncateBits r.width r.bits
        .ok (.scalar ⟨w, s, truncateBits w (bvXor lb rb)⟩)
      | .add | .sub | .mul | .div | .rem
      | .addUnchecked | .subUnchecked | .mulUnchecked
      | .addWithOverflow | .subWithOverflow | .mulWithOverflow =>
        evalArithOp op w s lInt rInt
      | _ => .error .unsupported
  | .bool l, .bool r =>
    match op with
    | .eq => .ok (.bool (l == r))
    | .ne => .ok (.bool (l != r))
    | .lt => .ok (.bool (!l && r))
    | .le => .ok (.bool (!l || r))
    | .gt => .ok (.bool (l && !r))
    | .ge => .ok (.bool (l || !r))
    | .bitAnd => .ok (.bool (l && r))
    | .bitOr => .ok (.bool (l || r))
    | .bitXor => .ok (.bool (bne l r))
    | _ => .error .unsupported
  | .char l, .char r =>
    let lInt := Int.ofNat l.toNat
    let rInt := Int.ofNat r.toNat
    match op with
    | .eq => .ok (.bool (lInt == rInt))
    | .ne => .ok (.bool (lInt != rInt))
    | .lt => .ok (.bool (decide (lInt < rInt)))
    | .le => .ok (.bool (decide (lInt ≤ rInt)))
    | .gt => .ok (.bool (decide (lInt > rInt)))
    | .ge => .ok (.bool (decide (lInt ≥ rInt)))
    | .cmp => .ok (.ordering (cmpOrderingOfInt lInt rInt))
    | _ => .error .unsupported
  | _, _ => .error .unsupported

/-- The `u128` intermediate of an integer-like cast source `v`, or `none` if
`v` is not an integer, `bool`, or `char`. Matches `cast_from_int_like` in
`compiler/rustc_const_eval/src/interpret/cast.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.Cast.intLikeValue`
(`vendor/lean-miri/Miri/Interpreter/Cast.lean`):

> "let v = match src_layout.ty.kind() {
>     ty::Uint(_) | ty::RawPtr(..) | ty::FnPtr(..) =>
>         scalar.to_uint(src_layout.size)?,
>     ty::Int(_) => scalar.to_int(src_layout.size)? as u128, // we will cast
>         back to `i128` below if the sign matters
>     ty::Bool => scalar.to_bool()?.into(),
>     ty::Char => scalar.to_char()?.into(),
>     _ => span_bug!(self.cur_span(), \"invalid int-like cast from {}\",
>         src_layout.ty),
> };"

A signed integer is sign-extended to 128 bits (`i128 as u128`), an unsigned
integer is zero-extended, `bool` is `0` or `1`, and `char` is its Unicode
scalar value. -/
noncomputable def intLikeBits : Val → Option Nat
  | .scalar sv =>
    if sv.signed then
      some (bvOfInt 128 (decodeScalar sv)).toNat
    else
      some (truncateBits sv.width sv.bits).toNat
  | .bool b => some (if b then 1 else 0)
  | .char c => some c.toNat
  | _ => none

/-- Evaluate `CastKind::IntToInt` of the integer-like value `v` to the target
type `castTy`, matching `cast_from_int_like` in
`compiler/rustc_const_eval/src/interpret/cast.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.Cast.castFromIntLike` with
`Miri.Interpreter.IntegerCast.cast`:

> "// int -> int
> ty::Int(_) | ty::Uint(_) => {
>     ...
>     let v = size.truncate(v);
>     Scalar::from_uint(v, size)
> }
> ...
> // u8 -> char
> ty::Char => Scalar::from_u32(u8::try_from(v).unwrap().into()),"

- `.int w s` targets truncate the intermediate (`intLikeBits v`) to `w`.
- `.char` targets accept an intermediate of at most `255` (`u8 as char`, the
  only integer-to-`char` cast Rust admits). A larger intermediate panics in
  `u8::try_from(v).unwrap()`, which `Miri.Interpreter.Cast.integerCastError`
  reports as an invalid program, so the result is `.error .unsupported`.
- A source that is not integer-like, and any other target type, return
  `.error .unsupported`. -/
noncomputable def evalIntToIntCast (v : Val) (castTy : MirTy) :
    Except FaultKind Val :=
  match intLikeBits v with
  | none => .error .unsupported
  | some bits =>
    match castTy with
    | .int w s => .ok (.scalar ⟨w, s, truncateBits w (BitVec.ofNat 128 bits)⟩)
    | .char =>
      if Nat.ble bits 255 then
        .ok (.char (Char.ofNat bits))
      else
        .error .unsupported
    | _ => .error .unsupported

/-- Evaluate a unary operator (`not` and `neg`) in lockstep with
`compiler/rustc_const_eval/src/interpret/operator.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.ScalarOps.unary` / `Miri.Interpreter.IntegerOps.unary`:

> "pub fn unary_op(&self, un_op: mir::UnOp, val: &ImmTy<'tcx, M::Provenance>)
> -> InterpResult<'tcx, ImmTy<'tcx, M::Provenance>>"
> (`compiler/rustc_const_eval/src/interpret/operator.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)

- `.not` on `.bool b` returns `.bool (!b)`.
- `.not` on `.scalar sv` returns bitwise complement `intNot (decodeScalar sv)`
  truncated to `(sv.width, sv.signed)`.
- `.neg` on signed `.scalar sv` returns wrapping `-decodeScalar sv`
  (`-INT_MIN == INT_MIN`); `.neg` on unsigned `.scalar sv` returns
  `.error .unsupported`.
- Every unary operator on `.char` returns `.error .unsupported`, matching
  `Miri.Interpreter.ScalarOps.unary`'s `invalid character unary operation`. -/
noncomputable def evalUnOp (op : UnOp) (v : Val) : Except FaultKind Val :=
  match op, v with
  | .not, .bool b => .ok (.bool (!b))
  | .not, .scalar sv =>
    let integer := decodeScalar sv
    match truncateScalar sv.width sv.signed (intNot integer) with
    | .ok (res, _) => .ok (.scalar res)
    | .error k => .error k
  | .neg, .scalar sv =>
    let integer := decodeScalar sv
    if sv.signed then
      match truncateScalar sv.width sv.signed (Neg.neg integer) with
      | .ok (res, _) => .ok (.scalar res)
      | .error k => .error k
    else
      .error .unsupported
  | _, _ => .error .unsupported

/-- Sign-bit mask as a `Nat` for IEEE 754 `f32` (`2^31 = 0x8000_0000`) and
`f64` (`2^63 = 0x8000_0000_0000_0000`). -/
noncomputable def floatSignBitNat : FloatWidth → Nat
  | .f32 => 2147483648
  | .f64 => 9223372036854775808

/-- Magnitude bits (exponent + fraction, sign bit cleared) of IEEE 754
infinity: `0x7f80_0000` (`255 * 2^23`) for `f32` and `0x7ff0_0000_0000_0000`
(`2047 * 2^52`) for `f64`. Every bit pattern whose magnitude exceeds this
value is a quiet or signaling NaN. -/
noncomputable def floatInfMagnitude : FloatWidth → Nat
  | .f32 => 2139095040
  | .f64 => 9218868437227405312

/-- Extract the `FloatWidth` of a `MirTy.float` type, or `none` for every
other `MirTy`. -/
noncomputable def floatWidthOfTy? : MirTy → Option FloatWidth
  | .float w => some w
  | _ => none

/-- Return `true` when `op` is one of the six IEEE 754 comparison operators
(`==`, `!=`, `<`, `<=`, `>`, `>=`) admitted on `f32` and `f64` in Profile v2.
Arithmetic (`+`, `-`, `*`, `/`, `%`) and `BinOp.cmp` remain unsupported. -/
noncomputable def isFloatCmpBinOp : BinOp → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

/-- Return `true` when `op` is one of the five IEEE 754 binary arithmetic
operators (`+`, `-`, `*`, `/`, `%`) admitted on `f32` and `f64` in Profile v2. -/
noncomputable def isFloatArithBinOp : BinOp → Bool
  | .add | .sub | .mul | .div | .rem => true
  | _ => false

noncomputable def floatTotalBits : FloatWidth → Nat
  | .f32 => 32
  | .f64 => 64

noncomputable def floatExpBits : FloatWidth → Nat
  | .f32 => 8
  | .f64 => 11

noncomputable def floatFracBits : FloatWidth → Nat
  | .f32 => 23
  | .f64 => 52

noncomputable def floatBias : FloatWidth → Nat
  | .f32 => 127
  | .f64 => 1023

noncomputable def floatMinExp (w : FloatWidth) : Int :=
  1 - Int.ofNat (floatBias w)

noncomputable def floatMaxExp (w : FloatWidth) : Int :=
  Int.ofNat (floatBias w)

noncomputable def floatEncodeBits (w : FloatWidth) (neg : Bool)
    (exp frac : Nat) : Nat :=
  (if neg then floatSignBitNat w else 0) + exp * (2 ^ floatFracBits w) + frac

noncomputable def floatZeroBits (w : FloatWidth) (neg : Bool) : Nat :=
  floatEncodeBits w neg 0 0

noncomputable def floatInfBits (w : FloatWidth) (neg : Bool) : Nat :=
  floatEncodeBits w neg (2 ^ floatExpBits w - 1) 0

noncomputable def floatPreferredNaNBits (w : FloatWidth) : Nat :=
  floatEncodeBits w false (2 ^ floatExpBits w - 1) (2 ^ (floatFracBits w - 1))

inductive FloatClass where
  | finite (num den : Nat)
  | infinite
  | nan (payload : Nat)

structure FloatDecoded where
  negative : Bool
  value : FloatClass

noncomputable def floatPowScale (n d : Nat) (e : Int) : Nat × Nat :=
  if decide (0 ≤ e) then (n * 2 ^ e.toNat, d)
  else (n, d * 2 ^ (-e).toNat)

noncomputable def floatDecodeBits (w : FloatWidth) (bits : Nat) :
    FloatDecoded :=
  let sign := floatSignBitNat w
  let fBits := floatFracBits w
  let eMod := 2 ^ floatExpBits w
  let neg := !Nat.blt bits sign
  let exp := (bits / (2 ^ fBits)) % eMod
  let frac := bits % (2 ^ fBits)
  if Nat.beq exp (eMod - 1) then
    ⟨neg, if Nat.beq frac 0 then .infinite else .nan frac⟩
  else
    let sig := if Nat.beq exp 0 then frac else (2 ^ fBits) + frac
    let unbiased :=
      if Nat.beq exp 0 then floatMinExp w
      else Int.ofNat exp - Int.ofNat (floatBias w)
    let (n, d) := floatPowScale sig 1 (unbiased - Int.ofNat fBits)
    ⟨neg, .finite n d⟩

noncomputable def floatNatLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if Nat.blt n 2 then 0 else 1 + floatNatLog2Aux fuel (n / 2)

noncomputable def floatNatLog2 (n : Nat) : Nat :=
  floatNatLog2Aux n n

noncomputable def floatRatioExp (n d : Nat) : Int :=
  if decide (d ≤ n) then Int.ofNat (floatNatLog2 (n / d))
  else
    let k := floatNatLog2 (d / n)
    if decide (d ≤ n * 2 ^ k) then -(Int.ofNat k) else -(Int.ofNat k + 1)

noncomputable def floatRoundQuotEven (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if decide (d < r * 2) || (Nat.beq (r * 2) d && Nat.beq (q % 2) 1) then q + 1 else q

/-- Round an exact nonnegative rational `n / d` with sign `neg` to IEEE 754
nearest-even bit pattern for `w` (matching `Miri.Interpreter.FloatBits.roundRatio`). -/
noncomputable def floatRoundRatio (w : FloatWidth) (neg : Bool)
    (n d : Nat) : Nat :=
  if Nat.beq d 0 then floatPreferredNaNBits w
  else if Nat.beq n 0 then floatZeroBits w neg
  else
    let fBits := floatFracBits w
    let e0 := max (floatRatioExp n d) (floatMinExp w)
    if decide (floatMaxExp w < e0) then floatInfBits w neg
    else
      let (sn, sd) := floatPowScale n d (Int.ofNat fBits - e0)
      let sig0 := floatRoundQuotEven sn sd
      let (sig, e) :=
        if decide (2 ^ (fBits + 1) ≤ sig0) then (sig0 / 2, e0 + 1)
        else (sig0, e0)
      if decide (floatMaxExp w < e) then floatInfBits w neg
      else if Nat.blt sig (2 ^ fBits) then floatEncodeBits w neg 0 sig
      else floatEncodeBits w neg (e + Int.ofNat (floatBias w)).toNat (sig - 2 ^ fBits)

noncomputable def floatSignedNum (neg : Bool) (n : Nat) : Int :=
  if neg then -(Int.ofNat n) else Int.ofNat n

noncomputable def floatExactSum (w : FloatWidth)
    (l r : FloatDecoded) : Nat :=
  match l.value, r.value with
  | .nan _, _ | _, .nan _ => floatPreferredNaNBits w
  | .infinite, .infinite =>
    if l.negative != r.negative then floatPreferredNaNBits w
    else floatInfBits w l.negative
  | .infinite, _ => floatInfBits w l.negative
  | _, .infinite => floatInfBits w r.negative
  | .finite ln ld, .finite rn rd =>
    let n := floatSignedNum l.negative ln * Int.ofNat rd +
             floatSignedNum r.negative rn * Int.ofNat ld
    let sign :=
      if decide (n = 0) then Nat.beq ln 0 && Nat.beq rn 0 && l.negative && r.negative
      else decide (n < 0)
    floatRoundRatio w sign n.natAbs (ld * rd)

/-- Exact IEEE 754 binary arithmetic on raw `f32`/`f64` bit patterns, matching
`Miri.Interpreter.FloatBits.arithmetic` (`vendor/lean-miri/Miri/Interpreter/Float.lean`). -/
noncomputable def floatArithBits (op : BinOp) (w : FloatWidth)
    (lBits rBits : Nat) : Except FaultKind Nat :=
  let l := floatDecodeBits w lBits
  let r := floatDecodeBits w rBits
  match op with
  | .add => .ok (floatExactSum w l r)
  | .sub => .ok (floatExactSum w l { r with negative := !r.negative })
  | .mul =>
    let sign := bne l.negative r.negative
    match l.value, r.value with
    | .nan _, _ | _, .nan _ => .ok (floatPreferredNaNBits w)
    | .infinite, .finite 0 _ | .finite 0 _, .infinite => .ok (floatPreferredNaNBits w)
    | .infinite, _ | _, .infinite => .ok (floatInfBits w sign)
    | .finite ln ld, .finite rn rd => .ok (floatRoundRatio w sign (ln * rn) (ld * rd))
  | .div =>
    let sign := bne l.negative r.negative
    match l.value, r.value with
    | .nan _, _ | _, .nan _ | .infinite, .infinite | .finite 0 _, .finite 0 _ =>
      .ok (floatPreferredNaNBits w)
    | .infinite, _ | _, .finite 0 _ => .ok (floatInfBits w sign)
    | _, .infinite => .ok (floatZeroBits w sign)
    | .finite ln ld, .finite rn rd => .ok (floatRoundRatio w sign (ln * rd) (ld * rn))
  | .rem =>
    match l.value, r.value with
    | .nan _, _ | _, .nan _ | .infinite, _ | _, .finite 0 _ =>
      .ok (floatPreferredNaNBits w)
    | .finite _ _, .infinite => .ok lBits
    | .finite ln ld, .finite rn rd =>
      let q := (ln * rd) / (ld * rn)
      let rem := ln * rd - q * (ld * rn)
      .ok (floatRoundRatio w l.negative rem (ld * rd))
  | _ => .error .unsupported

/-- Evaluate `CastKind::IntToFloat` from an integer scalar to `MirTy.float w`
(exact IEEE 754 nearest-even, matching `FloatBits.fromInteger`). -/
noncomputable def evalIntToFloatCast (v : Val) (w : FloatWidth) :
    Except FaultKind Val :=
  match v with
  | .scalar sv =>
    if !ScalarVal.wf sv then .error .unsupported
    else
      let i := decodeScalar sv
      let bits := floatRoundRatio w (decide (i < 0)) i.natAbs 1
      .ok (.scalar ⟨w.bitsWidth, false, BitVec.ofNat 128 bits⟩)
  | _ => .error .unsupported

/-- Evaluate `CastKind::FloatToInt` from `MirTy.float w` to `.int iw isSigned`
(Rust saturating truncation toward zero; NaN maps to 0, matching `FloatBits.toInteger`). -/
noncomputable def evalFloatToIntCast (w : FloatWidth) (v : Val)
    (iw : IntWidth) (isSigned : Bool) : Except FaultKind Val :=
  match v with
  | .scalar sv =>
    if !(IntWidth.beq sv.width w.bitsWidth && !sv.signed && ScalarVal.wf sv) then
      .error .unsupported
    else
      let d := floatDecodeBits w sv.bits.toNat
      let bw := iw.bitWidth
      let minV : Int := if isSigned then -(2 ^ (bw - 1)) else 0
      let maxV : Int := if isSigned then 2 ^ (bw - 1) - 1 else 2 ^ bw - 1
      let resInt : Int :=
        match d.value with
        | .nan _ => 0
        | .infinite => if d.negative then minV else maxV
        | .finite n den =>
          if Nat.beq den 0 then 0
          else max minV (min maxV (floatSignedNum d.negative (n / den)))
      .ok (.scalar ⟨iw, isSigned, truncateBits iw (bvOfInt 128 resInt)⟩)
  | _ => .error .unsupported

/-- Evaluate `CastKind::FloatToFloat` from `MirTy.float srcW` to `MirTy.float dstW`. -/
noncomputable def evalFloatToFloatCast (srcW dstW : FloatWidth) (v : Val) :
    Except FaultKind Val :=
  match v with
  | .scalar sv =>
    if !(IntWidth.beq sv.width srcW.bitsWidth && !sv.signed && ScalarVal.wf sv) then
      .error .unsupported
    else
      let d := floatDecodeBits srcW sv.bits.toNat
      let bits :=
        match d.value with
        | .finite n den => floatRoundRatio dstW d.negative n den
        | .infinite => floatInfBits dstW d.negative
        | .nan _ => floatPreferredNaNBits dstW
      .ok (.scalar ⟨dstW.bitsWidth, false, BitVec.ofNat 128 bits⟩)
  | _ => .error .unsupported

/-- Exact IEEE 754 `next_down` (`nextDown`) on raw `f32`/`f64` bit patterns. -/
noncomputable def floatNextDownBits (w : FloatWidth) (bits : Nat) : Nat :=
  let sign := floatSignBitNat w
  let infMag := floatInfMagnitude w
  let neg := !Nat.blt bits sign
  let mag := if neg then bits - sign else bits
  if Nat.blt infMag mag then bits
  else if neg && Nat.beq mag infMag then bits
  else if Nat.beq mag 0 then sign + 1
  else if neg then bits + 1
  else bits - 1

/-- Exact IEEE 754 `next_up` (`nextUp`) on raw `f32`/`f64` bit patterns. -/
noncomputable def floatNextUpBits (w : FloatWidth) (bits : Nat) : Nat :=
  let sign := floatSignBitNat w
  let infMag := floatInfMagnitude w
  let neg := !Nat.blt bits sign
  let mag := if neg then bits - sign else bits
  if Nat.blt infMag mag then bits
  else if !neg && Nat.beq mag infMag then bits
  else if Nat.beq mag 0 then 1
  else if neg then bits - 1
  else bits + 1

/-- Exact IEEE 754 `copysign` on raw `f32`/`f64` bit patterns: preserves the
magnitude/payload bits of `magBits` and takes the sign bit of `signBits`. -/
def floatCopysignBits (w : FloatWidth) (magBits signBits : Nat) : Nat :=
  let signMask : Nat := match w with
    | .f32 => 0x80000000
    | .f64 => 0x8000000000000000
  let payloadMask : Nat := match w with
    | .f32 => 0x7fffffff
    | .f64 => 0x7fffffffffffffff
  (magBits &&& payloadMask) ||| (signBits &&& signMask)


/-- IEEE 754 partial ordering on raw `f32`/`f64` bit patterns (`lBits`,
`rBits < 2^width`), matching `rustc_apfloat::Float::partial_cmp`
(`compiler/rustc_const_eval/src/interpret/operator.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.FloatBits.partialCompare`
(`vendor/lean-miri/Miri/Interpreter/Float.lean`):

- Any quiet or signaling NaN operand yields `none` (unordered).
- `+0.0` and `-0.0` both have magnitude `0` and yield `some .equal`.
- All other values are ordered monotonically by sign and sign-magnitude bits
  across subnormals, normals, and infinities without host-float or rational
  approximation. -/
noncomputable def floatPartialCompare (w : FloatWidth) (lBits rBits : Nat) :
    Option OrderingVal :=
  let sign := floatSignBitNat w
  let infMag := floatInfMagnitude w
  let lNeg := !Nat.blt lBits sign
  let rNeg := !Nat.blt rBits sign
  let lMag := if lNeg then lBits - sign else lBits
  let rMag := if rNeg then rBits - sign else rBits
  if Nat.blt infMag lMag || Nat.blt infMag rMag then
    none
  else if Nat.beq lMag 0 && Nat.beq rMag 0 then
    some .equal
  else if bne lNeg rNeg then
    some (if lNeg then .less else .greater)
  else if Nat.beq lMag rMag then
    some .equal
  else if lNeg then
    some (if Nat.blt rMag lMag then .less else .greater)
  else
    some (if Nat.blt lMag rMag then .less else .greater)

/-- IEEE 754 `minNum` / `maxNum` matching Rust `f32`/`f64::{min, max}`. -/
noncomputable def floatMinMaxBits (isMax : Bool) (w : FloatWidth)
    (lBits rBits : Nat) : Nat :=
  let sign := floatSignBitNat w
  let infMag := floatInfMagnitude w
  let lMag := if !Nat.blt lBits sign then lBits - sign else lBits
  let rMag := if !Nat.blt rBits sign then rBits - sign else rBits
  let lNaN := Nat.blt infMag lMag
  let rNaN := Nat.blt infMag rMag
  if lNaN then rBits
  else if rNaN then lBits
  else if Nat.beq lMag 0 && Nat.beq rMag 0 then
    if isMax then (if Nat.blt lBits sign then lBits else rBits)
    else (if !Nat.blt lBits sign then lBits else rBits)
  else
    match floatPartialCompare w lBits rBits with
    | some .less => if isMax then rBits else lBits
    | some .greater => if isMax then lBits else rBits
    | _ => lBits

/-- Evaluate an IEEE 754 unary operator on `MirTy.float w` in lockstep with
`UnOp::Neg` in `compiler/rustc_const_eval/src/interpret/operator.rs`
(`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.FloatBits.negate`
(`vendor/lean-miri/Miri/Interpreter/Float.lean`):

- Only `.neg` is admitted; it flips solely the IEEE 754 sign bit
  (`xor (1 <<< 31)` for `f32`, `xor (1 <<< 63)` for `f64`), preserving
  normals, subnormals, signed zeros, infinities, and quiet/signaling NaN
  payloads with no rounding or NaN quieting.
- Requires an unsigned well-formed scalar at `w.bitsWidth`; every other
  operator or malformed value fails closed with `.unsupported`. -/
noncomputable def evalFloatUnOp (op : UnOp) (w : FloatWidth) (v : Val) :
    Except FaultKind Val :=
  match op, v with
  | .neg, .scalar sv =>
    if !(IntWidth.beq sv.width w.bitsWidth && !sv.signed && ScalarVal.wf sv) then
      .error .unsupported
    else
      let sign := floatSignBitNat w
      let raw := sv.bits.toNat
      let flipped := if Nat.blt raw sign then raw + sign else raw - sign
      .ok (.scalar ⟨w.bitsWidth, false, BitVec.ofNat 128 flipped⟩)
  | _, _ => .error .unsupported

/-- Evaluate an IEEE 754 binary comparison operator (`.eq`, `.ne`, `.lt`,
`.le`, `.gt`, `.ge`) on same-width `MirTy.float w` operands in lockstep with
`compiler/rustc_const_eval/src/interpret/operator.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and
`Miri.Interpreter.FloatBits.comparison`
(`vendor/lean-miri/Miri/Interpreter/Float.lean`):

- Unordered (NaN) comparisons return `false` for `eq`/`lt`/`le`/`gt`/`ge` and
  `true` for `ne`; `-0.0` compares equal to `+0.0`.
- Float arithmetic (`.add`, `.sub`, `.mul`, `.div`, `.rem`), `.cmp`, and
  malformed operands fail closed with `.unsupported`. -/
noncomputable def evalFloatBinOp (op : BinOp) (w : FloatWidth)
    (lhs rhs : Val) : Except FaultKind Val :=
  match lhs, rhs with
  | .scalar l, .scalar r =>
    if !(IntWidth.beq l.width w.bitsWidth && !l.signed && ScalarVal.wf l &&
         IntWidth.beq r.width w.bitsWidth && !r.signed && ScalarVal.wf r) then
      .error .unsupported
    else
      let ord := floatPartialCompare w l.bits.toNat r.bits.toNat
      match op with
      | .eq => .ok (.bool (match ord with | some .equal => true | _ => false))
      | .ne => .ok (.bool (match ord with | some .equal => false | _ => true))
      | .lt => .ok (.bool (match ord with | some .less => true | _ => false))
      | .le =>
        .ok (.bool (match ord with | some .less | some .equal => true | _ => false))
      | .gt => .ok (.bool (match ord with | some .greater => true | _ => false))
      | .ge =>
        .ok (.bool (match ord with | some .greater | some .equal => true | _ => false))
      | .add | .sub | .mul | .div | .rem =>
        match floatArithBits op w l.bits.toNat r.bits.toNat with
        | .error k => .error k
        | .ok bits => .ok (.scalar ⟨w.bitsWidth, false, BitVec.ofNat 128 bits⟩)
      | _ => .error .unsupported
  | _, _ => .error .unsupported

end Trusted.MirSemantics

end
