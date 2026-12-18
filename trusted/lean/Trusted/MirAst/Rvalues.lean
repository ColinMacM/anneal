-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_ast
module
prelude
public import Init.NotationExtra
public import Trusted.MirAst.Types
public import Trusted.MirAst.Places

@[expose] public section

namespace Trusted.MirAst

/-!
# MIR Operators and Rvalues (`Trusted.MirAst.Rvalues`)

Binary operators, unary operators, and right-hand-side expressions for captured
`Runtime(PostCleanup)` MIR.
-/

/-- MIR binary operators (`rustc_middle::mir::BinOp` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum BinOp {
>     Add, AddUnchecked, AddWithOverflow,
>     Sub, SubUnchecked, SubWithOverflow,
>     Mul, MulUnchecked, MulWithOverflow,
>     Div, Rem,
>     BitXor, BitAnd, BitOr,
>     Shl, ShlUnchecked, Shr, ShrUnchecked,
>     Eq, Lt, Le, Ne, Ge, Gt,
>     Cmp, Offset,
> }"

Every variant in `BinOp` corresponds 1-to-1 with the same-named variant in
`rustc_middle::mir::BinOp`. Upstream documents `BinOp::Cmp` as follows:

> "The `<=>` operator (three-way comparison, like `Ord::cmp`)
>
> This is supported only on the integer types and `char`, always returning
> [`LangItem::OrderingEnum`] (aka [`std::cmp::Ordering`])."

and `BinOp::AddWithOverflow` as follows:

> "Like `Add`, but returns `(T, bool)` of both the wrapped result
> and a bool indicating whether it overflowed." -/
inductive BinOp where
  | add | addUnchecked | addWithOverflow
  | sub | subUnchecked | subWithOverflow
  | mul | mulUnchecked | mulWithOverflow
  | div | rem
  | bitXor | bitAnd | bitOr
  | shl | shlUnchecked | shr | shrUnchecked
  | eq | lt | le | ne | ge | gt
  | cmp | offset

namespace BinOp

/-- Whether `op` is a bit-shift operator (`.shl`, `.shlUnchecked`, `.shr`, or
`.shrUnchecked`), whose RHS integer width and signedness may differ from its
LHS in MIR (`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Left and right shift operations accept signed or unsigned integers not
> necessarily of the same type and return a value of the same type as their
> LHS. Like in Rust, the RHS is truncated as needed." -/
noncomputable def isShift : BinOp → Bool
  | .shl | .shlUnchecked | .shr | .shrUnchecked => true
  | _ => false

/-- Whether `op` is an unchecked arithmetic or shift operator that faults with
`FaultKind.undefined` on overflow (`compiler/rustc_middle/src/mir/syntax.rs`,
`rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Like `Add`, but with UB on overflow. (Integers only.)"
> "Like `Shl`, but is UB if the RHS >= LHS::BITS or RHS < 0" -/
noncomputable def isUnchecked : BinOp → Bool
  | .addUnchecked | .subUnchecked | .mulUnchecked
  | .shlUnchecked | .shrUnchecked => true
  | _ => false

/-- Whether `op` is an overflowing arithmetic operator that returns the
wrapped result together with an overflow flag
(`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "Like `Add`, but returns `(T, bool)` of both the wrapped result
> and a bool indicating whether it overflowed." -/
noncomputable def isOverflowing : BinOp → Bool
  | .addWithOverflow | .subWithOverflow | .mulWithOverflow => true
  | _ => false

end BinOp

/-- MIR cast kinds (`rustc_middle::mir::CastKind` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum CastKind {
>     ...
>     PointerExposeProvenance,
>     ...
>     PointerWithExposedProvenance,
>     ...
>     PointerCoercion(PointerCoercion, CoercionSource),
>     IntToInt,
>     FloatToInt,
>     FloatToFloat,
>     IntToFloat,
>     PtrToPtr,
>     FnPtrToPtr,
>     ...
>     Transmute,
>     ...
>     BoxDerefTransmute,
>     ..."

- `.intToInt` corresponds to `CastKind::IntToInt`.
- `.ptrToPtr` corresponds to `CastKind::PtrToPtr` (Profile v2 executes it only
  between raw pointers, never from `*const T` to `*mut T`; see
  `evalPtrToPtrCastV2`). Reference-to-raw
  conversions never take this path
  (`compiler/rustc_middle/src/mir/syntax.rs:1499-1500`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "Note that reference-to-raw-ptr casts are translated into
  > `&raw mut/const *r`, i.e., they are not actually casts."
- `.intToPtr` corresponds to `CastKind::PointerWithExposedProvenance`
  (`compiler/rustc_middle/src/mir/syntax.rs:1496-1498`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "An address-to-pointer cast that picks up an exposed provenance.
  > See the docs on `with_exposed_provenance` for more details."

  Profile v2/v3 executes it from any integer type to a thin raw pointer,
  resolving live exposed provenance when `addr` falls within an exposed
  allocation's closed `[base, base + size]` footprint and yielding `none`
  provenance otherwise (see `.cast .intToPtr` in `evalRvalueV2` /
  `evalRvalueTb`).
- `.ptrToInt` corresponds to `CastKind::PointerExposeProvenance`
  (`compiler/rustc_middle/src/mir/syntax.rs:1491-1495`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "An exposing pointer-to-address cast. A cast between a pointer and an
  > integer type, or between a function pointer and an integer type."

  Profile v2/v3 executes it on thin raw pointers targeting any integer type,
  marking a live allocation's `AllocId` exposed in `MemoryState.exposedAllocs`
  and returning the truncated integer address (see `evalPtrToIntCastV2`).
- `.unsize` corresponds to
  `CastKind::PointerCoercion(PointerCoercion::Unsize, _)` (Profile v2;
  `compiler/rustc_middle/src/ty/adjustment.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "Unsize a pointer/reference value, e.g., `&[T; n]` to `&[T]`. Note that
  > the source could be a thin or wide pointer."
- `.boxAsRef` represents a verified single-purpose shared dereference of
  `Box<P>` promoted to `&P` (`MirTy.ref .shared P`).
- `.transmute` corresponds to `CastKind::Transmute`
  (`compiler/rustc_middle/src/mir/syntax.rs:1515-1519`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "Reinterpret the bits of the input as a different type.
  > ...
  > MIR is well-formed if the input and output types have different sizes,
  > but running a transmute between differently-sized types is UB."

  Profile v2 executes it across equal-size layout-verified plain data types
  (`isTransmuteDataTyV2`), same-width raw pointers (excluding `*const` to
  `*mut`), same-extent shared references (`isSharedRefTransmutePairV2`,
  re-validating the target reference with `refValidInMem`), and matching-layout
  `CoerceShared` struct reference-downgrade pairs
  (`isCoerceSharedStructPairV2`, validating both source and target references;
  see `evalTransmuteV2`); every other transmute fails closed with
  `FaultKind.unsupported`.
- `.unsafeFnPointer` corresponds to
  `CastKind::PointerCoercion(PointerCoercion::UnsafeFnPointer, _)` (Profile v2),
  widening a safe `fn(...) -> ...` pointer into an `unsafe fn(...) -> ...`
  pointer with identical runtime value and provenance.
- `.unsupported` represents every other `CastKind` variant, causing
  $M_{\text{anneal}}$ to fail closed with `FaultKind.unsupported`. -/
inductive CastKind where
  | intToInt
  | intToFloat
  | floatToInt
  | floatToFloat
  | ptrToPtr
  | intToPtr
  | ptrToInt
  | unsize
  | boxAsRef
  | transmute
  | unsafeFnPointer
  | unsupported

/-- MIR unary operators (`rustc_middle::mir::UnOp` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum UnOp { Not, Neg, PtrMetadata }"

Constructors `.not`, `.neg`, and `.ptrMetadata` correspond 1-to-1 with
`UnOp::Not`, `UnOp::Neg`, and `UnOp::PtrMetadata`. -/
inductive UnOp where
  | not | neg | ptrMetadata

/-- A MIR right-hand-side expression (`rustc_middle::mir::Rvalue` in
`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum Rvalue<'tcx> {
>     Use(Operand<'tcx>, WithRetag),
>     Repeat(Operand<'tcx>, ty::Const<'tcx>),
>     Ref(Region<'tcx>, BorrowKind, Place<'tcx>),
>     ThreadLocalRef(DefId),
>     RawPtr(RawPtrKind, Place<'tcx>),
>     Cast(CastKind, Operand<'tcx>, Ty<'tcx>),
>     BinaryOp(BinOp, Box<(Operand<'tcx>, Operand<'tcx>)>),
>     UnaryOp(UnOp, Operand<'tcx>),
>     Discriminant(Place<'tcx>),
>     Aggregate(Box<AggregateKind<'tcx>>, IndexVec<FieldIdx, Operand<'tcx>>),
>     CopyForDeref(Place<'tcx>),
>     WrapUnsafeBinder(Operand<'tcx>, Ty<'tcx>),
>     Reborrow(Ty<'tcx>, Mutability, Place<'tcx>),
> }"

Constructor correspondence:
- `.use op` corresponds to `Rvalue::Use(op, withRetag)` whenever the retag is
  an operational no-op (`compiler/rustc_middle/src/mir/syntax.rs`,
  `rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`):

  > "Yields the operand unchanged, except for a potential retag."
  > (`Rvalue::Use`)
  >
  > "... and implicitly \"retag\" all references and boxes that it copies ..."
  > (`StatementKind::Assign`)

  A retag is therefore a no-op for `WithRetag::No` and for values that contain
  no references or boxes, which covers every Profile v1 type (`.bool`,
  `.int`, `.unit`, `.never`, and admitted fieldless `.enum`). A retagging
  `Use(_, WithRetag::Yes)` of any other type lowers to `.useRetag`, which
  Profile v2 executes by re-validating the contained references
  (`refsValidInMem`) without modeling Stacked or Tree Borrows tags.
- `.binaryOp op lhs rhs` corresponds to `Rvalue::BinaryOp(op, (lhs, rhs))`.
- `.unaryOp op opnd` corresponds to `Rvalue::UnaryOp(op, opnd)`.
- `.cast kind opnd ty` corresponds to `Rvalue::Cast(kind, opnd, ty)`
  (`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
  `8144389c895da997dbdecaa635e41d6a50be6ffd`):

  > "Performs essentially all of the casts that can be performed via `as`."
- `.discriminant place` corresponds to `Rvalue::Discriminant(place)`
  (`compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
  `8144389c895da997dbdecaa635e41d6a50be6ffd`):

  > "Computes the discriminant of the place, returning it as an integer of type
  > [`discriminant_ty`]. Returns zero for types without discriminant."
  > "Note too that the value of the discriminant is not the same thing as the
  > variant index; use [`discriminant_for_variant`] to convert."
- `.ref mutability place` corresponds to `Rvalue::Ref(_, borrowKind, place)`.
- `.addressOf mutability place` corresponds to `Rvalue::RawPtr(kind, place)`
  for `RawPtrKind::Const` (`.shared`) and `RawPtrKind::Mut` (`.mut`).
- `.fakeAddressOf place` corresponds to
  `Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, place)` (Profile v2;
  `compiler/rustc_middle/src/mir/syntax.rs#L180-L192`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "Creates a raw pointer to a place that will only be used to access its
  > metadata, not the data behind the pointer. Note that this limitation is
  > *not* enforced by the validator."
  > "In terms of the operational semantics (i.e., Miri), this is equivalent to
  > `RawPtrKind::Mut`, but will never incur a retag."

  Because the `rustc` validator does not enforce the metadata-only limitation,
  Profile v2 enforces it via `isFakePtrMetadataLocalV2` and
  `bodyFakeAddressOfValidV2`.
- `.aggregateTuple fields` corresponds to
  `Rvalue::Aggregate(AggregateKind::Tuple, fields)`.
- `.aggregateArray elemTy elems` corresponds to
  `Rvalue::Aggregate(AggregateKind::Array(elemTy), elems)` (Profile v2).
- `.repeat_ op elemTy count` corresponds to `Rvalue::Repeat(op, count)`
  (Profile v2).
- `.aggregateRangeTo elemTy endOp` and `.aggregateRangeFrom elemTy startOp`
  correspond to `Rvalue::Aggregate(AggregateKind::Adt, ..)` constructing
  `core::ops::RangeTo { end }` and `core::ops::RangeFrom { start }`
  (Profile v2).
- `.aggregateRange elemTy startOp endOp` corresponds to
  `Rvalue::Aggregate(AggregateKind::Adt, ..)` constructing
  `core::ops::Range { start, end }` (Profile v2).
- `.aggregateOption variantIdx innerTy payload` corresponds to
  `Rvalue::Aggregate(AggregateKind::Adt, ..)` constructing
  `core::option::Option::<innerTy>::None` (`variantIdx = 0`, `payload = none`)
  or `core::option::Option::<innerTy>::Some(x)` (`variantIdx = 1`,
  `payload = some x`) (Profile v2).
- `.aggregateStruct structTy fields` corresponds to
  `Rvalue::Aggregate(AggregateKind::Adt(def, 0, [], None, None), fields)` on a
  concrete struct of type `structTy = .struct_ ..` (or `.recAdt ..` for a
  self-recursive struct), with `fields` in source definition order (Profile
  v2; `compiler/rustc_middle/src/mir/syntax.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "/// The second field is the variant index. It's equal to 0 for struct
  > /// and union expressions."
- `.aggregateUnion unionTy fieldIdx val` corresponds to
  `Rvalue::Aggregate(AggregateKind::Adt(def, 0, args, None, Some(fieldIdx)), [val])`
  on a concrete pointer-free union `unionTy = .union_ ..`, initializing the
  prefix bytes from `val` at `fieldIdx` and leaving any trailing bytes
  `.uninit` (Profile v2).
- `.aggregateRawPtr pointeeTy mutability dataPtr metadata` corresponds to
  `Rvalue::Aggregate(AggregateKind::RawPtr(pointeeTy, mutability), [dataPtr, metadata])`
  constructing a thin or wide raw pointer from a thin raw data pointer and its
  pointer metadata (`()` for sized pointees, `usize` for `[T]` and `str`;
  Profile v2).
- `.aggregateAdtEnum enumTy variantIdx fields` corresponds to
  `Rvalue::Aggregate(kind, fields)` with
  `kind = AggregateKind::Adt(def, variantIdx, args, None, None)`,
  constructing variant `variantIdx` of a payload enum of type
  `enumTy = .adtEnum ..`, with `fields` in source definition order
  (Profile v2). On a fieldless enum `enumTy = .enum ..` it constructs the
  payload-free variant `variantIdx` with `fields = []` (Profile v2).
- `.aggregateOrdering tagBits` corresponds to
  `Rvalue::Aggregate(AggregateKind::Adt, [])` constructing
  `core::cmp::Ordering::{Less, Equal, Greater}` (`library/core/src/cmp.rs`,
  lines 400-415, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "pub enum Ordering {
  >     ...
  >     Less = -1,
  >     ...
  >     Equal = 0,
  >     ...
  >     Greater = 1,
  > }"

  where `tagBits` is the `#[repr(i8)]` discriminant bit pattern (`255`, `0`, or
  `1`, matching `Trusted.MirSemantics.orderingTagBits`; Profile v2).
- `.useRetag op` corresponds to a retagging `Use(op, WithRetag::Yes)` of a
  type that is not retag-free, an exclusive `Rvalue::Reborrow(_, Mut, place)`
  (or same-type shared `Reborrow`) on a reference-bearing struct, or a
  same-lowered-type equal-layout `CastKind::Subtype` on a reference-bearing
  type.
- `.reifyFnPtr callee opnd ty` corresponds to
  `Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _), opnd, ty)`
  (Profile v2), evaluating `opnd` of type `MirTy.fnDef _` and reifying the
  resolved crate-local function `Program.bodies[callee]` into a callable
  non-null function pointer of type `ty = MirTy.fnPtr _` carrying reserved
  symbolic provenance `some 0` and target index `callee + 1`.
- `.unsupported` represents all other `Rvalue` variants (`ThreadLocalRef`,
  other `Aggregate`s not listed above, pre-runtime `CopyForDeref`, and
  incomplete `WrapUnsafeBinder`). -/
inductive Rvalue where
  | use (op : Operand)
  | binaryOp (op : BinOp) (lhs rhs : Operand)
  | unaryOp (op : UnOp) (opnd : Operand)
  | cast (kind : CastKind) (opnd : Operand) (ty : MirTy)
  | discriminant (place : Place)
  | useRetag (op : Operand)
  | ref (mutability : Mutability) (place : Place)
  | addressOf (mutability : Mutability) (place : Place)
  | fakeAddressOf (place : Place)
  | aggregateTuple (fields : List Operand)
  | aggregateArray (elemTy : MirTy) (elems : List Operand)
  | repeat_ (op : Operand) (elemTy : MirTy) (count : Nat)
  | aggregateRangeTo (elemTy : MirTy) (endOp : Operand)
  | aggregateRangeFrom (elemTy : MirTy) (startOp : Operand)
  | aggregateRange (elemTy : MirTy) (startOp endOp : Operand)
  | aggregateOption (variantIdx : Nat) (innerTy : MirTy)
      (payload : Option Operand)
  | aggregateStruct (structTy : MirTy) (fields : List Operand)
  | aggregateUnion (unionTy : MirTy) (fieldIdx : FieldIdx) (val : Operand)
  | aggregateRawPtr (pointeeTy : MirTy) (mutability : Mutability)
      (dataPtr : Operand) (metadata : Operand)
  | aggregateAdtEnum (enumTy : MirTy) (variantIdx : Nat)
      (fields : List Operand)
  | aggregateOrdering (tagBits : Nat)
  | reifyFnPtr (callee : DefId) (opnd : Operand) (ty : MirTy)
  | unsupported

end Trusted.MirAst

end
