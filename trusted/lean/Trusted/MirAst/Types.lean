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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Int.Basic

@[expose] public section

namespace Trusted.MirAst

/-!
# MIR Identifiers, Types, and Structural Equality (`Trusted.MirAst.Types`)

Core MIR index aliases (`DefId`, `LocalId`, `BasicBlockId`, `FieldIdx`),
type descriptors (`IntWidth`, `EnumTagRepr`, `EnumTy`, `MirTy`, `Mutability`),
and structural equality functions (`IntWidth.beq`, `MirTy.beq`, etc.). See
`Trusted.MirAst` for the full AST design rationale and modifier conventions.
-/

/-- Function definition identifier (`rustc_span::def_id::DefId` index in the
captured program unit; `compiler/rustc_span/src/def_id.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub struct DefId { ... pub index: DefIndex, pub krate: CrateNum, ... }" -/
abbrev DefId := Nat

/-- Local variable slot index (`rustc_middle::mir::Local` in
`compiler/rustc_middle/src/mir/mod.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "rustc_index::newtype_index! { ... pub struct Local { const RETURN_PLACE = 0;
> } }" -/
abbrev LocalId := Nat

/-- Basic-block index (`rustc_middle::mir::BasicBlock` in
`compiler/rustc_middle/src/mir/mod.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "rustc_index::newtype_index! { ... pub struct BasicBlock {
> const START_BLOCK = 0; } }" -/
abbrev BasicBlockId := Nat

/-- Aggregate field index (`rustc_abi::FieldIdx` in
`compiler/rustc_abi/src/layout.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "rustc_index::newtype_index! { ... pub struct FieldIdx {} }" -/
abbrev FieldIdx := Nat

/-- Memory allocation identifier (`rustc_middle::mir::interpret::AllocId` in
`compiler/rustc_middle/src/mir/interpret/mod.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub struct AllocId(pub NonZero<u64>);" -/
abbrev AllocId := Nat

/-- Integer and pointer-sized scalar widths (`i8`/`u8` through `i128`/`u128`
and target-pointer-sized `isize`/`usize`).

Corresponds to `rustc_ast_ir::IntTy` and `rustc_ast_ir::UintTy` in
`compiler/rustc_ast_ir/src/lib.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`) and the Rust Reference
(`src/types/numeric.md`, `rust-lang/reference`
`a286e1ecb8ce193d50056e4bb042eea9b23876ef`):

> "pub enum IntTy { Isize, I8, I16, I32, I64, I128, }"
> "pub enum UintTy { Usize, U8, U16, U32, U64, U128, }"
> (`compiler/rustc_ast_ir/src/lib.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)
>
> "The unsigned integer types consist of: ... `u8` ... `u16` ... `u32` ...
> `u64` ... `u128`"
> "The signed two's complement integer types consist of: ... `i8` ... `i16` ...
> `i32` ... `i64` ... `i128`"
> "The `isize` type is a signed two's complement integer type with the same
> number of bits as the platform's pointer type."
> (`src/types/numeric.md`, `rust-lang/reference`
> `a286e1ecb8ce193d50056e4bb042eea9b23876ef`) -/
inductive IntWidth where
  | i8 | i16 | i32 | i64 | i128 | isize

namespace IntWidth

/-- Size in bytes on 64-bit targets (`usize`/`isize` = 8 bytes), matching
`rustc_abi::Integer::size` (`compiler/rustc_abi/src/lib.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "I8 => Size::from_bytes(1), I16 => Size::from_bytes(2),
> I32 => Size::from_bytes(4), I64 => Size::from_bytes(8),
> I128 => Size::from_bytes(16)" -/
noncomputable def byteSize : IntWidth → Nat
  | .i8 => 1
  | .i16 => 2
  | .i32 => 4
  | .i64 | .isize => 8
  | .i128 => 16

/-- Width in bits (`8`, `16`, `32`, `64`, or `128`). -/
noncomputable def bitWidth (w : IntWidth) : Nat := w.byteSize * 8

end IntWidth

/-- Binary floating-point widths (`f32` and `f64`), corresponding to
`rustc_ast_ir::FloatTy` in `compiler/rustc_ast_ir/src/lib.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum FloatTy { F16, F32, F64, F128, }"

`f16` and `f128` have no constructor. -/
inductive FloatWidth where
  | f32 | f64

namespace FloatWidth

/-- The unsigned integer width with the same size and alignment, which stores
the float's raw IEEE 754 bit pattern: `f32` is stored like `u32` and `f64`
like `u64` (Rust Reference, `src/types/numeric.md`, `rust-lang/reference`
`a286e1ecb8ce193d50056e4bb042eea9b23876ef`: "The IEEE 754-2008 "binary32"
and "binary64" floating-point types are `f32` and `f64`, respectively.";
`src/type-layout.md`: `f32` has size 4 and `f64` has size 8). -/
noncomputable def bitsWidth : FloatWidth → IntWidth
  | .f32 => .i32
  | .f64 => .i64

/-- Explicit structural equality on `FloatWidth`. -/
noncomputable def beq : FloatWidth → FloatWidth → Bool
  | .f32, .f32 => true
  | .f64, .f64 => true
  | _, _ => false

end FloatWidth

/-- Element scalar type of a fixed-width packed SIMD vector (`MirTy.simd`).

Admits primitive fixed-size integers (`IntWidth` + signedness) and binary
floating-point types (`f32`/`f64`), matching `#[repr(simd)]` lane scalars
whose values have natural alignment and no invalid bit patterns
(`compiler/rustc_ty_utils/src/layout.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Pointer, `bool`, `char`, `f16`,
and `f128` lanes have no constructor. -/
inductive SimdElemTy where
  | int (width : IntWidth) (signed : Bool)
  | float (width : FloatWidth)

namespace SimdElemTy

/-- Size of a single SIMD lane in bytes on 64-bit targets. -/
noncomputable def byteSize : SimdElemTy → Nat
  | .int w _ => w.byteSize
  | .float w => w.bitsWidth.byteSize

/-- Base-2 logarithm of the lane's natural ABI alignment in bytes. -/
noncomputable def alignLog2 : SimdElemTy → Nat
  | .int .i8 _ => 0
  | .int .i16 _ => 1
  | .int .i32 _ => 2
  | .int .i64 _ | .int .isize _ => 3
  | .int .i128 _ => 4
  | .float .f32 => 2
  | .float .f64 => 3

end SimdElemTy

/-- Reference and raw-pointer mutability (`rustc_ast_ir::Mutability` in
`compiler/rustc_ast_ir/src/lib.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum Mutability { ... Not, Mut, }"

- `.shared` corresponds to `Mutability::Not` (`&T`, `*const T`).
- `.mut` corresponds to `Mutability::Mut` (`&mut T`, `*mut T`). -/
inductive Mutability where
  | shared
  | mut

/-- In-memory tag representation of a fieldless Rust enum, corresponding to
`rustc_abi::Variants` (`compiler/rustc_abi/src/lib.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum Variants<FieldIdx: Idx, VariantIdx: Idx> {
>     ...
>     Empty,
>     ...
>     Single {
>         ...
>         index: VariantIdx,
>     },
>     ...
>     Multiple {
>         tag: Scalar,
>         tag_encoding: TagEncoding<VariantIdx>,
>         tag_field: FieldIdx,
>         variants: IndexVec<VariantIdx, VariantLayout<FieldIdx>>,
>     },
> }"

Constructor correspondence:
- `.zeroSized` corresponds to `Variants::Single { index: 0 }` on an inhabited
  1-variant fieldless enum (`Size::ZERO` 0-byte ZST, where no tag bytes are
  stored in memory and `ConstValue::ZeroSized` represents the unique variant).
  Note that `#[repr(C)]` and `#[repr(int)]` 1-variant enums retain an explicit
  tag scalar (`Variants::Multiple` / `.scalar`) rather than `.zeroSized`.
- `.scalar width signed` corresponds to `Variants::Multiple { tag,
  tag_encoding: TagEncoding::Direct, tag_field: 0, .. }` where `tag` has
  primitive integer representation `(width, signed)` (`tag.primitive()` in
  `compiler/rustc_abi/src/lib.rs`). (Uninhabited 0-variant enums
  `Variants::Empty` have no admitted `EnumTagRepr` and are rejected by
  `Trusted.MirSemantics.enumAdmitted`.) -/
inductive EnumTagRepr where
  | zeroSized
  | scalar (width : IntWidth) (signed : Bool)

/-- Structural descriptor for a fieldless Rust enum (`TyKind::Adt(def, _)` with
`def.is_enum()` and zero fields on every variant), carrying its nominal
type-identity key `id`, its `Ty::discriminant_ty` integer representation
`(discrWidth, discrSigned)`, its in-memory tag representation `tagRepr`, and
its declaration-indexed discriminant bit-pattern table `discriminants`.

Corresponds to `rustc_middle::ty::util::Discr`
(`compiler/rustc_middle/src/ty/util.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`), `Ty::discriminant_ty`
(`compiler/rustc_middle/src/ty/sty.rs:1717`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`), and the Rust Reference
(`src/items/enumerations.md`, `rust-lang/reference`
`a286e1ecb8ce193d50056e4bb042eea9b23876ef`):

> "pub struct Discr<'tcx> {
>     /// Bit representation of the discriminant (e.g., `-1i8` is `0xFF_u128`).
>     pub val: u128,
>     pub ty: Ty<'tcx>,
> }"
> (`compiler/rustc_middle/src/ty/util.rs`, `rust-lang/rust`
> `8144389c895da997dbdecaa635e41d6a50be6ffd`)
>
> "Enums without a [primitive representation] have discriminants of type
> `isize`."
> "Enums with a [primitive representation] have discriminants of the type named
> by the representation."
> (`src/items/enumerations.md`, `rust-lang/reference`
> `a286e1ecb8ce193d50056e4bb042eea9b23876ef`)

Each entry `d ∈ discriminants` stores the unsigned bit pattern `Discr.val`
truncated to `discrWidth` (`d < Nat.pow 2 discrWidth.bitWidth`; e.g., `-1i8` is
`255` and `-1isize` on 64-bit targets is `2^64 - 1`).

All five fields (`id` plus the four discriminant and tag layout fields) are
required explicitly (with no defaults) so a producer cannot silently inherit an
`isize` discriminant or tag layout that disagrees with `rustc`. Direct
`Rvalue::Aggregate(AggregateKind::Adt, [])` enum construction is intentionally
out of scope and fails closed as `Rvalue.unsupported` (fieldless enum values
are modeled via constant and `Rvalue.discriminant` operations). -/
structure EnumTy where
  id : Nat
  discrWidth : IntWidth
  discrSigned : Bool
  tagRepr : EnumTagRepr
  discriminants : List Nat

/-- Explicit byte layout of a concrete (non-generic, `Drop`-free) Rust `struct`
(`TyKind::Adt(def, [])` with `def.is_struct()`), as computed by `rustc`'s
`tcx.layout_of` (`compiler/rustc_abi/src/lib.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "/// Struct-like placement, with precomputed offsets.
> ///
> /// Fields are guaranteed to not overlap, but note that gaps
> /// before, between and after all the fields are NOT always
> /// padding, and as such their contents may not be discarded.
> /// For example, enum variants leave a gap at the start,
> /// where the discriminant field in the enum layout goes.
> Arbitrary {
>     /// Offsets for the first byte of each field,
>     /// ordered to match the source definition order.
>     /// This vector does not go in increasing order.
>     ...
>     offsets: IndexVec<FieldIdx, Size>,"

- `id` is the struct's nominal type-identity key (like `EnumTy.id`).
- `size` and `alignLog2` are `LayoutData::size` and the base-2 logarithm of
  `LayoutData::align`.
- `fieldOffsets[i]` is `FieldsShape::Arbitrary::offsets[i]`, the byte offset
  of field `i` in source definition order. `#[repr(Rust)]` structs may reorder
  fields in memory, so the offsets are explicit rather than derived from the
  declaration order.

A plain `struct` has no enum tag, so its gaps are padding.
`Trusted.MirSemantics.layoutOfArrayV2` (with `structFieldSpansV2`) checks
that the offsets are aligned, in bounds, and non-overlapping before any
memory access uses them. -/
structure StructLayout where
  id : Nat
  size : Nat
  alignLog2 : Nat
  fieldOffsets : List Nat

/-- How a payload enum (`MirTy.adtEnum`) stores its variant, following
`rustc_abi::Variants` and `TagEncoding`
(`compiler/rustc_abi/src/lib.rs:1964-2000`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub enum TagEncoding<VariantIdx: Idx> {
>     /// The tag directly stores the discriminant, but possibly with a
>     /// smaller layout
>     /// (so converting the tag to the discriminant can require sign
>     /// extension).
>     Direct,
>     ...
>     /// For a variant with variant index `i`, such that
>     /// `i != untagged_variant`,
>     /// the tag is set to
>     /// `(i - niche_variants.start).wrapping_add(niche_start)`
>     /// (this is wrapping arithmetic using the type of the niche field,
>     ...
>     Niche {
>         untagged_variant: VariantIdx,
>         ...
>         niche_variants: RangeInclusive<VariantIdx>,
>         ...
>         niche_start: u128,
>     },
> }"

- `.empty` is `Variants::Empty` (or an uninhabited `Variants::Single`): no
  variant is inhabited, no tag is stored, and every load or decode fails as
  undefined behavior while preserving the enum's `size` and `alignLog2`.
- `.single` is `Variants::Single { index }`: no tag is stored, and
  `tagValidStart = tagValidEnd = index` names the one inhabited variant
  (variant 0 of a one-variant enum, or the inhabited variant of an enum
  such as `Result<Infallible, E>` whose other variants are uninhabited).
- `.direct` is `Variants::Multiple` with `TagEncoding::Direct`.
- `.niche untagged first last start` is `TagEncoding::Niche` with
  `untagged_variant = untagged`, `niche_variants = first..=last`, and
  `niche_start = start`. For it, "the discriminant and variant index of
  each variant coincide". -/
inductive AdtTagEncoding where
  | empty
  | single
  | direct
  | niche (untagged first last start : Nat)

/-- Layout of a payload enum (`MirTy.adtEnum`), as `rustc`'s `layout_of`
computes it for the enum (`LayoutData` with `Variants::Single` or
`Variants::Multiple`), plus its discriminants:
- `id` is the enum's nominal type-identity key (like `EnumTy.id`), and
  `size` and `alignLog2` are `LayoutData::size` and the base-2 logarithm of
  `LayoutData::align`;
- `discrWidth`, `discrSigned`, and `discriminants` are as for `EnumTy`: the
  `Ty::discriminant_ty` and each variant's `Discr.val` bit pattern
  truncated to `discrWidth`, in declaration order;
- `tagOffset` is the byte offset of `Variants::Multiple::tag_field`,
  `tagWidth` and `tagSigned` the integer `tag.primitive().to_int_ty()`, and
  `tagValidStart`/`tagValidEnd` the tag scalar's `WrappingRange`
  (`start..=end`, wrapping when `end < start`), or, for `.single`, both the
  inhabited variant's index;
- `encoding` is the tag encoding.

Each variant's fields are packed into one `.struct_` payload whose size and
alignment are the enum's and whose field offsets are `rustc`'s offsets of
the variant's fields within the enum; the tag sits in a gap of every tagged
variant (`Trusted.MirSemantics.adtEnumHeadWfV2` and `adtVariantsWfV2`
check this). -/
structure AdtEnumLayout where
  id : Nat
  size : Nat
  alignLog2 : Nat
  discrWidth : IntWidth
  discrSigned : Bool
  discriminants : List Nat
  tagOffset : Nat
  tagWidth : IntWidth
  tagSigned : Bool
  tagValidStart : Nat
  tagValidEnd : Nat
  encoding : AdtTagEncoding

/-- Structural MIR type descriptors carried directly by value in
`Trusted.MirAst`.

Corresponds to monomorphized `rustc_type_ir::TyKind` in
`compiler/rustc_type_ir/src/ty_kind.rs` (`rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub enum TyKind<I: Interner> { Bool, Char, Int(IntTy), Uint(UintTy),
> Float(FloatTy), Adt(I::AdtDef, I::GenericArgs), Foreign(I::ForeignId),
> Str, Array(I::Ty, Const<I>), Pat(I::Ty, I::Pat), Slice(I::Ty),
> RawPtr(I::Ty, Mutability), Ref(Region<I>, I::Ty, Mutability),
> FnDef(I::FunctionId, ty::Binder<I, I::GenericArgs>),
> FnPtr(ty::Binder<I, FnSigTys<I>>, FnHeader<I>),
> UnsafeBinder(UnsafeBinderInner<I>), Dynamic(...), Closure(...),
> CoroutineClosure(...), Coroutine(...), CoroutineWitness(...), Never,
> Tuple(I::Tys), ... }"

Constructor correspondence:
- `.bool` corresponds to `TyKind::Bool`.
- `.int width true` corresponds to `TyKind::Int(width)` (`i8`, `i16`, `i32`,
  `i64`, `i128`, `isize`).
- `.int width false` corresponds to `TyKind::Uint(width)` (`u8`, `u16`, `u32`,
  `u64`, `u128`, `usize`).
- `.unit` corresponds to the 0-element unit tuple `TyKind::Tuple([])` (`()`).
- `.never` corresponds to the uninhabited never type `TyKind::Never` (`!`).
- `.char` corresponds to `TyKind::Char` (a Unicode scalar value).
- `.ordering` corresponds to `TyKind::Adt(def, [])` where `def` is the
  `core::cmp::Ordering` lang item, the result type of `BinOp::Cmp`
  (`library/core/src/cmp.rs`, `rust-lang/rust`
  `8144389c895da997dbdecaa635e41d6a50be6ffd`):

  > "// This is a lang item only so that `BinOp::Cmp` in MIR can return it.
  > // It has no special behavior, but does require that the three variants
  > // `Less`/`Equal`/`Greater` remain `-1_i8`/`0_i8`/`+1_i8` respectively.
  > #[lang = \"Ordering\"]
  > #[repr(i8)]
  > pub enum Ordering {
  >     ...
  >     Less = -1,
  >     ...
  >     Equal = 0,
  >     ...
  >     Greater = 1,
  > }"
- `.enum ty` corresponds to a fieldless `TyKind::Adt(def, _)` enum
  (`def.is_enum()` where every variant has zero fields), carrying `ty : EnumTy`
  with its nominal `id`, `Ty::discriminant_ty` `(discrWidth, discrSigned)`,
  in-memory `tagRepr` (`Variants::Single` ZST vs. direct `Variants::Multiple`
  scalar tag), and variant `discriminants` bit patterns.
- `.tuple fields` corresponds to non-empty `TyKind::Tuple(fields)` (empty
  `TyKind::Tuple([])` corresponds to `.unit`). Only the `(T, bool)` result
  type of `BinOp::{Add,Sub,Mul}WithOverflow` on an integer `T`
  (`.tuple [.int w s, .bool]`) is executable; see
  `Trusted.MirSemantics.isOverflowPairTy`.
- `.ref mutability pointee` corresponds to `TyKind::Ref(_, pointee, mutability)`
  (regions are erased at runtime).
- `.rawPtr mutability pointee` corresponds to
  `TyKind::RawPtr(pointee, mutability)`.
- `.slice elem` corresponds to `TyKind::Slice(elem)`; it is unsized and
  appears only behind `.ref` or `.rawPtr` (Profile v2)
  (`compiler/rustc_type_ir/src/ty_kind.rs:146-147`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "/// The pointee of an array slice. Written as `[T]`.
  > Slice(I::Ty),"
- `.str` corresponds to `TyKind::Str`; it is unsized and appears behind `.ref`
  (`&str`, `&mut str`) or `.rawPtr` (`*const str`, `*mut str`, Profile v2)
  (`compiler/rustc_type_ir/src/ty_kind.rs:131-132`, same pin):

  > "/// The pointee of a string slice. Written as `str`.
  > Str,"
- `.array elem len` corresponds to `TyKind::Array(elem, len)` (Profile v2).
- `.rangeTo elem`, `.rangeFrom elem`, and `.range elem` correspond to the
  `core::ops::RangeTo<elem>`, `core::ops::RangeFrom<elem>`, and
  `core::ops::Range<elem>` `Adt` structs used to index slices (Profile v2)
  (`library/core/src/ops/range.rs:82-89,197-201,281-285`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "pub struct Range<Idx> {
  >     /// The lower bound of the range (inclusive).
  >     ...
  >     pub start: Idx,
  >     /// The upper bound of the range (exclusive).
  >     ...
  >     pub end: Idx,
  > }
  > ...
  > pub struct RangeFrom<Idx> {
  >     /// The lower bound of the range (inclusive).
  >     ...
  >     pub start: Idx,
  > }
  > ...
  > pub struct RangeTo<Idx> {
  >     /// The upper bound of the range (exclusive).
  >     ...
  >     pub end: Idx,
  > }"

  Profile v2 admits only `elem = usize` (`isSupportedV2LocalTy`).
- `.option elem` corresponds to `core::option::Option<elem>` (Profile v2)
  (`library/core/src/option.rs:597-606`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "pub enum Option<T> {
  >     /// No value.
  >     ...
  >     None,
  >     /// Some value of type `T`.
  >     ...
  >     Some(... T),
  > }"
- `.struct_ layout fields` corresponds to a concrete `TyKind::Adt(def, [])`
  with `def.is_struct()`, carrying its `rustc` layout and its field types in
  source definition order (Profile v2).
- `.recAdt id defn` is a crate-local, non-generic, self-recursive struct
  (Profile v2) such as `struct Node { next: Option<Box<Node>> }`, written as
  the closed term `μ id. defn`. `defn` is the struct's own `.struct_` with
  `StructLayout.id = id`, in which each recursive occurrence of the struct is
  `.recSelf id`. `Trusted.MirSemantics.recTyWfV2` requires every `.recSelf id`
  to sit directly under a `Box` or `Vec` pointee (stricter than `rustc`'s
  `E0072`, which also allows references, `Rc`, and raw pointers), so the inline
  layout of `defn` is finite: a `Box<Self>` field is one thin pointer whatever
  `Self` is. Every occurrence of the struct is the same closed term, so
  syntactic equality (`MirTy.beq`) is type equality.
  `Trusted.MirSemantics.recTysAdmittedV2` checks these conditions at body
  admission; mutually recursive types are refused.
- `.recSelf id` is the recursive occurrence of the enclosing `.recAdt id _`;
  `Trusted.MirSemantics.unfoldRecV2` replaces it by that closed term.
- `.adtEnum layout variants` corresponds to an enum `TyKind::Adt(def, args)`
  with `def.is_enum()` that has a variant with fields (Profile v2): a
  crate-local non-generic enum, or `core::result::Result<T, E>` or
  `core::option::Option<T>` (when `T` has no `.option` layout). `variants`
  holds one `.struct_` per variant in declaration order, carrying the
  variant's fields (none for a fieldless variant); see `AdtEnumLayout`.
- `.nonZero width signed` corresponds to `core::num::NonZero<T>`
  (`library/core/src/num/nonzero.rs#L99-L100`, `#L125-L128`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "`NonZero<T>` is guaranteed to have the same layout and bit validity as
  > `T` with the exception that the all-zero bit pattern is invalid."
  > "`#[repr(transparent)]`
  > `#[rustc_nonnull_optimization_guaranteed]`
  > `#[rustc_diagnostic_item = "NonZero"]`
  > `pub struct NonZero<T: ZeroablePrimitive>(T::NonZeroInner);`"

  Profile v2 restricts `T` to primitive integer types (excluding
  `NonZero<char>`).
- `.nonNull pointee` corresponds to `core::ptr::NonNull<pointee>`
  (`library/core/src/ptr/non_null.rs:12,71-76`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "/// `*mut T` but non-zero and [covariant]."
  > "#[repr(transparent)]
  > #[rustc_nonnull_optimization_guaranteed]
  > #[rustc_diagnostic_item = "NonNull"]
  > pub struct NonNull<T: PointeeSized> {
  >     pointer: crate::pattern_type!(*const T is !null),
  > }"

  It has the layout and value representation of `.rawPtr .mut pointee` (a
  thin `Val.ptr`, or a wide `Val.slicePtr` for a `[T]` or `str` pointee),
  except that a null pointer is not a valid value
  (`Trusted.MirSemantics.checkValV2`, `decodeValV2`), which gives
  `Option<NonNull<T>>` (`.option (.nonNull pointee)`) the null-pointer niche.
  Like a raw pointer, it carries no validity invariant on its target.
- `.float w` corresponds to `TyKind::Float(FloatTy::F32)` (`f32`) or
  `TyKind::Float(FloatTy::F64)` (`f64`) (Profile v2). A float value is
  its raw bit pattern (`Val.scalar` of width `w.bitsWidth`, unsigned), so
  every bit pattern is a valid value and copies, moves, memory accesses, and
  constants are exact. No operation interprets the bits: arithmetic,
  comparisons, and casts on floats fail closed.
- `.dynTrait traitId` corresponds to a crate-local, safe, object-safe
  `TyKind::Dynamic(preds, ..)` (`compiler/rustc_type_ir/src/ty_kind.rs`,
  `rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`), keyed by the
  canonical trait-object hash `traitId` and backed by `VTableDesc` entries
  (Profile v2; admitted only behind single-level references or raw pointers).
- `.dynMetadata traitId` corresponds to `core::ptr::DynMetadata<dyn Trait>`
  (`LangItem::DynMetadata`, `library/core/src/ptr/metadata.rs`, same pin), a
  non-forged symbolic vtable handle carrying reserved provenance `0`
  (Profile v2).
- `.fmtFormatter` corresponds to `core::fmt::Formatter<'_>`
  (`library/core/src/fmt/mod.rs:561`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), an opaque layout-less sysroot
  struct admitted strictly behind `&mut` (`MirTy.ref .mut .fmtFormatter`, an
  8-byte thin pointer). Owned `Formatter`, `&Formatter`, raw pointers to
  `Formatter`, and fields/arrays/slices/options of `Formatter` fail closed.
- `.simd elem lanes alignLog2` corresponds to a fixed-width packed
  `#[repr(simd)]` vector type without trailing padding
  (`size = lanes * elem.byteSize`, `align = 2^alignLog2`,
  `elem.alignLog2 ≤ alignLog2 ≤ 29`), such as `core::arch::x86_64::__m128`
  through `__m512bh` and `core::simd::Simd<T, N>` (Profile v2;
  `compiler/rustc_ty_utils/src/layout.rs`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`). Scalable vectors and
  non-packed SIMD structs with trailing padding remain refused.
- `.fnDef id` corresponds to a concrete zero-sized function-item type
  `TyKind::FnDef(def, args)` (Profile v2), keyed by its nominal `id`
  (derived from its canonical definition path and concrete region-erased
  generic arguments). It has size `0`, alignment `1`, and a single
  inhabited zero-sized value (`Val.unit`); direct calls to `FnDef` resolve
  statically, and crate-local `extern "Rust"` items reify via
  `Rvalue.reifyFnPtr`, while `ClosureFnPointer` and `FnPtrToPtr` stay
  fail-closed.
- `.fnPtr id` corresponds to a concrete function-pointer type
  `TyKind::FnPtr(sig_tys, hdr)` (Profile v2), keyed by its nominal `id`
  (derived from its canonical region-erased signature and header). It has
  pointer size and alignment (`8` bytes, alignment `8` on 64-bit targets)
  and represents either an opaque non-null address (`Val.scalar` of unsigned
  `isize` width with `bits ≠ 0`) or a provenance-bearing function pointer
  (`Val.ptr` carrying reserved symbolic provenance `some 0` and 1-based body
  index `callee + 1`, or data provenance `some aid` with `aid ≥ 1`); a null
  (`0`) bit pattern is immediate UB, matching `rustc`'s `1..=usize::MAX`
  scalar validity range and enabling `Option<fn(...)>` null-pointer niche
  encoding. Indirect calls (`TerminatorKind.callIndirect`) dispatch
  provenance-backed `some 0` pointers to `Program.bodies[callee]` and fault
  `.undefined` on forged integer or data pointers.
- `.union_ layout fields` corresponds to a concrete pointer-free
  `TyKind::Adt(def, args)` with `def.is_union()`, carrying its `rustc`
  `FieldsShape::Union` layout (all field offsets `0`) and its field types in
  source definition order (Profile v2). Runtime values are raw `Val.bytes`
  byte buffers of length `layout.size` without provenance, so constructing a
  union from a narrow field preserves uninitialized tail bytes and reading a
  field decodes the prefix at that field's type.
- `.unsafeCell inner` models `core::cell::UnsafeCell<T>` under concurrent
  mode (`--concurrent`), with the exact layout and value representation of
  `inner` while keeping interior bytes opaque behind `&T`/`&[T]` validation.
- `.atomic inner` models `core::sync::atomic::Atomic<T>` under concurrent
  mode (`--concurrent`), with the exact layout and value representation of
  `inner` (`bool`, primitive integer, or sized `*mut U`) while keeping interior
  bytes opaque behind `&T`/`&[T]` validation.
- `.unsupported` represents all other `TyKind` variants (`f16`, `f128`,
  other `Adt`, `Foreign`, `Pat`, unmodeled `Dynamic`,
  `Closure`, `CoroutineClosure`, `Coroutine`, etc.), causing
  $M_{\text{anneal}}$ to fail closed with `FaultKind.unsupported`. -/
inductive MirTy where
  | bool
  | int (width : IntWidth) (signed : Bool)
  | unit
  | never
  | char
  | ordering
  | enum (ty : EnumTy)
  | tuple (fields : List MirTy)
  | ref (mutability : Mutability) (pointee : MirTy)
  | rawPtr (mutability : Mutability) (pointee : MirTy)
  | slice (elem : MirTy)
  | str
  | array (elem : MirTy) (len : Nat)
  | vec (elem : MirTy)
  | box (pointee : MirTy)
  | rangeTo (elem : MirTy)
  | rangeFrom (elem : MirTy)
  | range (elem : MirTy)
  | option (elem : MirTy)
  | struct_ (layout : StructLayout) (fields : List MirTy)
  | union_ (layout : StructLayout) (fields : List MirTy)
  | recAdt (id : Nat) (defn : MirTy)
  | recSelf (id : Nat)
  | adtEnum (layout : AdtEnumLayout) (variants : List MirTy)
  | nonZero (width : IntWidth) (signed : Bool)
  | float (width : FloatWidth)
  | dynTrait (traitId : Nat)
  | dynMetadata (traitId : Nat)
  | fmtFormatter
  | simd (elem : SimdElemTy) (lanes : Nat) (alignLog2 : Nat)
  | fnDef (id : Nat)
  | fnPtr (id : Nat)
  | unsafeCell (inner : MirTy)
  | atomic (inner : MirTy)
  | nonNull (pointee : MirTy)
  | unsupported

/-- Atomic memory ordering (`core::sync::atomic::Ordering`), distinct from
`core::cmp::Ordering` (`MirTy.ordering`). -/
inductive AtomicOrdering where
  | relaxed
  | release
  | acquire
  | acqRel
  | seqCst

/-- Explicit structural equality on `AtomicOrdering`. -/
noncomputable def AtomicOrdering.beq : AtomicOrdering → AtomicOrdering → Bool
  | .relaxed, .relaxed => true
  | .release, .release => true
  | .acquire, .acquire => true
  | .acqRel, .acqRel => true
  | .seqCst, .seqCst => true
  | _, _ => false

/-- Return `true` when `ty` is an unsized dynamically-sized MIR type
(`.slice _`, `.str`, or `.dynTrait _`), which may appear behind `.ref` or
`.rawPtr` but cannot be stored directly in a local slot by value. -/
noncomputable def isUnsizedTy : MirTy → Bool
  | .slice _ | .str | .dynTrait _ => true
  | _ => false

/-- Explicit structural equality on `IntWidth` (avoiding `deriving BEq` inside
`Trusted.*` so `TrustedBoundary.lean` sees only pure kernel definitions). -/
noncomputable def IntWidth.beq : IntWidth → IntWidth → Bool
  | .i8, .i8 => true
  | .i16, .i16 => true
  | .i32, .i32 => true
  | .i64, .i64 => true
  | .i128, .i128 => true
  | .isize, .isize => true
  | _, _ => false

/-- Embed a `SimdElemTy` lane descriptor as its corresponding scalar `MirTy`. -/
noncomputable def SimdElemTy.toMirTy : SimdElemTy → MirTy
  | .int w s => .int w s
  | .float w => .float w

/-- Explicit structural equality on `SimdElemTy`. -/
noncomputable def SimdElemTy.beq : SimdElemTy → SimdElemTy → Bool
  | .int w₁ s₁, .int w₂ s₂ => IntWidth.beq w₁ w₂ && (s₁ == s₂)
  | .float w₁, .float w₂ => FloatWidth.beq w₁ w₂
  | _, _ => false

/-- Explicit structural equality on `Mutability`. -/
noncomputable def Mutability.beq : Mutability → Mutability → Bool
  | .shared, .shared => true
  | .mut, .mut => true
  | _, _ => false

/-- Elementwise structural equality on `List Nat`. -/
noncomputable def natListBeq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && natListBeq xs ys
  | _, _ => false

/-- Explicit structural equality on `EnumTagRepr`. -/
noncomputable def EnumTagRepr.beq : EnumTagRepr → EnumTagRepr → Bool
  | .zeroSized, .zeroSized => true
  | .scalar w₁ s₁, .scalar w₂ s₂ => IntWidth.beq w₁ w₂ && (s₁ == s₂)
  | _, _ => false

/-- Explicit structural equality on `StructLayout`. -/
noncomputable def StructLayout.beq (a b : StructLayout) : Bool :=
  Nat.beq a.id b.id && Nat.beq a.size b.size &&
    Nat.beq a.alignLog2 b.alignLog2 &&
    natListBeq a.fieldOffsets b.fieldOffsets

/-- Explicit structural equality on `AdtTagEncoding`. -/
noncomputable def AdtTagEncoding.beq : AdtTagEncoding → AdtTagEncoding → Bool
  | .empty, .empty => true
  | .single, .single => true
  | .direct, .direct => true
  | .niche u₁ f₁ l₁ s₁, .niche u₂ f₂ l₂ s₂ =>
    Nat.beq u₁ u₂ && Nat.beq f₁ f₂ && Nat.beq l₁ l₂ && Nat.beq s₁ s₂
  | _, _ => false

/-- Explicit structural equality on `AdtEnumLayout`. -/
noncomputable def AdtEnumLayout.beq (a b : AdtEnumLayout) : Bool :=
  Nat.beq a.id b.id && Nat.beq a.size b.size &&
    Nat.beq a.alignLog2 b.alignLog2 &&
    IntWidth.beq a.discrWidth b.discrWidth &&
    (a.discrSigned == b.discrSigned) &&
    natListBeq a.discriminants b.discriminants &&
    Nat.beq a.tagOffset b.tagOffset && IntWidth.beq a.tagWidth b.tagWidth &&
    (a.tagSigned == b.tagSigned) &&
    Nat.beq a.tagValidStart b.tagValidStart &&
    Nat.beq a.tagValidEnd b.tagValidEnd &&
    AdtTagEncoding.beq a.encoding b.encoding

/-- Explicit structural equality on `EnumTy`. -/
noncomputable def EnumTy.beq (a b : EnumTy) : Bool :=
  Nat.beq a.id b.id &&
    IntWidth.beq a.discrWidth b.discrWidth &&
    (a.discrSigned == b.discrSigned) &&
    EnumTagRepr.beq a.tagRepr b.tagRepr &&
    natListBeq a.discriminants b.discriminants

mutual
  /-- Explicit structural equality on `MirTy`. -/
  noncomputable def MirTy.beq : MirTy → MirTy → Bool
    | .bool, .bool => true
    | .int w₁ s₁, .int w₂ s₂ => IntWidth.beq w₁ w₂ && (s₁ == s₂)
    | .unit, .unit => true
    | .never, .never => true
    | .char, .char => true
    | .ordering, .ordering => true
    | .enum ety₁, .enum ety₂ => EnumTy.beq ety₁ ety₂
    | .tuple fs₁, .tuple fs₂ => MirTy.beqList fs₁ fs₂
    | .ref m₁ p₁, .ref m₂ p₂ => Mutability.beq m₁ m₂ && MirTy.beq p₁ p₂
    | .rawPtr m₁ p₁, .rawPtr m₂ p₂ => Mutability.beq m₁ m₂ && MirTy.beq p₁ p₂
    | .slice e₁, .slice e₂ => MirTy.beq e₁ e₂
    | .str, .str => true
    | .array e₁ n₁, .array e₂ n₂ => Nat.beq n₁ n₂ && MirTy.beq e₁ e₂
    | .vec e₁, .vec e₂ => MirTy.beq e₁ e₂
    | .box p₁, .box p₂ => MirTy.beq p₁ p₂
    | .rangeTo e₁, .rangeTo e₂ => MirTy.beq e₁ e₂
    | .rangeFrom e₁, .rangeFrom e₂ => MirTy.beq e₁ e₂
    | .range e₁, .range e₂ => MirTy.beq e₁ e₂
    | .option e₁, .option e₂ => MirTy.beq e₁ e₂
    | .struct_ l₁ fs₁, .struct_ l₂ fs₂ =>
      StructLayout.beq l₁ l₂ && MirTy.beqList fs₁ fs₂
    | .union_ l₁ fs₁, .union_ l₂ fs₂ =>
      StructLayout.beq l₁ l₂ && MirTy.beqList fs₁ fs₂
    | .recAdt i₁ d₁, .recAdt i₂ d₂ => Nat.beq i₁ i₂ && MirTy.beq d₁ d₂
    | .recSelf i₁, .recSelf i₂ => Nat.beq i₁ i₂
    | .adtEnum l₁ vs₁, .adtEnum l₂ vs₂ =>
      AdtEnumLayout.beq l₁ l₂ && MirTy.beqList vs₁ vs₂
    | .nonZero w₁ s₁, .nonZero w₂ s₂ => IntWidth.beq w₁ w₂ && (s₁ == s₂)
    | .float w₁, .float w₂ => FloatWidth.beq w₁ w₂
    | .dynTrait a, .dynTrait b => Nat.beq a b
    | .dynMetadata a, .dynMetadata b => Nat.beq a b
    | .fmtFormatter, .fmtFormatter => true
    | .simd e₁ n₁ a₁, .simd e₂ n₂ a₂ =>
      SimdElemTy.beq e₁ e₂ && Nat.beq n₁ n₂ && Nat.beq a₁ a₂
    | .fnDef i₁, .fnDef i₂ => Nat.beq i₁ i₂
    | .fnPtr i₁, .fnPtr i₂ => Nat.beq i₁ i₂
    | .unsafeCell i₁, .unsafeCell i₂ => MirTy.beq i₁ i₂
    | .atomic i₁, .atomic i₂ => MirTy.beq i₁ i₂
    | .nonNull p₁, .nonNull p₂ => MirTy.beq p₁ p₂
    | .unsupported, .unsupported => true
    | _, _ => false

  /-- Elementwise structural equality on `List MirTy`. -/
  noncomputable def MirTy.beqList : List MirTy → List MirTy → Bool
    | [], [] => true
    | x :: xs, y :: ys => MirTy.beq x y && MirTy.beqList xs ys
    | _, _ => false
end

/-- Virtual method dispatch slot entry in a `VTableDesc`, mapping trait object
vtable slot index `slotIdx` (`rustc`'s `tcx.vtable_entries` order) to a concrete
captured body index `callee` in `Program.bodies`, along with whether the
method receiver requires `&mut self` (`requiresMut`). All three fields are
required explicitly with no defaults. -/
structure VTableMethodEntry where
  slotIdx : Nat
  callee : Nat
  requiresMut : Bool

/-- Symbolic vtable descriptor for a concrete `concreteTy : impl Trait` object
coercion into `MirTy.dynTrait traitId`, indexed by `vtableId : Nat` in
`Program.vtables` and `Body.vtables`. All five fields are required explicitly
with no defaults. -/
structure VTableDesc where
  traitId : Nat
  concreteTy : MirTy
  size : Nat
  alignLog2 : Nat
  methods : List VTableMethodEntry

/-- Explicit structural equality on `VTableMethodEntry`. -/
noncomputable def VTableMethodEntry.beq (a b : VTableMethodEntry) : Bool :=
  Nat.beq a.slotIdx b.slotIdx && Nat.beq a.callee b.callee &&
    (a.requiresMut == b.requiresMut)

/-- Elementwise structural equality on `List VTableMethodEntry`. -/
noncomputable def vtableMethodEntryListBeq :
    List VTableMethodEntry → List VTableMethodEntry → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    VTableMethodEntry.beq x y && vtableMethodEntryListBeq xs ys
  | _, _ => false

/-- Explicit structural equality on `VTableDesc`. -/
noncomputable def VTableDesc.beq (a b : VTableDesc) : Bool :=
  Nat.beq a.traitId b.traitId && MirTy.beq a.concreteTy b.concreteTy &&
    Nat.beq a.size b.size && Nat.beq a.alignLog2 b.alignLog2 &&
    vtableMethodEntryListBeq a.methods b.methods

/-- Elementwise structural equality on `List VTableDesc`. -/
noncomputable def vtableDescListBeq :
    List VTableDesc → List VTableDesc → Bool
  | [], [] => true
  | x :: xs, y :: ys => VTableDesc.beq x y && vtableDescListBeq xs ys
  | _, _ => false

end Trusted.MirAst

end
