// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use sha2::{Digest, Sha256};

use super::serialize::{
    serialize_boxed_ty, serialize_ty_slice, serialize_u128_decimal, serialize_u128_slice_decimal,
};

/// Admitted integer widths in the 64-bit little-endian capture profile,
/// corresponding 1-to-1 to `Trusted.MirAst.IntWidth`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum IntWidth {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

impl IntWidth {
    pub const fn bits(self) -> u32 {
        match self {
            Self::I8 => 8,
            Self::I16 => 16,
            Self::I32 => 32,
            Self::I64 | Self::Isize => 64,
            Self::I128 => 128,
        }
    }

    pub const fn mask(self) -> u128 {
        let bits = self.bits();
        if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 }
    }

    pub const fn lean_name(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::Isize => "isize",
        }
    }
}

/// Admitted binary floating-point widths, corresponding 1-to-1 to
/// `Trusted.MirAst.FloatWidth`. `f16` and `f128` stay refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum FloatWidth {
    F32,
    F64,
}

impl FloatWidth {
    /// The unsigned integer width with the same size and alignment, which
    /// stores the raw bit pattern (`Trusted.MirAst.FloatWidth.bitsWidth`).
    pub const fn bits_width(self) -> IntWidth {
        match self {
            Self::F32 => IntWidth::I32,
            Self::F64 => IntWidth::I64,
        }
    }

    pub const fn lean_name(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }
}

/// Element scalar type of a fixed-width packed SIMD vector (`Ty::Simd`),
/// corresponding 1-to-1 to `Trusted.MirAst.SimdElemTy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SimdElemTy {
    Int(IntTy),
    Float { width: FloatWidth },
}

/// Maximum lane count admitted by `rustc` (`MAX_SIMD_LANES = 32768`,
/// matching `Trusted.MirSemantics.simdAdmitted`).
pub const MAX_SIMD_LANES: usize = 32_768;

impl SimdElemTy {
    pub const fn byte_size(self) -> usize {
        match self {
            Self::Int(ity) => (ity.width.bits() / 8) as usize,
            Self::Float { width } => (width.bits_width().bits() / 8) as usize,
        }
    }

    pub const fn align_log2(self) -> u32 {
        match self {
            Self::Int(ity) => match ity.width {
                IntWidth::I8 => 0,
                IntWidth::I16 => 1,
                IntWidth::I32 => 2,
                IntWidth::I64 | IntWidth::Isize => 3,
                IntWidth::I128 => 4,
            },
            Self::Float { width } => match width {
                FloatWidth::F32 => 2,
                FloatWidth::F64 => 3,
            },
        }
    }

    pub fn to_ty(self) -> Ty {
        match self {
            Self::Int(ity) => Ty::Int(ity),
            Self::Float { width } => Ty::Float { width },
        }
    }

    pub fn lean_expr(self) -> String {
        match self {
            Self::Int(ity) => format!(
                "(Trusted.MirAst.SimdElemTy.int Trusted.MirAst.IntWidth.{} {})",
                ity.width.lean_name(),
                ity.signed
            ),
            Self::Float { width } => format!(
                "(Trusted.MirAst.SimdElemTy.float Trusted.MirAst.FloatWidth.{})",
                width.lean_name()
            ),
        }
    }
}

/// Whether `Ty::Simd { elem, lanes, align_log2 }` satisfies
/// `Trusted.MirSemantics.simdAdmitted`: `1 <= lanes <= 32768`, byte size
/// strictly below `2^61`, `elem.align_log2() <= align_log2 <= 29`, and
/// byte size divisible by `2^align_log2` (zero trailing padding).
pub const fn simd_admitted(elem: SimdElemTy, lanes: usize, align_log2: u32) -> bool {
    if lanes == 0 || lanes > MAX_SIMD_LANES {
        return false;
    }
    let Some(size) = lanes.checked_mul(elem.byte_size()) else {
        return false;
    };
    if (size as u64) >= (1u64 << 61) {
        return false;
    }
    if align_log2 < elem.align_log2() || align_log2 > 29 {
        return false;
    }
    let align_bytes = 1usize << align_log2;
    size % align_bytes == 0
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct IntTy {
    pub width: IntWidth,
    pub signed: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum EnumTagRepr {
    ZeroSized,
    Scalar(IntTy),
}

/// Recover discriminant bits from raw tag bits as `rustc` does for
/// `TagEncoding::Direct`. The tag is read at the integer type of its layout
/// primitive and then cast to the discriminant type ("Cast bits from tag
/// layout to discriminant layout."). That integer cast first makes sure the
/// value "is sign-extended *if* it has a signed type" and then truncates it to
/// the target size.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/discriminant.rs#L95-L96
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/discriminant.rs#L119-L123
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/cast.rs#L266-L286
pub(super) fn tag_bits_to_discr_bits(tag: IntTy, discr_width: IntWidth, raw_tag: u128) -> u128 {
    let masked_tag = raw_tag & tag.width.mask();
    let extended = if tag.signed {
        let shift = 128 - tag.width.bits();
        (((masked_tag << shift) as i128) >> shift) as u128
    } else {
        masked_tag
    };
    extended & discr_width.mask()
}

/// Validated fieldless enum descriptor matching `Trusted.MirAst.EnumTy` and
/// `Trusted.MirSemantics.enumAdmitted`.
///
/// Private fields guarantee that every `EnumTy` instance is inhabited, has
/// fewer than `2^32` variants, carries pairwise-distinct discriminants within
/// `discr_width`, and round-trips losslessly through `tag_repr`.
///
/// `id` is the nominal key that Lean compares in enum type equality. Capture
/// derives it with `extract::enum_id` from the enum's semantic path rather
/// than from a compiler index, and refuses any emitted key shared by two local
/// enum definitions in the crate. This constructor does not check how the key
/// was derived.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EnumTy {
    id: u32,
    discr_width: IntWidth,
    discr_signed: bool,
    tag_repr: EnumTagRepr,
    #[serde(serialize_with = "serialize_u128_slice_decimal")]
    discriminants: Vec<u128>,
    /// For an instantiation of a generic crate-local fieldless enum
    /// ([`EnumTy::with_instance_key`]), its canonical pre-hash key and the key
    /// of its definition; `None` otherwise. Its own id names no definition, so
    /// [`Ty::collect_enum_ids`] records the definition key instead (catching
    /// definitions that share a printed path) and
    /// [`check_enum_instance_ids`] checks the id. The model sees an ordinary
    /// `Trusted.MirAst.EnumTy` either way.
    #[serde(skip)]
    pub(super) instance: Option<(String, u32)>,
    /// Whether this enum is a crate-local definition (`true`) or a modeled
    /// sysroot fieldless enum such as `core::sync::atomic::Ordering` (`false`).
    #[serde(skip)]
    pub(super) local: bool,
}

impl EnumTy {
    pub fn try_new(
        id: u32,
        discr: IntTy,
        tag_repr: EnumTagRepr,
        discriminants: Vec<u128>,
    ) -> Result<Self, String> {
        if discriminants.is_empty() {
            return Err("uninhabited zero-variant enums are unsupported".into());
        }
        if u64::try_from(discriminants.len()).unwrap_or(u64::MAX) >= (1u64 << 32) {
            return Err("enum variant count is at or above 2^32".into());
        }
        let discr_mask = discr.width.mask();
        for &d in &discriminants {
            if d > discr_mask {
                return Err("enum discriminant exceeds its discriminant width".into());
            }
        }
        let unique: BTreeSet<u128> = discriminants.iter().copied().collect();
        if unique.len() != discriminants.len() {
            return Err("duplicate enum discriminants are unsupported".into());
        }
        match tag_repr {
            EnumTagRepr::ZeroSized => {
                if discriminants.len() != 1 {
                    return Err("zero-sized enum tag requires a single variant".into());
                }
            }
            EnumTagRepr::Scalar(tag) => {
                let tag_mask = tag.width.mask();
                for &d in &discriminants {
                    let recovered = tag_bits_to_discr_bits(tag, discr.width, d & tag_mask);
                    if recovered != d {
                        return Err(
                            "enum discriminant does not round-trip through its tag representation"
                                .into(),
                        );
                    }
                }
            }
        }
        Ok(Self {
            id,
            discr_width: discr.width,
            discr_signed: discr.signed,
            tag_repr,
            discriminants,
            instance: None,
            local: true,
        })
    }

    /// Mark this fieldless enum as a sysroot definition (not crate-local) so
    /// nominal local-definition collision checks treat its key like a sysroot
    /// payload enum.
    pub fn as_sysroot(self) -> Self {
        Self { local: false, ..self }
    }

    /// Mark this crate-local fieldless enum as the instantiation keyed by
    /// `key` of the definition keyed by `def`. The digest of `key`
    /// ([`synthetic_struct_id`]) must be its id, so the emitted id always
    /// derives from the whole instantiation key.
    pub fn with_instance_key(self, key: String, def: u32) -> Result<Self, String> {
        if self.instance.is_some() || synthetic_struct_id(&key) != self.id {
            return Err(format!("enum instantiation id does not derive from its key `{key}`"));
        }
        Ok(Self { instance: Some((key, def)), ..self })
    }

    /// Whether this enum is an instantiation of a generic crate-local
    /// fieldless enum definition.
    pub fn is_instance(&self) -> bool {
        self.instance.is_some()
    }

    pub fn id(&self) -> u32 {
        self.id
    }

    pub fn discr(&self) -> IntTy {
        IntTy { width: self.discr_width, signed: self.discr_signed }
    }

    pub fn tag_repr(&self) -> EnumTagRepr {
        self.tag_repr
    }

    pub fn discriminants(&self) -> &[u128] {
        &self.discriminants
    }
}

/// Validated struct layout descriptor matching `Trusted.MirAst.StructLayout`
/// and the checks of `Trusted.MirSemantics.layoutOfArrayV2` and
/// `structFieldSpansV2`.
///
/// `field_offsets` are indexed in field-declaration (`FieldIdx`) order, not
/// memory order. `id` is the nominal key that `extract::struct_id` derives
/// from the struct's semantic path; `capture.rs` refuses any emitted key
/// shared by two local struct definitions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StructLayout {
    pub(super) id: u32,
    pub(super) size: usize,
    pub(super) align_log2: u32,
    pub(super) field_offsets: Vec<usize>,
}

impl StructLayout {
    pub fn id(&self) -> u32 {
        self.id
    }

    pub fn size(&self) -> usize {
        self.size
    }

    pub fn align_log2(&self) -> u32 {
        self.align_log2
    }

    pub fn field_offsets(&self) -> &[usize] {
        &self.field_offsets
    }
}

/// Validated struct type matching `Trusted.MirAst.MirTy.struct_`.
///
/// Private fields guarantee the layout invariants shared by every constructor
/// (mirroring `layoutOfArrayV2` and `structFieldSpansV2`): one offset per
/// field, every field placed aligned to `min(field_align, struct_align)` and
/// in bounds, nonzero-size fields pairwise disjoint, and a size that is a
/// multiple of the alignment and below `2^61`. Field-type admission depends on
/// the constructor:
/// [`StructTy::try_new`], [`StructTy::try_new_synthetic`], and
/// [`StructTy::try_new_tuple`] restrict every field to owned Profile v2 data
/// ([`Ty::is_owned_data`]); [`StructTy::try_new_variant`] additionally admits
/// enum-variant reference fields ([`Ty::is_ref_enum_field_v2`]); and
/// [`StructTy::try_new_ptr_or_ref`] and
/// [`StructTy::try_new_synthetic_ptr_or_ref`] (crate-local structs and their
/// concrete generic instantiations) additionally admit 1-level borrowed
/// reference or raw-pointer fields ([`Ty::is_ptr_or_ref_struct_field_v2`]).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StructTy {
    pub(super) layout: StructLayout,
    #[serde(serialize_with = "serialize_ty_slice")]
    pub(super) fields: Vec<Ty>,
    /// Canonical pre-hash identity key for a synthetic (non-local) struct
    /// (`Some(...)`) — such as a tuple lowered to a struct
    /// ([`StructTy::try_new_tuple`]) or a monomorphized sysroot struct
    /// ([`StructTy::try_new_synthetic`]) — or `None` for a crate-local nominal
    /// struct definition. The model sees an ordinary `.struct_` either way;
    /// retaining the pre-hash key lets [`check_synthetic_struct_ids`] reject
    /// 32-bit digest collisions even between distinct synthetic structs that
    /// share a layout and field list.
    #[serde(skip)]
    pub(super) synthetic: Option<String>,
    /// The key of the generic crate-local struct definition that this
    /// synthetic struct instantiates ([`StructTy::with_instance_def`]), which
    /// [`Ty::collect_struct_ids`] records so that definitions sharing a
    /// printed path are refused.
    #[serde(skip)]
    pub(super) instance_def: Option<u32>,
}

impl StructTy {
    pub fn try_new(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(id, size, align_log2, field_offsets, fields, Ty::is_owned_data)
    }

    /// A payload enum variant's payload struct, whose fields may also be
    /// those of a payload enum with reference fields
    /// ([`Ty::is_ref_enum_field_v2`]) or non-addressable overflow-pair fields
    /// ([`Ty::is_overflow_pair_enum_field_v2`]); [`AdtEnumTy`] then admits the
    /// enum only as owned data, as a ref enum, or as a non-addressable
    /// overflow-pair enum ([`Ty::is_supported_v2_local`]).
    pub fn try_new_variant(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(id, size, align_log2, field_offsets, fields, |f| {
            f.is_owned_data()
                || f.is_ref_enum_field_v2()
                || f.is_overflow_pair_enum_field_v2()
        })
    }

    /// An uninhabited payload enum variant's payload struct
    /// (`rustc_abi::LayoutCalculator::uninhabited_variant`,
    /// `FieldsShape::Union`), matching the uninhabited branch of
    /// `Trusted.MirSemantics.adtVariantWfV2`. At least one field must be
    /// uninhabited (`!f.is_inhabited_v2()`), and every field must belong to
    /// the admitted variant-field fragment and have a Profile v2 layout, while
    /// field offsets are not required to fit within or be disjoint from the
    /// enum's size/alignment (e.g. `B(u64, Empty)` inside a 4-byte enum).
    pub fn try_new_uninhabited_variant(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if field_offsets.len() != fields.len() {
            return Err(format!(
                "struct layout has {} offsets for {} fields",
                field_offsets.len(),
                fields.len()
            ));
        }
        let size_u64 = u64::try_from(size).map_err(|_| "struct size overflows u64")?;
        if size_u64 >= (1u64 << 61) {
            return Err(format!("struct size {size} is not below 2^61"));
        }
        let Some(align) = (align_log2 <= 29).then(|| 1u64 << align_log2) else {
            return Err(format!("struct alignment 2^{align_log2} is unsupported"));
        };
        if !size_u64.is_multiple_of(align) {
            return Err(format!("struct size {size} is not a multiple of its alignment {align}"));
        }
        for (index, field) in fields.iter().enumerate() {
            if !(field.is_owned_data()
                || field.is_ref_enum_field_v2()
                || field.is_overflow_pair_enum_field_v2())
            {
                return Err(format!(
                    "struct field {index} of type {field:?} is outside the Profile v2 owned \
                     data fragment"
                ));
            }
            if field.v2_layout().is_none() {
                return Err(format!("struct field {index} of type {field:?} lacks layout"));
            }
        }
        if !fields.iter().any(|f| !f.is_inhabited_v2()) {
            return Err("uninhabited enum variant must have an uninhabited field".into());
        }
        Ok(Self {
            layout: StructLayout { id, size, align_log2, field_offsets },
            fields,
            synthetic: None,
            instance_def: None,
        })
    }

    /// A crate-local struct whose fields may be owned data or borrowed
    /// references / raw pointers ([`Ty::is_ptr_or_ref_struct_field_v2`]).
    /// [`Ty::is_supported_v2_local`] admits the struct only when it is purely
    /// owned data or satisfies [`Ty::is_ptr_or_ref_struct_field_v2`]
    /// (preventing structs that mix `Vec`/`Box` heap handles with refs/raw
    /// pointers).
    pub fn try_new_ptr_or_ref(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(id, size, align_log2, field_offsets, fields, |f| {
            f.is_owned_data() || f.is_ptr_or_ref_struct_field_v2() || f.is_ref_enum_field_v2()
        })
    }

    /// Raw-pointer wrapper structs admitted under Profile v3 Tree Borrows
    /// (`Trusted.MirSemantics.isSupportedTbStructTy`), e.g. `WriteBackOnDrop`.
    pub fn try_new_tb(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(
            id,
            size,
            align_log2,
            field_offsets,
            fields,
            Ty::is_supported_tb_struct_field,
        )
    }

    /// A synthetic (non-local) struct lowered to `MirTy.struct_` under
    /// Profile v3 Tree Borrows (admitting raw-pointer fields inside
    /// `UnsafeCell<*mut T>` / `Cell<*mut T>` wrappers).
    pub fn try_new_synthetic_tb(
        key: String,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if key.is_empty() {
            return Err("synthetic struct key must be non-empty".into());
        }
        let id = synthetic_struct_id(&key);
        let sty = Self::try_new_tb(id, size, align_log2, field_offsets, fields)?;
        Ok(Self { synthetic: Some(key), ..sty })
    }

    pub(super) fn try_new_with(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
        field_ok: impl Fn(&Ty) -> bool,
    ) -> Result<Self, String> {
        if field_offsets.len() != fields.len() {
            return Err(format!(
                "struct layout has {} offsets for {} fields",
                field_offsets.len(),
                fields.len()
            ));
        }
        let size_u64 = u64::try_from(size).map_err(|_| "struct size overflows u64")?;
        // `obj_size_bound` "Returns **exclusive** upper bound on object size
        // in bytes", which is `64 => 1 << 61` on the admitted 64-bit targets;
        // `Trusted.MirSemantics.structSizeBound` is the same bound.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L597-L615
        if size_u64 >= (1u64 << 61) {
            return Err(format!("struct size {size} is not below 2^61"));
        }
        let Some(align) = 1u64.checked_shl(align_log2).filter(|a| *a < (1u64 << 61)) else {
            return Err(format!("struct alignment 2^{align_log2} is unsupported"));
        };
        if !size_u64.is_multiple_of(align) {
            return Err(format!("struct size {size} is not a multiple of its alignment {align}"));
        }
        let mut occupied: Vec<(usize, usize)> = Vec::with_capacity(fields.len());
        for (index, (field, &offset)) in fields.iter().zip(&field_offsets).enumerate() {
            if !field_ok(field) {
                return Err(format!(
                    "struct field {index} of type {field:?} is outside the Profile v2 owned \
                     data fragment"
                ));
            }
            let Some((field_size, field_align_log2)) = field.v2_layout() else {
                return Err(format!("struct field {index} of type {field:?} lacks layout"));
            };
            let eff_align_log2 = field_align_log2.min(align_log2);
            if !offset.is_multiple_of(1usize << eff_align_log2) {
                return Err(format!("struct field {index} offset {offset} is misaligned"));
            }
            let end = offset
                .checked_add(field_size)
                .filter(|end| *end <= size)
                .ok_or_else(|| format!("struct field {index} exceeds the struct size {size}"))?;
            if field_size != 0 {
                if occupied.iter().any(|&(s, e)| offset < e && s < end) {
                    return Err(format!("struct field {index} overlaps another field"));
                }
                occupied.push((offset, end));
            }
        }
        Ok(Self {
            layout: StructLayout { id, size, align_log2, field_offsets },
            fields,
            synthetic: None,
            instance_def: None,
        })
    }

    /// A synthetic (non-local) struct lowered to `MirTy.struct_`, keyed by the
    /// canonical pre-hash identity string `key` (via [`synthetic_struct_id`]).
    /// Such a struct is not a crate-local nominal definition, so the
    /// crate-local struct collision check skips it ([`Ty::collect_struct_ids`])
    /// and [`check_synthetic_struct_ids`] checks it instead.
    pub fn try_new_synthetic(
        key: String,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if key.is_empty() {
            return Err("synthetic struct key must be non-empty".into());
        }
        let id = synthetic_struct_id(&key);
        let sty = Self::try_new(id, size, align_log2, field_offsets, fields)?;
        Ok(Self { synthetic: Some(key), ..sty })
    }

    /// A synthetic struct representing a concrete instantiation of a generic
    /// crate-local struct or a transparent sysroot wrapper (such as
    /// `core::mem::ManuallyDrop<T>`) whose fields may be owned data or 1-level
    /// borrowed references / raw pointers
    /// ([`Ty::is_ptr_or_ref_struct_field_v2`]), keyed by its canonical pre-hash
    /// identity string `key` (via [`synthetic_struct_id`]).
    /// [`Ty::is_supported_v2_local`] admits the struct only when it is purely
    /// owned data or satisfies [`Ty::is_ptr_or_ref_struct_v2`], and
    /// `validate_local_tys_with_exemptions` enforces the Profile v2 no-mix
    /// rule across its fields.
    pub fn try_new_synthetic_ptr_or_ref(
        key: String,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if key.is_empty() {
            return Err("synthetic struct key must be non-empty".into());
        }
        let id = synthetic_struct_id(&key);
        let sty = Self::try_new_ptr_or_ref(id, size, align_log2, field_offsets, fields)?;
        Ok(Self { synthetic: Some(key), ..sty })
    }

    /// A tuple lowered to a struct: `fields` in source order (so `.k`
    /// projections and drop order are unchanged) at `rustc`'s field offsets,
    /// keyed by [`tuple_struct_key`], which depends only on the layout and
    /// the translated field types as capture serializes them. Such a struct
    /// is synthetic, so the crate-local struct collision check skips it
    /// ([`Ty::collect_struct_ids`]) and [`check_synthetic_struct_ids`] checks
    /// it instead.
    pub fn try_new_tuple(
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        let key = tuple_struct_key(size, align_log2, &field_offsets, &fields)?;
        if fields.iter().all(Ty::is_owned_data) {
            Self::try_new_synthetic(key, size, align_log2, field_offsets, fields)
        } else if fields.iter().all(Ty::is_ref_enum_field_v2) && fields.iter().any(Ty::has_ref_v2) {
            Self::try_new_synthetic_ptr_or_ref(key, size, align_log2, field_offsets, fields)
        } else {
            Err("tuple lowered to struct must have all owned-data fields or all read-only \
                 shared-ref fields"
                .into())
        }
    }

    /// Mark this synthetic struct as an instantiation of the generic
    /// crate-local struct definition keyed by `def`.
    pub fn with_instance_def(self, def: u32) -> Result<Self, String> {
        if !self.is_synthetic() || self.instance_def.is_some() {
            return Err("only a synthetic struct can instantiate a generic definition".into());
        }
        Ok(Self { instance_def: Some(def), ..self })
    }

    /// Whether this is a synthetic (non-local) struct (such as a tuple or
    /// monomorphized sysroot struct lowered to `MirTy.struct_`).
    pub fn is_synthetic(&self) -> bool {
        self.synthetic.is_some()
    }

    pub fn synthetic_key(&self) -> Option<&str> {
        self.synthetic.as_deref()
    }

    pub fn layout(&self) -> &StructLayout {
        &self.layout
    }

    pub fn fields(&self) -> &[Ty] {
        &self.fields
    }

    /// Whether this struct is a single-field transparent wrapper around
    /// `inner` (one field at byte offset `0` whose modeled size and alignment
    /// equal the struct's), matching
    /// `Trusted.MirSemantics.isTransparentWrapperStructV2`.
    pub fn is_transparent_wrapper_of(&self, inner: &Ty) -> bool {
        let Some((inner_size, inner_align_log2)) = inner.v2_layout() else {
            return false;
        };
        self.layout.field_offsets.as_slice() == [0]
            && matches!(self.fields.as_slice(), [field] if field == inner)
            && self.layout.size == inner_size
            && self.layout.align_log2 == inner_align_log2
    }
}

/// Per-range freeze interval relative to a reborrowed pointee base `[0, size)`,
/// mirroring `Trusted.MirSemantics.MiriFreezeSpan` (`TreeBorrows.lean`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct TbFreezeSpan {
    pub offset: usize,
    pub size: usize,
    pub frozen: bool,
}

/// Per-local Tree Borrows pointee type facts
/// (`Trusted.MirSemantics.MiriTypeFacts`), extracted under
/// `AliasingMode::TreeBorrowsV3` via Miri's `visit_freeze_sensitive` algorithm
/// for `!Freeze` (`UnsafeCell` / `Cell`) pointees.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TbLocalFacts {
    pub is_freeze: bool,
    pub is_unpin: bool,
    pub is_unsafe_unpin: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub freeze_spans: Vec<TbFreezeSpan>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_dyn_trait: bool,
}

impl TbLocalFacts {
    pub fn is_default(&self) -> bool {
        self.is_freeze
            && self.is_unpin
            && self.is_unsafe_unpin
            && self.freeze_spans.is_empty()
            && !self.is_dyn_trait
    }
}

/// Validated pointer-free union type matching `Trusted.MirAst.MirTy.union_`.
///
/// Private fields enforce the layout invariants mirrored in
/// `Trusted.MirSemantics.layoutOfArrayV2` and `unionFieldSpansOkV2`: at least
/// one field, every field in the pointer-free Profile v2 data fragment
/// ([`Ty::is_supported_v2_data`]), all field offsets `0`, every field's size
/// and alignment within the union's, alignment at most `2^29`, and size a
/// multiple of alignment below `2^61`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UnionTy {
    pub(super) layout: StructLayout,
    #[serde(serialize_with = "serialize_ty_slice")]
    pub(super) fields: Vec<Ty>,
    #[serde(skip)]
    pub(super) synthetic: Option<String>,
    #[serde(skip)]
    pub(super) instance_def: Option<u32>,
}

impl UnionTy {
    pub fn try_new(id: u32, size: usize, align_log2: u32, fields: Vec<Ty>) -> Result<Self, String> {
        if fields.is_empty() {
            return Err("zero-field union is unsupported".into());
        }
        let size_u64 = u64::try_from(size).map_err(|_| "union size overflows u64")?;
        if size_u64 >= (1u64 << 61) {
            return Err(format!("union size {size} is not below 2^61"));
        }
        if align_log2 > 29 {
            return Err(format!("union alignment 2^{align_log2} exceeds Align::MAX (2^29)"));
        }
        let Some(align) = 1u64.checked_shl(align_log2).filter(|a| *a < (1u64 << 61)) else {
            return Err(format!("union alignment 2^{align_log2} is unsupported"));
        };
        if !size_u64.is_multiple_of(align) {
            return Err(format!("union size {size} is not a multiple of its alignment {align}"));
        }
        for (idx, field) in fields.iter().enumerate() {
            if !field.is_supported_v2_data() {
                return Err(format!(
                    "union field {idx} of type {field:?} is outside the Profile v2 data fragment"
                ));
            }
            let Some((field_size, field_align_log2)) = field.v2_layout() else {
                return Err(format!("union field {idx} of type {field:?} lacks layout"));
            };
            if field_align_log2 > align_log2 {
                return Err(format!("union field {idx} alignment exceeds the union alignment"));
            }
            if field_size > size {
                return Err(format!(
                    "union field {idx} (size {field_size}) exceeds the union size {size}"
                ));
            }
        }
        Ok(Self {
            layout: StructLayout { id, size, align_log2, field_offsets: vec![0; fields.len()] },
            fields,
            synthetic: None,
            instance_def: None,
        })
    }

    pub fn try_new_synthetic(
        key: String,
        size: usize,
        align_log2: u32,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if key.is_empty() {
            return Err("synthetic union key must be non-empty".into());
        }
        let id = synthetic_struct_id(&key);
        let uty = Self::try_new(id, size, align_log2, fields)?;
        Ok(Self { synthetic: Some(key), ..uty })
    }

    pub fn with_instance_def(self, def: u32) -> Result<Self, String> {
        if !self.is_synthetic() || self.instance_def.is_some() {
            return Err("only a synthetic union can instantiate a generic definition".into());
        }
        Ok(Self { instance_def: Some(def), ..self })
    }

    pub fn layout(&self) -> &StructLayout {
        &self.layout
    }

    pub fn fields(&self) -> &[Ty] {
        &self.fields
    }

    pub fn is_synthetic(&self) -> bool {
        self.synthetic.is_some()
    }
}

/// Refuse a key shared by two different synthetic unions (generic crate-local
/// union instantiations), or by a synthetic union and any reserved local
/// definition or synthetic struct id.
pub fn check_synthetic_union_ids<'a>(
    synthetics: impl IntoIterator<Item = &'a UnionTy>,
    reserved: &BTreeSet<u32>,
) -> Result<(), String> {
    let mut seen: BTreeMap<u32, &UnionTy> = BTreeMap::new();
    for uty in synthetics {
        let id = uty.layout().id();
        if !uty.is_synthetic() {
            return Err(format!("non-synthetic union passed to synthetic identity check: id {id}"));
        }
        if reserved.contains(&id) {
            return Err(format!(
                "synthetic union identity collision: a synthetic union and another definition \
                 share id {id}"
            ));
        }
        match seen.get(&id) {
            Some(prev) if *prev != uty => {
                return Err(format!(
                    "synthetic union identity collision: two synthetic union types share id {id}"
                ));
            }
            _ => {
                seen.insert(id, uty);
            }
        }
    }
    Ok(())
}

/// Derive a 32-bit layout id from a canonical pre-hash key string.
pub fn synthetic_struct_id(key: &str) -> u32 {
    let digest = Sha256::digest(key);
    u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]])
}

/// Canonical pre-hash key for a tuple lowered to a struct: the JSON encoding
/// of the layout and translated field types as capture serializes them
/// (including fields the Lean term omits, such as an enum's `local` flag),
/// with the `anneal:tuple:v1:` prefix, so the same tuple type always gets the
/// same key and two tuples share a key only if their encodings are equal (or
/// the truncated digests collide, which [`check_synthetic_struct_ids`]
/// refuses).
pub(super) fn tuple_struct_key(
    size: usize,
    align_log2: u32,
    field_offsets: &[usize],
    fields: &[Ty],
) -> Result<String, String> {
    let encoded = serde_json::to_string(&(size, align_log2, field_offsets, fields))
        .map_err(|err| format!("cannot encode tuple layout: {err}"))?;
    Ok(format!("anneal:tuple:v1:{encoded}"))
}

/// Refuse a key shared by two different synthetic structs (whether tuples or
/// monomorphized sysroot structs), or by a synthetic struct and a crate-local
/// struct or enum definition, so every struct key that enters the program still
/// names one type.
pub fn check_synthetic_struct_ids<'a>(
    synthetics: impl IntoIterator<Item = &'a StructTy>,
    local_struct_ids: &BTreeSet<u32>,
    local_enum_ids: &BTreeSet<u32>,
) -> Result<(), String> {
    let mut seen: BTreeMap<u32, &StructTy> = BTreeMap::new();
    for sty in synthetics {
        let id = sty.layout().id();
        if !sty.is_synthetic() {
            return Err(format!(
                "non-synthetic struct passed to synthetic identity check: id {id}"
            ));
        }
        if local_struct_ids.contains(&id) || local_enum_ids.contains(&id) {
            return Err(format!(
                "synthetic struct identity collision: a synthetic struct and a local definition \
                 share id {id}"
            ));
        }
        match seen.get(&id) {
            Some(prev) if *prev != sty => {
                return Err(format!(
                    "synthetic struct identity collision: two synthetic struct types share id {id}"
                ));
            }
            _ => {
                seen.insert(id, sty);
            }
        }
    }
    Ok(())
}

/// An enum type whose `id` is not a crate-local nominal definition key:
/// either a generic crate-local fieldless enum instantiation
/// ([`EnumTy::with_instance_key`]) or a generic/sysroot payload enum
/// ([`AdtEnumTy`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeyedEnum {
    Fieldless(EnumTy),
    Payload(AdtEnumTy),
}

impl KeyedEnum {
    pub fn id(&self) -> u32 {
        match self {
            Self::Fieldless(ety) => ety.id(),
            Self::Payload(aty) => aty.layout().id(),
        }
    }

    fn is_instance(&self) -> bool {
        match self {
            Self::Fieldless(ety) => ety.instance.is_some(),
            Self::Payload(aty) => aty.instance.is_some(),
        }
    }
}

/// Refuse an id of a generic crate-local enum instantiation (fieldless or
/// payload) that is `reserved` (a crate-local struct or enum definition key,
/// or a synthetic struct id) or that another, different enum in `keyed` shares
/// (the instantiations and sysroot payload enums that
/// [`Ty::collect_keyed_enums`] gathers), so every instantiation id that enters
/// the program names one type.
pub fn check_enum_instance_ids<'a>(
    keyed: impl IntoIterator<Item = &'a KeyedEnum>,
    reserved: &BTreeSet<u32>,
) -> Result<(), String> {
    let mut seen: BTreeMap<u32, &KeyedEnum> = BTreeMap::new();
    for aty in keyed {
        let id = aty.id();
        let prev = seen.insert(id, aty);
        if !aty.is_instance() && prev.is_none_or(|p| !p.is_instance()) {
            continue;
        }
        if reserved.contains(&id) || prev.is_some_and(|p| p != aty) {
            return Err(format!(
                "enum instantiation identity collision: id {id} names another type"
            ));
        }
    }
    Ok(())
}

/// Tag encoding of a payload enum, matching `Trusted.MirAst.AdtTagEncoding`
/// and `rustc_abi::TagEncoding` (plus `Variants::Empty` as `Empty` and
/// `Variants::Single` as `Single`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1964-L2000
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AdtTagEncoding {
    Empty,
    Single,
    Direct,
    Niche {
        untagged: u32,
        first: u32,
        last: u32,
        #[serde(serialize_with = "serialize_u128_decimal")]
        start: u128,
    },
}

/// Validated layout of a payload enum, matching `Trusted.MirAst.AdtEnumLayout`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AdtEnumLayout {
    id: u32,
    size: usize,
    align_log2: u32,
    discr: IntTy,
    #[serde(serialize_with = "serialize_u128_slice_decimal")]
    discriminants: Vec<u128>,
    tag_offset: usize,
    tag: IntTy,
    #[serde(serialize_with = "serialize_u128_decimal")]
    tag_valid_start: u128,
    #[serde(serialize_with = "serialize_u128_decimal")]
    tag_valid_end: u128,
    pub(super) encoding: AdtTagEncoding,
}

impl AdtEnumLayout {
    pub fn id(&self) -> u32 {
        self.id
    }
    pub fn size(&self) -> usize {
        self.size
    }
    pub fn align_log2(&self) -> u32 {
        self.align_log2
    }
    pub fn discr(&self) -> IntTy {
        self.discr
    }
    pub fn discriminants(&self) -> &[u128] {
        &self.discriminants
    }
    pub fn tag_offset(&self) -> usize {
        self.tag_offset
    }
    pub fn tag(&self) -> IntTy {
        self.tag
    }
    pub fn tag_valid_range(&self) -> (u128, u128) {
        (self.tag_valid_start, self.tag_valid_end)
    }
    pub fn encoding(&self) -> AdtTagEncoding {
        self.encoding
    }

    /// The tag's byte span `(offset, size)`, empty for `Empty` and `Single`
    /// (`Trusted.MirSemantics.adtTagSpanV2`).
    pub(super) fn tag_span(&self) -> (usize, usize) {
        match self.encoding {
            AdtTagEncoding::Empty | AdtTagEncoding::Single => (self.tag_offset, 0),
            _ => (self.tag_offset, self.tag.width.bits() as usize / 8),
        }
    }

    /// Whether variant `i` writes a tag
    /// (`Trusted.MirSemantics.adtVariantTaggedV2`).
    pub(super) fn variant_tagged(&self, i: usize) -> bool {
        match self.encoding {
            AdtTagEncoding::Empty | AdtTagEncoding::Single => false,
            AdtTagEncoding::Direct => true,
            AdtTagEncoding::Niche { untagged, .. } => i != untagged as usize,
        }
    }
}

/// Validated payload enum matching `Trusted.MirAst.MirTy.adtEnum`.
///
/// Private fields guarantee that every `AdtEnumTy` passes
/// [`AdtEnumTy::try_new`], which mirrors `Trusted.MirSemantics.adtEnumHeadWfV2`
/// and `adtVariantsWfV2`: one discriminant per variant; for `Direct`, every
/// discriminant round-trips through the tag; for `Niche`, the discriminants
/// are the variant indices and the niche parameters fit the tag; each variant
/// is a [`Ty::Struct`] with the enum's size and alignment whose fields (already
/// checked by [`StructTy::try_new`]) do not overlap the tag when the variant is
/// tagged.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AdtEnumTy {
    pub(super) layout: AdtEnumLayout,
    /// Whether this is a crate-local enum, whose `id` is a nominal key checked
    /// for collisions ([`Ty::collect_enum_ids`]); `false` for a sysroot
    /// `Result`/`Option` instantiation.
    pub(super) local: bool,
    #[serde(serialize_with = "serialize_ty_slice")]
    pub(super) variants: Vec<Ty>,
    /// For an instantiation of a generic crate-local enum
    /// ([`AdtEnumTy::with_instance_key`]), its canonical pre-hash key and
    /// the key of its definition; `None` otherwise. Its own id names no
    /// definition, so [`Ty::collect_enum_ids`] records the definition key
    /// instead (catching definitions that share a printed path) and
    /// [`check_enum_instance_ids`] checks the id. The model sees an ordinary
    /// `.adtEnum` either way.
    #[serde(skip)]
    pub(super) instance: Option<(String, u32)>,
}

impl AdtEnumTy {
    #[allow(clippy::too_many_arguments)]
    pub fn try_new(
        id: u32,
        local: bool,
        size: usize,
        align_log2: u32,
        discr: IntTy,
        discriminants: Vec<u128>,
        tag_offset: usize,
        tag: IntTy,
        tag_valid_range: (u128, u128),
        encoding: AdtTagEncoding,
        variants: Vec<Ty>,
    ) -> Result<Self, String> {
        let n = variants.len();
        if (n == 0 && encoding != AdtTagEncoding::Empty) || discriminants.len() != n {
            return Err(format!(
                "payload enum has {n} variants and {} discriminants",
                discriminants.len()
            ));
        }
        if discriminants.iter().any(|&d| d > discr.width.mask()) {
            return Err("payload enum discriminant exceeds its discriminant width".into());
        }
        let unique: BTreeSet<u128> = discriminants.iter().copied().collect();
        if unique.len() != n {
            return Err("duplicate payload enum discriminants are unsupported".into());
        }
        let size_u64 = u64::try_from(size).map_err(|_| "payload enum size overflows u64")?;
        if size_u64 >= (1u64 << 61) {
            return Err(format!("payload enum size {size} is not below 2^61"));
        }
        let Some(align) = (align_log2 <= 29).then(|| 1u64 << align_log2) else {
            return Err(format!("payload enum alignment 2^{align_log2} is unsupported"));
        };
        if !size_u64.is_multiple_of(align) {
            return Err(format!("payload enum size {size} is not a multiple of {align}"));
        }
        let tag_mask = tag.width.mask();
        let tag_bytes = tag.width.bits() as usize / 8;
        let tag_fits = tag_offset.checked_add(tag_bytes).is_some_and(|end| end <= size)
            && tag_valid_range.0 <= tag_mask
            && tag_valid_range.1 <= tag_mask;
        match encoding {
            // `Variants::Empty` (or a single-variant uninhabited enum): no
            // variant is inhabited (checked below).
            AdtTagEncoding::Empty => {}
            // `Variants::Single { index }` names its one inhabited variant
            // in `tag_valid_range` (`Trusted.MirSemantics.adtEnumHeadWfV2`);
            // every other variant must be uninhabited (checked below).
            AdtTagEncoding::Single => {
                if tag_valid_range.0 != tag_valid_range.1 || tag_valid_range.0 >= n as u128 {
                    return Err("an untagged payload enum must name one inhabited variant".into());
                }
            }
            AdtTagEncoding::Direct => {
                if !tag_fits {
                    return Err("payload enum tag does not fit the enum".into());
                }
                for &d in &discriminants {
                    if tag_bits_to_discr_bits(tag, discr.width, d & tag_mask) != d {
                        return Err("payload enum discriminant does not round-trip through \
                                    its tag"
                            .into());
                    }
                }
            }
            AdtTagEncoding::Niche { untagged, first, last, start } => {
                let (u, f, l) = (untagged as usize, first as usize, last as usize);
                if !tag_fits
                    || u >= n
                    || f > l
                    || l >= n
                    || start > tag_mask
                    || u128::from(last - first) > tag_mask
                {
                    return Err("payload enum niche does not fit its tag or variants".into());
                }
                if discriminants.iter().enumerate().any(|(i, &d)| d != i as u128) {
                    return Err("niche-encoded enum discriminants must be variant indices".into());
                }
            }
        }
        let layout = AdtEnumLayout {
            id,
            size,
            align_log2,
            discr,
            discriminants,
            tag_offset,
            tag,
            tag_valid_start: tag_valid_range.0,
            tag_valid_end: tag_valid_range.1,
            encoding,
        };
        let (tag_off, tag_len) = layout.tag_span();
        for (i, variant) in variants.iter().enumerate() {
            let Ty::Struct(sty) = variant else {
                return Err(format!("payload enum variant {i} is not a struct payload"));
            };
            if sty.layout().size() != size || sty.layout().align_log2() != align_log2 {
                return Err(format!(
                    "payload enum variant {i} payload layout differs from the enum"
                ));
            }
            let variant_inhabited = sty.fields().iter().all(Ty::is_inhabited_v2);
            if !variant_inhabited {
                // `Trusted.MirSemantics.adtVariantWfV2`: an uninhabited variant
                // cannot be `Single`'s selected variant or `Niche`'s untagged
                // variant, and its unlaid-out fields (`FieldsShape::Union`)
                // need not be disjoint from the tag.
                if encoding == AdtTagEncoding::Single && i as u128 == tag_valid_range.0 {
                    return Err(format!(
                        "payload enum variant {i} is uninhabited but is the untagged variant"
                    ));
                }
                if matches!(encoding, AdtTagEncoding::Niche { untagged, .. } if i == untagged as usize)
                {
                    return Err(format!(
                        "payload enum variant {i} is uninhabited but is the untagged niche variant"
                    ));
                }
            } else {
                if encoding == AdtTagEncoding::Empty {
                    return Err(format!(
                        "empty-encoded payload enum variant {i} must be uninhabited"
                    ));
                }
                // `Trusted.MirSemantics.adtSingleOtherVariantV2`: an untagged
                // enum's other variants must be uninhabited.
                if encoding == AdtTagEncoding::Single && i as u128 != tag_valid_range.0 {
                    return Err(format!(
                        "payload enum variant {i} is inhabited but not the untagged variant"
                    ));
                }
                if layout.variant_tagged(i) && tag_len != 0 {
                    for (field, &off) in sty.fields().iter().zip(sty.layout().field_offsets()) {
                        let Some((fsize, _)) = field.v2_layout() else {
                            return Err(format!("payload enum variant {i} field lacks layout"));
                        };
                        if fsize != 0 && off < tag_off + tag_len && tag_off < off + fsize {
                            return Err(format!("payload enum variant {i} field overlaps the tag"));
                        }
                    }
                }
            }
        }
        Ok(Self { layout, local, variants, instance: None })
    }

    /// Mark this crate-local enum as the instantiation keyed by `key` of the
    /// definition keyed by `def`. The digest of `key` ([`synthetic_struct_id`])
    /// must be its id, so the emitted id always derives from the whole
    /// instantiation key.
    pub fn with_instance_key(self, key: String, def: u32) -> Result<Self, String> {
        if !self.local || self.instance.is_some() || synthetic_struct_id(&key) != self.layout.id {
            return Err(format!("enum instantiation id does not derive from its key `{key}`"));
        }
        Ok(Self { instance: Some((key, def)), ..self })
    }

    pub fn layout(&self) -> &AdtEnumLayout {
        &self.layout
    }

    pub fn is_local(&self) -> bool {
        self.local
    }

    pub fn is_instance(&self) -> bool {
        self.instance.is_some()
    }

    pub fn variants(&self) -> &[Ty] {
        &self.variants
    }

    /// The payload struct of variant `i`.
    pub fn variant(&self, i: usize) -> Option<&StructTy> {
        match self.variants.get(i)? {
            Ty::Struct(sty) => Some(sty),
            _ => None,
        }
    }
}

/// Whether `bits` is a Unicode scalar value (`0x0000..=0xD7FF` or
/// `0xE000..=0x10FFFF`), matching the Rust Reference ("A value of type `char`
/// is represented as a 32-bit unsigned word in the 0x0000 to 0xD7FF or 0xE000
/// to 0x10FFFF range. It is immediate [undefined behavior] to create a `char`
/// that falls outside this range.") and `Scalar::to_char`.
/// https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/types/char.md?plain=1#L17-L21
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/value.rs#L353-L359
pub const fn is_unicode_scalar(bits: u128) -> bool {
    bits <= 0x10_FFFF && !(0xD800 <= bits && bits <= 0xDFFF)
}

/// Mutability qualifier matching `Trusted.MirAst.Mutability`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Mutability {
    Shared,
    Mut,
}

impl Mutability {
    pub const fn lean_name(self) -> &'static str {
        match self {
            Self::Shared => "shared",
            Self::Mut => "mut",
        }
    }
}

/// Size of the model's `Vec<T>` handle (`Trusted.MirSemantics.layoutOfTyV2`).
pub const VEC_SIZE: usize = 24;
/// Alignment (log2) of the model's `Vec<T>` handle.
pub const VEC_ALIGN_LOG2: u32 = 3;
/// Byte offset of a `Vec` handle's capacity word
/// (`Trusted.MirSemantics.vecCapOffsetV2`).
pub const VEC_CAP_OFFSET: u64 = 0;
/// Byte offset of a `Vec` handle's buffer pointer word
/// (`Trusted.MirSemantics.vecPtrOffsetV2`).
pub const VEC_PTR_OFFSET: u64 = 8;
/// Byte offset of a `Vec` handle's length word
/// (`Trusted.MirSemantics.vecLenOffsetV2`).
pub const VEC_LEN_OFFSET: u64 = 16;

/// Check `rustc`'s layout of a `Vec<T>` against the model's handle: size,
/// alignment, and the offsets of the capacity, buffer pointer, and length
/// words (`Trusted.MirSemantics.encodeVecHandleV2`), each of which must be
/// one 8-byte word (`word_sizes`, in the order capacity, pointer, length).
/// Rust leaves the field order unspecified, so a compiler that reorders them
/// is refused here rather than modeled with the wrong order.
pub fn check_vec_layout(
    size: u64,
    align_log2: u32,
    cap: u64,
    ptr: u64,
    len: u64,
    word_sizes: [u64; 3],
) -> Result<(), String> {
    let expected =
        (VEC_SIZE as u64, VEC_ALIGN_LOG2, VEC_CAP_OFFSET, VEC_PTR_OFFSET, VEC_LEN_OFFSET);
    if (size, align_log2, cap, ptr, len) != expected || word_sizes != [8; 3] {
        return Err(format!(
            "rustc's Vec layout (size {size}, align 2^{align_log2}, cap@{cap}, ptr@{ptr}, \
             len@{len}, word sizes {word_sizes:?}) disagrees with the model's {expected:?}"
        ));
    }
    Ok(())
}

/// `rustc`'s niche value for `Option<Vec<T>>::None` in `RawVecInner.cap`
/// (`UsizeNoHighBit`, valid range `0..=isize::MAX`; `Niche::reserve` assigns
/// `u64::MAX = 2^64 - 1`, matching `Trusted.MirSemantics.vecNoneNicheV2`).
pub const VEC_NONE_NICHE: u128 = u64::MAX as u128;

/// Kind of owned heap handle whose `Option<H>` uses a niche layout in Profile
/// v2 (`Trusted.MirSemantics.{Layout,Bytes,Step}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionHandleNicheKind {
    /// `Option<Box<T>>` or `Option<Box<[T]>>`: null pointer niche
    /// (`niche_start == 0`) at byte offset `0`.
    Box,
    /// `Option<Vec<T>>`: `RawVecInner.cap : UsizeNoHighBit` niche
    /// (`niche_start == VEC_NONE_NICHE`) at `VEC_CAP_OFFSET` (`0`).
    Vec,
}

/// Cross-check `rustc`'s niche-encoded `Option<Box<...>>` or `Option<Vec<T>>`
/// layout against the Profile v2 model
/// (`Trusted.MirSemantics.{Layout,Bytes,Step}`): `Some` (`variant 1`) is
/// untagged, `None` (`variant 0`) is the sole niche variant, the niche tag is
/// 8 bytes at byte offset `0` (`VEC_CAP_OFFSET` for `Vec`) with
/// `niche_start == 0` for `Box` and `niche_start == VEC_NONE_NICHE` for `Vec`,
/// and the `Some` payload starts at byte offset `0` (`optionSomeOffsetV2`).
#[allow(clippy::too_many_arguments)]
pub fn check_niche_option_handle_layout(
    kind: OptionHandleNicheKind,
    tag_bytes: u64,
    tag_offset: u64,
    untagged_variant: usize,
    niche_variants: (usize, usize),
    niche_start: u128,
    some_payload_offset: Option<u64>,
) -> Result<(), String> {
    let expected_tag_offset = match kind {
        OptionHandleNicheKind::Box => 0,
        OptionHandleNicheKind::Vec => VEC_CAP_OFFSET,
    };
    if untagged_variant != 1 || niche_variants != (0, 0) {
        return Err(format!(
            "Option<{kind:?}> niche variants (untagged={untagged_variant}, \
             niche={niche_variants:?}) disagree with modeled (None=0 niche, Some=1 untagged)"
        ));
    }
    if tag_bytes != 8 || tag_offset != expected_tag_offset {
        return Err(format!(
            "Option<{kind:?}> niche tag (size={tag_bytes}, offset={tag_offset}) \
             disagrees with modeled (size=8, offset={expected_tag_offset})"
        ));
    }
    let niche_ok = match kind {
        OptionHandleNicheKind::Box => niche_start == 0,
        OptionHandleNicheKind::Vec => niche_start == VEC_NONE_NICHE,
    };
    if !niche_ok {
        return Err(format!(
            "Option<{kind:?}> niche_start ({niche_start:#x}) disagrees with modeled niche range"
        ));
    }
    if some_payload_offset != Some(0) {
        return Err(format!(
            "Option<{kind:?}> Some payload offset ({some_payload_offset:?}) \
             disagrees with modeled offset 0"
        ));
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Ty {
    Bool,
    Char,
    Ordering,
    Unit,
    Never,
    Int(IntTy),
    Enum(EnumTy),
    Struct(StructTy),
    Union(UnionTy),
    OverflowPair(IntTy),
    Tuple {
        #[serde(serialize_with = "serialize_ty_slice")]
        fields: Vec<Ty>,
    },
    Ref {
        mutability: Mutability,
        #[serde(serialize_with = "serialize_boxed_ty")]
        pointee: Box<Ty>,
    },
    RawPtr {
        mutability: Mutability,
        #[serde(serialize_with = "serialize_boxed_ty")]
        pointee: Box<Ty>,
    },
    Slice {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    Str,
    Array {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
        len: usize,
    },
    Vec {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    Box {
        #[serde(serialize_with = "serialize_boxed_ty")]
        pointee: Box<Ty>,
    },
    RangeTo {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    RangeFrom {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    Range {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    Option {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    /// A crate-local, non-generic, self-recursive struct
    /// (`Trusted.MirAst.MirTy.recAdt`): the closed term `μ id. defn`, where
    /// `defn` is the struct's own [`Self::Struct`] (with
    /// [`StructLayout::id`] `id`) and each recursive occurrence of the struct
    /// in it is [`Self::RecSelf`] `id`, directly under a `Box` or `Vec`.
    RecAdt {
        id: u32,
        #[serde(serialize_with = "serialize_boxed_ty")]
        defn: Box<Ty>,
    },
    /// The recursive occurrence of the enclosing [`Self::RecAdt`] with the
    /// same `id` (`Trusted.MirAst.MirTy.recSelf`).
    RecSelf {
        id: u32,
    },
    /// `core::num::NonZero<T>` (`Trusted.MirAst.MirTy.nonZero`).
    NonZero(IntTy),
    /// `f32` or `f64` (`Trusted.MirAst.MirTy.float`): an opaque fixed-size
    /// scalar whose value is its raw bit pattern. Only moves, copies, memory
    /// accesses, and constants are admitted for it; float arithmetic,
    /// comparisons, and casts stay refused.
    Float { width: FloatWidth },
    /// Fixed-width packed `#[repr(simd)]` vector (`Trusted.MirAst.MirTy.simd`)
    /// with zero trailing padding (`size = lanes * elem.byte_size()`,
    /// `align = 2^align_log2`), covering `core::arch` vector types (`__m128*`,
    /// `__m256*`, `__m512*`) and `core::simd::Simd<T, N>`.
    Simd {
        elem: SimdElemTy,
        lanes: usize,
        align_log2: u32,
    },
    /// `core::fmt::Formatter<'_>` (`Trusted.MirAst.MirTy.fmtFormatter`): an
    /// opaque layout-less sysroot formatting buffer admitted strictly behind
    /// `&mut` (`&mut Formatter<'_>`). Owned `Formatter`, `&Formatter`, raw
    /// pointers to `Formatter`, and fields/arrays/slices/options of
    /// `Formatter` stay refused.
    FmtFormatter,
    /// Zero-sized function item type (`Trusted.MirAst.MirTy.fnDef`): a nominal
    /// 1-aligned ZST keyed by its canonical instantiated definition path.
    FnDef { id: u32 },
    /// Non-null 64-bit function pointer type (`Trusted.MirAst.MirTy.fnPtr`):
    /// an opaque non-zero 64-bit scalar keyed by its canonical signature,
    /// safety, ABI, and variadic flag. Indirect calls and function-pointer
    /// coercions stay refused.
    FnPtr { id: u32 },
    /// A payload enum (`Trusted.MirAst.MirTy.adtEnum`): a crate-local
    /// non-generic enum with a variant that has fields, `Result<T, E>`, or an
    /// `Option<T>` whose payload has no [`Self::Option`] layout.
    AdtEnum(Box<AdtEnumTy>),
    /// An existential trait object type (`Trusted.MirAst.MirTy.dynTrait`).
    DynTrait { trait_id: u32 },
    /// Symbolic vtable metadata pointer (`Trusted.MirAst.MirTy.dynMetadata`).
    DynMetadata { trait_id: u32 },
    /// `core::cell::UnsafeCell<T>` under `--concurrent`
    /// (`Trusted.MirAst.MirTy.unsafeCell`).
    UnsafeCell {
        #[serde(serialize_with = "serialize_boxed_ty")]
        inner: Box<Ty>,
    },
    /// `core::sync::atomic::Atomic<T>` under `--concurrent`
    /// (`Trusted.MirAst.MirTy.atomic`).
    Atomic {
        #[serde(serialize_with = "serialize_boxed_ty")]
        inner: Box<Ty>,
    },
}

impl Ty {
    /// Whether `rustc`'s `WithRetag::Yes` (`pub enum WithRetag { Yes, No }`,
    /// where `Rvalue::Use` "yields the operand unchanged, except for a
    /// potential retag") is an operational no-op for values of this type.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L497-L511
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1365
    ///
    /// In Miri (`Miri/Interpreter/Rvalue.lean` and `ValidityVisitor.lean`),
    /// `WithRetag::Yes` sets `RetagMode::Default` during `copyOp`, which calls
    /// `retagSafePointer` only inside `ValidityVisitor::checkSafe` on safe
    /// pointers (`&T`, `&mut T`, `Box<T>`). For reference-free scalar, `char`,
    /// `Ordering`, unit, never, fieldless-enum, raw-pointer, range, and `(int,
    /// bool)` overflow-pair types, `WithRetag::Yes` and `WithRetag::No` have
    /// identical semantics. Any reference-bearing type returns `false` so
    /// capture never erases active retags (`Rvalue::UseRetag` instead).
    pub fn is_retag_noop(&self) -> bool {
        match self {
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::FmtFormatter
            | Self::Vec { .. }
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. } => true,
            Self::Option { elem } => elem.is_retag_noop(),
            Self::UnsafeCell { inner } => inner.is_retag_noop(),
            Self::Atomic { .. } => true,
            Self::Ref { .. } | Self::Box { .. } => false,
            // A recursive struct owns a `Box` or `Vec` of itself; `RecSelf`
            // only occurs under one.
            Self::RecAdt { .. } | Self::RecSelf { .. } => false,
            Self::Array { elem, .. } => elem.is_retag_noop(),
            Self::Tuple { fields } => fields.iter().all(Self::is_retag_noop),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_retag_noop),
            Self::Union(uty) => uty.fields().iter().all(Self::is_retag_noop),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_retag_noop),
        }
    }

    /// Whether values of this type are always statically `Sized`.
    ///
    /// In `rustc_const_eval`'s `eval_statement` (`"PlaceMention(place) => {
    /// let _ = self.eval_place(**place)?; }"`) and `local_to_place` (`"let
    /// layout = self.layout_of_local(frame, local, None)?; let place = if
    /// layout.is_sized() { Place::Local { local, offset: None, locals_addr:
    /// frame.locals_addr() } } else { match frame.locals[local].access()? {
    /// Operand::Immediate(_) => bug!(), Operand::Indirect(mplace) =>
    /// Place::Ptr(*mplace), } };"`, where `layout_of_local` indexes
    /// `&frame.locals[local]` without calling `.access()`), and in
    /// `lean-miri`'s `Miri.Interpreter.localToPlace`, evaluating an unprojected
    /// `PlaceMention` of a `Sized` local returns `Place::Local` without reading
    /// memory or checking liveness (an exact operational no-op), whereas an
    /// unsized local accesses its local operand and checks liveness. Unsized
    /// [`Ty`] variants ([`Self::Slice`] and [`Self::Str`]) return `false` so
    /// capture fails closed rather than rendering `Statement::PlaceMention` as
    /// `StatementKind.nop`.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/step.rs#L117-L119
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/place.rs#L519-L536
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/stack.rs#L610-L631
    pub fn is_sized(&self) -> bool {
        match self {
            Self::Slice { .. } | Self::Str | Self::DynTrait { .. } | Self::FmtFormatter => false,
            Self::Array { elem, .. } => elem.is_sized(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.is_sized(),
            Self::Tuple { fields } => fields.iter().all(Self::is_sized),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_sized),
            Self::Union(uty) => uty.fields().iter().all(Self::is_sized),
            Self::RecAdt { .. } | Self::RecSelf { .. } | Self::AdtEnum(_) => true,
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::DynMetadata { .. }
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::Option { .. } => true,
        }
    }

    /// Whether this type belongs to the Profile v1 scalar/unit/enum/pair
    /// fragment.
    pub fn is_supported_scalar_or_unit(&self) -> bool {
        matches!(
            self,
            Self::Bool
                | Self::Int(_)
                | Self::Char
                | Self::Ordering
                | Self::Unit
                | Self::Never
                | Self::Enum(_)
                | Self::OverflowPair(_)
        )
    }

    /// Whether this type is an admitted atomic element type (`bool`, primitive
    /// integer, or raw pointer to a sized-no-ref or Profile v2 data pointee;
    /// matching `Trusted.MirSemantics.isAtomicElemTyV2`).
    pub fn is_atomic_elem_v2(&self) -> bool {
        match self {
            Self::Bool | Self::Int(_) => true,
            Self::RawPtr { pointee, .. } => {
                pointee.is_sized_no_ref() || pointee.is_supported_v2_data()
            }
            _ => false,
        }
    }

    /// Whether this type is a provenance-free atomic scalar element (`bool` or
    /// primitive integer; matching
    /// `Trusted.MirSemantics.isAtomicDataElemTyV2`).
    pub fn is_atomic_data_elem_v2(&self) -> bool {
        matches!(self, Self::Bool | Self::Int(_))
    }

    /// Whether this type matches the `core::sync::atomic::Ordering` fieldless
    /// enum (`discriminants == [0, 1, 2, 3, 4]`, mirroring
    /// `Trusted.MirSemantics.decodeAtomicOrdV2`).
    pub fn is_atomic_ordering_enum(&self) -> bool {
        matches!(self, Self::Enum(ety) if ety.discriminants() == [0, 1, 2, 3, 4])
    }

    /// Whether this type belongs to the Profile v2 fixed-size data fragment
    /// (`Trusted.MirSemantics.isSupportedV2DataTy`): scalars, units, C-like
    /// and payload enums (`AdtEnum`), fixed arrays `[T; N]`, and admitted
    /// crate-local structs, all without embedded refs, ptrs, or overflow pairs.
    pub fn is_supported_v2_data(&self) -> bool {
        match self {
            Self::Array { elem, .. } => elem.is_supported_v2_data(),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_supported_v2_data),
            Self::UnsafeCell { inner } => inner.is_supported_v2_data(),
            Self::Atomic { inner } => inner.is_atomic_data_elem_v2(),
            Self::OverflowPair(_) => false,
            Self::Union(uty) => {
                !uty.fields().is_empty() && uty.fields().iter().all(Self::is_supported_v2_data)
            }
            Self::NonZero(_) | Self::Float { .. } | Self::FnDef { .. } | Self::FnPtr { .. } => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_supported_v2_data),
            _ => self.is_supported_scalar_or_unit(),
        }
    }

    /// Whether this type belongs to the Profile v2 structural `PartialEq`
    /// fragment (`Trusted.MirSemantics.isArrayEqElemSupported`): primitives,
    /// `Ordering`, `()`, and nested fixed-size arrays thereof, excluding enums
    /// and structs whose `PartialEq` impl may be non-structural.
    pub fn is_array_eq_elem_supported(&self) -> bool {
        match self {
            Self::Bool
            | Self::Int(_)
            | Self::Float { .. }
            | Self::Char
            | Self::Ordering
            | Self::Unit => true,
            Self::Array { elem, .. } => elem.is_array_eq_elem_supported(),
            Self::Never
            | Self::Enum(_)
            | Self::Struct(_)
            | Self::Union(_)
            | Self::NonZero(_)
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::OverflowPair(_)
            | Self::Tuple { .. }
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::FmtFormatter
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::Option { .. }
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::RecAdt { .. }
            | Self::RecSelf { .. }
            | Self::AdtEnum(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::UnsafeCell { .. }
            | Self::Atomic { .. } => false,
        }
    }

    pub fn is_structural_array_eq_elem(&self) -> bool {
        match self {
            Self::Bool
            | Self::Int(_)
            | Self::Float { .. }
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Enum(_) => true,
            Self::Array { elem, .. } => elem.is_structural_array_eq_elem(),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_structural_array_eq_elem),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_structural_array_eq_elem),
            _ => false,
        }
    }

    /// Layout `(size_bytes, align_log2)` matching
    /// `Trusted.MirSemantics.layoutOfTyV2`.
    pub fn v2_layout(&self) -> Option<(usize, u32)> {
        match self {
            Self::Bool | Self::Ordering => Some((1, 0)),
            Self::Int(ity) | Self::NonZero(ity) => Some(match ity.width {
                IntWidth::I8 => (1, 0),
                IntWidth::I16 => (2, 1),
                IntWidth::I32 => (4, 2),
                IntWidth::I64 | IntWidth::Isize => (8, 3),
                IntWidth::I128 => (16, 4),
            }),
            Self::Float { width } => {
                Self::Int(IntTy { width: width.bits_width(), signed: false }).v2_layout()
            }
            Self::FnDef { .. } => Some((0, 0)),
            Self::FnPtr { .. } => Some((8, 3)),
            Self::Simd { elem, lanes, align_log2 } => {
                if simd_admitted(*elem, *lanes, *align_log2) {
                    Some((lanes * elem.byte_size(), *align_log2))
                } else {
                    None
                }
            }
            Self::Char => Some((4, 2)),
            Self::Unit | Self::Never => Some((0, 0)),
            Self::Enum(ety) => match ety.tag_repr() {
                EnumTagRepr::ZeroSized => Some((0, 0)),
                EnumTagRepr::Scalar(tag) => Self::Int(tag).v2_layout(),
            },
            Self::OverflowPair(ity) => {
                let (w_bytes, align_log2) = Self::Int(*ity).v2_layout()?;
                Some((2 * w_bytes, align_log2))
            }
            Self::Array { elem, len } => {
                let (elem_size, align_log2) = elem.v2_layout()?;
                let size = len.checked_mul(elem_size)?;
                Some((size, align_log2))
            }
            Self::Struct(sty) => Some((sty.layout().size(), sty.layout().align_log2())),
            Self::Union(uty) => Some((uty.layout().size(), uty.layout().align_log2())),
            // `AdtEnumTy::try_new` checked `adtEnumHeadWfV2` and
            // `adtVariantsWfV2`.
            Self::AdtEnum(aty) => Some((aty.layout().size(), aty.layout().align_log2())),
            Self::RecAdt { defn, .. } => defn.v2_layout(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.v2_layout(),
            // An inline recursive occurrence would have infinite layout.
            Self::RecSelf { .. } => None,
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } => {
                Some(if matches!(&**pointee, Self::Slice { .. } | Self::Str | Self::DynTrait { .. }) {
                    (16, 3)
                } else {
                    (8, 3)
                })
            }
            Self::DynMetadata { .. } => Some((8, 3)),
            Self::Box { pointee } => Some(
                if matches!(&**pointee, Self::Slice { .. } | Self::Str | Self::DynTrait { .. }) {
                    (16, 3)
                } else {
                    (8, 3)
                },
            ),
            Self::Vec { .. } => Some((VEC_SIZE, VEC_ALIGN_LOG2)),
            Self::RangeTo { elem } | Self::RangeFrom { elem }
                if matches!(
                    &**elem,
                    Self::Int(IntTy { width: IntWidth::Isize, signed: false })
                ) =>
            {
                Some((8, 3))
            }
            Self::Option { elem } => match &**elem {
                // `Option<Box<T>>` and `Option<Vec<T>>` are niche-encoded
                // owned handles; other payloads must be sized, reference-free,
                // and option-payload-supported.
                Self::Box { pointee } => Some(
                    if matches!(&**pointee, Self::Slice { .. } | Self::Str | Self::DynTrait { .. })
                    {
                        (16, 3)
                    } else {
                        (8, 3)
                    },
                ),
                Self::Vec { .. } => Some((24, 3)),
                Self::Bool | Self::Unit => Some((1, 0)),
                inner => {
                    if !inner.is_sized_no_ref() || !inner.is_option_payload_supported_v2() {
                        return None;
                    }
                    let (size, align_log2) = inner.v2_layout()?;
                    let tag_bytes = 1usize.checked_shl(align_log2)?;
                    Some((tag_bytes.checked_add(size)?, align_log2))
                }
            },
            Self::Tuple { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::FmtFormatter
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. } => None,
        }
    }

    /// Whether this type is a sized Profile v2 pointee or slice-element type
    /// containing no nested references or raw pointers and having a fixed,
    /// guaranteed ABI layout (matching
    /// `Trusted.MirSemantics.isSizedNoRefV2Ty`).
    ///
    /// Tuples (`OverflowPair` and `Tuple`) and `Range`/`RangeTo`/`RangeFrom`
    /// are `#[repr(Rust)]` and subject to `rustc_abi`'s `univariant` field
    /// reordering (`compiler/rustc_abi/src/layout.rs:1111` at
    /// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so they remain local-only
    /// (`is_supported_v2_local`) and are refused behind references, pointers,
    /// and slices. `Option<T>` additionally requires
    /// `is_option_payload_supported_v2` so `&Option<Option<u8>>` fails closed.
    /// Structs are admitted as pointees through `is_supported_v2_data`
    /// instead.
    pub fn is_sized_no_ref(&self) -> bool {
        match self {
            Self::Bool
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Enum(_) => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::Option { elem } => {
                elem.is_sized_no_ref() && elem.is_option_payload_supported_v2()
            }
            Self::OverflowPair(_)
            | Self::Tuple { .. }
            | Self::Array { .. }
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::FmtFormatter
            | Self::Struct(_)
            | Self::Union(_)
            | Self::RecAdt { .. }
            | Self::RecSelf { .. }
            | Self::AdtEnum(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::UnsafeCell { .. }
            | Self::Atomic { .. } => false,
        }
    }

    /// Whether `self` is an admitted Profile v2 thin pointee (matching
    /// `Trusted.MirSemantics.isSupportedV2PointeeTy`): the union of
    /// [`Self::is_sized_no_ref`] and [`Self::is_supported_v2_data`].
    pub fn is_supported_v2_pointee(&self) -> bool {
        self.is_sized_no_ref()
            || self.is_supported_v2_data()
            || matches!(self, Self::Atomic { inner } if inner.is_atomic_elem_v2())
    }

    /// Whether `self` is a layout-verified, provenance-free, heap-handle-free
    /// Profile v2 data type admitted for byte-level `CastKind::Transmute`
    /// (matching `Trusted.MirSemantics.isTransmuteDataTyV2`): primitives,
    /// `NonZero`, `f32`/`f64`, `char`, `Ordering`, `()`, `!`, fieldless enums,
    /// addressable `Option` of `bool`/`()`/integers, fixed arrays, structs
    /// (including owned-data tuples lowered to synthetic structs), and payload
    /// enums of plain data. Excludes `OverflowPair`, unlowered `Tuple`,
    /// `Range*`, heap handles (`Box`/`Vec`/`RecAdt`/`RecSelf`), references,
    /// and raw pointers.
    pub fn is_transmute_data_v2(&self) -> bool {
        match self {
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_) => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::Option { elem } => elem.is_sized_no_ref() && elem.is_option_payload_supported_v2(),
            Self::Array { elem, .. } => elem.is_transmute_data_v2(),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_transmute_data_v2),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_transmute_data_v2),
            Self::OverflowPair(_)
            | Self::Tuple { .. }
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::FmtFormatter
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::RecAdt { .. }
            | Self::RecSelf { .. }
            | Self::Union(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::UnsafeCell { .. }
            | Self::Atomic { .. } => false,
        }
    }

    /// Whether `self` uses `rustc` `TagEncoding::Direct` with fixed layout
    /// inside `Option<self>` (scalars and raw pointers; matching
    /// `Trusted.MirSemantics.isNicheFreeOptionPayloadV2`). Tuples,
    /// `OverflowPair`, and `Range*` are refused due to `#[repr(Rust)]`
    /// field reordering and padding-tag optimizations.
    pub fn is_niche_free_option_payload(&self) -> bool {
        matches!(self, Self::Int(_) | Self::RawPtr { .. })
    }

    /// Whether `self` has a modeled `Option<self>` layout in Profile v2
    /// (matching `Trusted.MirSemantics.isOptionPayloadSupportedV2`). Nested
    /// references `&&T` stay excluded from `Option`.
    pub fn is_option_payload_supported_v2(&self) -> bool {
        match self {
            Self::Unit | Self::Bool => true,
            Self::Ref { pointee, .. } => {
                !matches!(&**pointee, Self::Ref { .. } | Self::FmtFormatter)
            }
            _ => self.is_niche_free_option_payload(),
        }
    }

    /// Whether this type is owned Profile v2 data
    /// (`Trusted.MirSemantics.isOwnedDataTyV2`): a data type
    /// ([`Self::is_supported_v2_data`]), a `Vec<T>`, `Box<T>`, or `Box<[T]>`
    /// handle whose element is owned data, a struct whose fields are all
    /// owned data, or an array of owned data. Owned data may be a `Vec`/`Box`
    /// element, a struct field, an array element, a local, or a reference
    /// pointee, but never a raw-pointer pointee unless it is plain data, so
    /// the model's handle encoding is never observable by reinterpreting
    /// bytes.
    /// Whether this type may be a field of a payload enum with reference
    /// fields (`Trusted.MirSemantics.isRefEnumFieldTyV2`): a shared `&T` that
    /// is an admitted 1-level local over a sized pointee that is not a
    /// reference or raw pointer (`isNestedRefInnerPointeeV2`), or owned data
    /// that owns no heap buffer.
    pub fn is_ref_enum_field_v2(&self) -> bool {
        match self {
            Self::Ref { mutability: Mutability::Shared, pointee } => match &**pointee {
                Self::Slice { elem } => {
                    elem.is_sized_no_ref()
                        || elem.is_owned_data()
                        || elem.is_shared_ref_struct_or_enum()
                }
                Self::Str => true,
                Self::FmtFormatter
                | Self::Ref { .. }
                | Self::RawPtr { .. }
                | Self::DynTrait { .. } => false,
                other => {
                    other.is_supported_v2_pointee()
                        || other.is_owned_data()
                        || other.is_shared_ref_struct_or_enum()
                }
            },
            Self::Struct(sty) => sty.fields().iter().all(Self::is_ref_enum_field_v2),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_ref_enum_field_v2),
            Self::Array { elem, .. } => elem.is_ref_enum_field_v2(),
            _ => self.is_owned_data() && !self.has_heap_handle_v2(),
        }
    }

    /// Whether this type is a non-recursive struct or enum whose only
    /// references are read-only `Shared` references (no `Mut` refs, no
    /// `RawPtr`, no `UnsafeCell`, no heap handles) and that contains at least
    /// one `Shared` reference.
    pub fn is_shared_ref_struct_or_enum(&self) -> bool {
        match self {
            Self::Struct(sty) => {
                sty.fields().iter().all(Self::is_ref_enum_field_v2) && self.has_ref_v2()
            }
            Self::AdtEnum(_) => self.is_ref_enum_v2(),
            Self::Array { elem, .. } => {
                elem.is_shared_ref_struct_or_enum()
                    || matches!(
                        &**elem,
                        Self::Ref {
                            mutability: Mutability::Shared,
                            pointee,
                        } if matches!(&**pointee, Self::Str | Self::DynTrait { .. })
                    )
            }
            _ => false,
        }
    }

    /// Whether `self` may appear as a field of a non-recursive
    /// reference-bearing struct passed behind `&mut S` (matching
    /// `Trusted.MirSemantics.isMutRefOnlyStructFieldV2`).
    pub fn is_mut_ref_only_struct_field_v2(&self) -> bool {
        match self {
            Self::Ref { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref() || elem.is_owned_data(),
                Self::Str => true,
                Self::FmtFormatter => false,
                other => other.is_supported_v2_pointee() || other.is_owned_data(),
            },
            other => other.is_owned_data() && !other.has_heap_handle_v2(),
        }
    }

    /// Whether `self` is a non-recursive struct whose fields satisfy
    /// [`Self::is_mut_ref_only_struct_field_v2`] and that carries at least one
    /// `&mut` field (matching `Trusted.MirSemantics.isMutRefOnlyStructTyV2`).
    /// Admitted behind `&mut S` (e.g. a state-mutating `FnMut` closure's
    /// `&mut self` environment), never behind `&S`.
    pub fn is_mut_ref_only_struct_v2(&self) -> bool {
        match self {
            Self::Struct(sty) => {
                sty.fields().iter().all(Self::is_mut_ref_only_struct_field_v2)
                    && sty
                        .fields()
                        .iter()
                        .any(|f| matches!(f, Self::Ref { mutability: Mutability::Mut, .. }))
            }
            _ => false,
        }
    }

    /// Whether this type is a payload enum with at least one reference field
    /// whose variant fields are all [`Self::is_ref_enum_field_v2`]
    /// (`Trusted.MirSemantics.isRefEnumTyV2`), such as `Result<&T, E>`.
    pub fn is_ref_enum_v2(&self) -> bool {
        let Self::AdtEnum(aty) = self else { return false };
        let fields = |v: &Ty| match v {
            Self::Struct(sty) => Some(sty.fields().to_vec()),
            _ => None,
        };
        let mut has_ref = false;
        for v in aty.variants() {
            let Some(fs) = fields(v) else { return false };
            for f in &fs {
                if !f.is_ref_enum_field_v2() {
                    return false;
                }
                has_ref |= f.has_ref_v2();
            }
        }
        has_ref
    }

    /// Whether this type is or contains a [`Ty::OverflowPair`] anywhere in its
    /// structure (`Trusted.MirSemantics.tyHasOverflowPairV2`).
    pub fn has_overflow_pair_v2(&self) -> bool {
        match self {
            Self::OverflowPair(_) => true,
            Self::Tuple { fields } => fields.iter().any(Self::has_overflow_pair_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_overflow_pair_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::has_overflow_pair_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_overflow_pair_v2),
            Self::RecAdt { defn, .. } => defn.has_overflow_pair_v2(),
            Self::Array { elem, .. }
            | Self::Slice { elem }
            | Self::Vec { elem }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem } => elem.has_overflow_pair_v2(),
            Self::Box { pointee }
            | Self::Ref { pointee, .. }
            | Self::RawPtr { pointee, .. } => pointee.has_overflow_pair_v2(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.has_overflow_pair_v2(),
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::FmtFormatter => false,
        }
    }

    /// Whether this type may be a field of a non-addressable payload enum
    /// carrying overflow-pair fields
    /// (`Trusted.MirSemantics.isOverflowPairEnumFieldTyV2`): an overflow pair
    /// `(int, bool)`, a nested payload enum whose variant fields satisfy this
    /// predicate, or heap-handle-free owned data.
    pub fn is_overflow_pair_enum_field_v2(&self) -> bool {
        match self {
            Self::OverflowPair(_) => true,
            Self::AdtEnum(aty) => aty.variants().iter().all(|v| match v {
                Self::Struct(sty) => sty.fields().iter().all(Self::is_overflow_pair_enum_field_v2),
                _ => false,
            }),
            _ => self.is_owned_data() && !self.has_heap_handle_v2(),
        }
    }

    /// Whether this type is a non-addressable payload enum carrying at least
    /// one overflow-pair field whose variant fields all satisfy
    /// [`Self::is_overflow_pair_enum_field_v2`]
    /// (`Trusted.MirSemantics.isOverflowPairEnumTyV2`), such as
    /// `Result<(i128, bool), E>` or `ControlFlow<Result<Infallible, E>, (i128, bool)>`.
    pub fn is_overflow_pair_enum_v2(&self) -> bool {
        let Self::AdtEnum(aty) = self else {
            return false;
        };
        let mut has_overflow_pair = false;
        for v in aty.variants() {
            let Self::Struct(sty) = v else {
                return false;
            };
            for f in sty.fields() {
                if !f.is_overflow_pair_enum_field_v2() {
                    return false;
                }
                has_overflow_pair |= f.has_overflow_pair_v2();
            }
        }
        has_overflow_pair
    }

    /// Whether this type may be a field of a non-recursive `Freeze` struct
    /// carrying borrowed references or raw pointers
    /// (`Trusted.MirSemantics.isPtrOrRefStructFieldTyV2`).
    pub fn is_ptr_or_ref_struct_field_v2(&self) -> bool {
        match self {
            Self::Ref { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref() || elem.is_owned_data(),
                Self::Str => true,
                Self::RawPtr { .. } | Self::Ref { .. } | Self::DynTrait { .. } => false,
                other => {
                    Self::Ref { mutability: Mutability::Shared, pointee: Box::new(other.clone()) }
                        .is_supported_v2_local()
                }
            },
            Self::RawPtr { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref(),
                Self::Str => true,
                other => other.is_supported_v2_pointee(),
            },
            Self::Struct(sty) => sty.fields().iter().all(Self::is_ptr_or_ref_struct_field_v2),
            Self::AdtEnum(_) => {
                self.is_shared_ref_struct_or_enum()
                    || (self.is_owned_data() && !self.has_heap_handle_v2())
            }
            Self::UnsafeCell { inner } => inner.is_ptr_or_ref_struct_field_v2(),
            Self::Atomic { inner } => inner.is_atomic_elem_v2(),
            Self::Array { elem, .. } => {
                matches!(&**elem, Self::Struct(sty) if sty.fields().iter().all(Self::is_ptr_or_ref_struct_field_v2))
                    || (elem.is_owned_data() && !elem.has_heap_handle_v2())
            }
            _ => self.is_owned_data() && !self.has_heap_handle_v2(),
        }
    }

    /// Whether this type is a non-recursive struct with at least one
    /// reference or raw-pointer field whose fields are all
    /// [`Self::is_ptr_or_ref_struct_field_v2`]
    /// (`Trusted.MirSemantics.isPtrOrRefStructTyV2`).
    pub fn is_ptr_or_ref_struct_v2(&self) -> bool {
        let Self::Struct(sty) = self else {
            return false;
        };
        sty.fields().iter().all(Self::is_ptr_or_ref_struct_field_v2)
            && (self.has_ref_v2() || self.has_raw_ptr_v2())
    }

    pub fn is_owned_data(&self) -> bool {
        match self {
            Self::Vec { elem } => match &**elem {
                // A back edge of a recursive struct: its pointee is the
                // enclosing binder (`Self::rec_ty_wf` binds it).
                Self::RecSelf { .. } => true,
                other => other.is_owned_data(),
            },
            Self::Box { pointee } => match &**pointee {
                Self::Slice { elem } => elem.is_owned_data(),
                Self::RecSelf { .. } => true,
                other => other.is_owned_data(),
            },
            Self::RecAdt { defn, .. } => defn.is_owned_data(),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_owned_data),
            Self::UnsafeCell { inner } => inner.is_owned_data(),
            // An array is owned data when its element is
            // (`Trusted.MirSemantics.isOwnedDataTyV2`).
            Self::Array { elem, .. } => elem.is_owned_data(),
            // A payload enum is owned data when every variant's payload is.
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_owned_data),
            // `Option<Box<T>>` and `Option<Vec<T>>` use the handle's niche
            // (`Trusted.MirSemantics.encodeValV2`).
            // `Option` of plain sized data has its `rustc` layout, which
            // `struct_ty` and `adt_enum_ty` check field by field.
            Self::Option { elem } => {
                matches!(&**elem, Self::Vec { .. } | Self::Box { .. }) && elem.is_owned_data()
                    || self.is_sized_no_ref()
            }
            _ => self.is_supported_v2_data(),
        }
    }

    /// For a `Vec<T>`, `Box<[T]>`, or `Box<T>`, whether `T` is owned data,
    /// mirroring the `.vec`/`.box` arms of
    /// `Trusted.MirSemantics.isSupportedV2LocalTy` (unlike `is_owned_data`, a
    /// bare back edge `RecSelf` is not); `false` for any other type.
    pub(super) fn handle_payload_is_owned_data(&self) -> bool {
        match self {
            Self::Vec { elem } => elem.is_owned_data(),
            Self::Box { pointee } => match &**pointee {
                Self::Slice { elem } => elem.is_owned_data(),
                other => other.is_owned_data(),
            },
            _ => false,
        }
    }

    /// Whether this type is admitted as a Profile v2 local type (matching
    /// `Trusted.MirSemantics.isSupportedV2LocalTy`). Forbids nested
    /// references/pointers inside pointees (`&&T`, `*mut &T`, `&[&T]`,
    /// `[&T; N]`) and unmodeled niche-packed `Option` payloads.
    ///
    /// Also forbids tuple, overflow-pair, and range pointees and overflow-pair
    /// array elements (`&(T, bool)`, `*const (T, bool)`, `&Range<usize>`,
    /// `[(T, bool); N]`). The Reference says "Tuples are
    /// laid out according to the [`Rust` representation][`Rust`]." Beyond
    /// field alignment and non-overlap, "There are no other guarantees of
    /// data layout made by this representation." Yet
    /// `Trusted.MirSemantics.overflowPairLayout` fixes one field order and
    /// size without a `layout_of` check. So overflow pairs stay
    /// non-addressable locals that hold checked-operator results, and no
    /// pointer can reach their bytes (see [`Self::is_sized_no_ref`]).
    /// https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/type-layout.md#L94
    /// https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/type-layout.md#L184
    pub fn is_supported_v2_local(&self) -> bool {
        let usize_ty = Self::Int(IntTy { width: IntWidth::Isize, signed: false });
        match self {
            Self::Bool
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::DynMetadata { .. } => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::Array { elem, .. } => {
                elem.is_supported_v2_data()
                    || elem.is_owned_data()
                    || elem.is_ptr_or_ref_struct_v2()
                    || elem.is_shared_ref_struct_or_enum()
                    || matches!(
                        &**elem,
                        Self::Ref {
                            mutability: Mutability::Shared,
                            pointee,
                        } if matches!(&**pointee, Self::Str | Self::DynTrait { .. })
                    )
            }
            Self::Struct(_) => {
                self.is_owned_data()
                    || self.is_ptr_or_ref_struct_v2()
                    || self.is_shared_ref_struct_or_enum()
            }
            Self::Union(_) => self.is_supported_v2_data(),
            Self::Tuple { fields } => fields.iter().all(Self::is_supported_v2_local),
            // As in Lean, the payload itself must be owned data, so a bare
            // back edge (`Box<RecSelf>`) is not a local type.
            Self::Vec { .. } | Self::Box { .. } => self.handle_payload_is_owned_data(),
            // References to `Vec`/`Box` are admitted, but raw pointers to them
            // are not: `Vec`'s layout is unspecified ("The order of these
            // fields is completely unspecified",
            // `library/alloc/src/vec/mod.rs:312-314`, `rust-lang/rust`
            // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so a raw pointer
            // could reinterpret the handle's bytes in a way the model's
            // encoding (`Trusted.MirSemantics.encodeValV2`) does not match.
            Self::Ref { mutability, pointee } => match &**pointee {
                Self::Slice { elem } => {
                    elem.is_sized_no_ref()
                        || elem.is_owned_data()
                        || (*mutability == Mutability::Shared
                            && (elem.is_shared_ref_struct_or_enum()
                                || matches!(
                                    &**elem,
                                    Self::Ref {
                                        mutability: Mutability::Shared,
                                        pointee,
                                    } if matches!(&**pointee, Self::Str | Self::DynTrait { .. })
                                )))
                }
                Self::Str => true,
                Self::DynTrait { .. } => true,
                Self::FmtFormatter if *mutability == Mutability::Mut => true,
                Self::Vec { .. } | Self::Box { .. } => pointee.handle_payload_is_owned_data(),
                // An intra-body two-level shared reference (`&&T`, `& &mut T`,
                // `&&[T]`, `& &mut [T]`, `&&str`, or `& &mut str`): the outer
                // shared reference points at a slot holding an admitted 1-level
                // reference (`Trusted.MirSemantics.isSupportedV2LocalTy`).
                // A match guard on `&mut self` also views a `&mut T`,
                // `&mut [T]`, or `&mut str` binding through a shared
                // reference. Capture only admits reads through such a local
                // and through the `&mut` reference copied out of it
                // (`check_nested_mut_ref_copies` in `extract/places.rs`).
                Self::Ref {
                    mutability: Mutability::Shared | Mutability::Mut,
                    pointee: inner_pt,
                } if *mutability == Mutability::Shared => {
                    !matches!(
                        &**inner_pt,
                        Self::Ref { .. }
                            | Self::RawPtr { .. }
                            | Self::DynTrait { .. }
                            | Self::FmtFormatter
                    ) && pointee.is_supported_v2_local()
                }
                other => {
                    other.is_supported_v2_pointee()
                        || other.is_owned_data()
                        || other.is_shared_ref_struct_or_enum()
                        || (*mutability == Mutability::Mut && other.is_mut_ref_only_struct_v2())
                }
            },
            Self::RawPtr { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_supported_v2_pointee(),
                // A raw `*const str` / `*mut str` is a wide `(ptr, byte_len)`
                // pointer with no validity invariant on its target, so both
                // mutabilities are admitted
                // (`Trusted.MirSemantics.isSupportedV2LocalTy`).
                Self::Str => true,
                Self::DynTrait { .. } => true,
                other => other.is_supported_v2_pointee(),
            },
            Self::RangeTo { elem } | Self::RangeFrom { elem } | Self::Range { elem } => {
                **elem == usize_ty
            }
            Self::Option { elem } => {
                elem.is_supported_v2_local() && elem.is_option_payload_supported_v2()
                    || self.is_owned_data()
                    || elem.is_shared_ref_struct_or_enum()
            }
            // A recursive struct is owned data
            // (`Trusted.MirSemantics.isOwnedDataTyV2`); an inline back edge
            // never is.
            Self::RecAdt { .. } => self.is_owned_data(),
            Self::AdtEnum(_) => {
                self.is_owned_data() || self.is_ref_enum_v2() || self.is_overflow_pair_enum_v2()
            }
            Self::UnsafeCell { inner } => inner.is_supported_v2_local(),
            Self::Atomic { inner } => inner.is_atomic_elem_v2(),
            Self::Slice { .. }
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::FmtFormatter => false,
        }
    }

    /// Struct field admission under Profile v3 Tree Borrows
    /// (`Trusted.MirSemantics.isSupportedTbStructFieldTy`). Disallows
    /// `Vec`/`Box` heap handles so raw-pointer wrapper structs cannot expose
    /// hardcoded handle layouts.
    pub fn is_supported_tb_struct_field(&self) -> bool {
        match self {
            Self::RawPtr { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref() && !elem.has_heap_handle_v2(),
                other => other.is_supported_v2_pointee() && !other.has_heap_handle_v2(),
            },
            other => other.is_owned_data() && !other.has_heap_handle_v2(),
        }
    }

    /// Structs whose fields satisfy [`Self::is_supported_tb_struct_field`]
    /// (`Trusted.MirSemantics.isSupportedTbStructTy`).
    pub fn is_supported_tb_struct(&self) -> bool {
        match self {
            Self::Struct(sty) => sty.fields().iter().all(Self::is_supported_tb_struct_field),
            _ => false,
        }
    }

    /// Local type admission under Profile v3 Tree Borrows
    /// (`Trusted.MirSemantics.isSupportedTbLocalTy`).
    pub fn is_supported_tb_local(&self) -> bool {
        self.is_supported_v2_local()
            || match self {
                Self::Struct(_) => self.is_supported_tb_struct(),
                Self::Ref { pointee, .. } => pointee.is_supported_tb_struct(),
                Self::RawPtr { pointee, .. } => {
                    pointee.is_supported_tb_struct() && !pointee.has_heap_handle_v2()
                }
                _ => false,
            }
    }

    /// Whether a value of this type has drop glue, mirroring
    /// `Trusted.MirSemantics.tyNeedsDropV2`: `Vec` and `Box` always do (they
    /// implement `Drop`); tuples, structs, `Option`, ranges, and slices do when
    /// a component does; arrays do when their length is nonzero and their
    /// element does; every other type does not. Capture compares this with
    /// `rustc`'s `Ty::needs_drop` for every `Drop` terminator and refuses on
    /// disagreement, so a type with drop glue the model does not see (such as a
    /// `Drop` impl on a fieldless enum) fails closed.
    pub fn needs_drop_v2(&self) -> bool {
        match self {
            Self::Vec { .. } | Self::Box { .. } => true,
            Self::RecAdt { .. } | Self::RecSelf { .. } => true,
            Self::Tuple { fields } => fields.iter().any(Self::needs_drop_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::needs_drop_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::needs_drop_v2),
            Self::Array { elem, len } => *len != 0 && elem.needs_drop_v2(),
            Self::Slice { elem }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::UnsafeCell { inner: elem } => elem.needs_drop_v2(),
            Self::Atomic { .. } => false,
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::Union(_) => false,
        }
    }

    /// Whether this type is a reference or a `Box` (which the aliasing models
    /// retag like a unique reference), or an `Option`, range, tuple, array,
    /// struct (recursive or not), or `Vec` containing one, mirroring
    /// `Trusted.MirSemantics.tyHasRefV2`.
    pub fn has_ref_v2(&self) -> bool {
        match self {
            // A `Vec`'s handle bytes are model-internal, so, like a `Box`, it
            // counts as a reference and may not share a body with raw
            // pointers (`Trusted.MirSemantics.tyHasRefV2`).
            Self::Ref { .. } | Self::Box { .. } | Self::Vec { .. } => true,
            Self::Array { elem, .. } => elem.has_ref_v2(),
            Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem } => elem.has_ref_v2(),
            Self::Tuple { fields } => fields.iter().any(Self::has_ref_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_ref_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::has_ref_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_ref_v2),
            Self::RecAdt { defn, .. } => defn.has_ref_v2(),
            Self::UnsafeCell { inner } => inner.has_ref_v2(),
            Self::Atomic { .. } => false,
            // A back edge is under a `Box` or `Vec` of its binder, already
            // counted.
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::FmtFormatter => false,
        }
    }

    /// Whether this type is a raw pointer or an `Option`, range, tuple, array,
    /// struct (recursive or not), `Vec`, or `Box` containing one, mirroring
    /// `Trusted.MirSemantics.tyHasRawPtrV2`.
    pub fn has_raw_ptr_v2(&self) -> bool {
        match self {
            Self::RawPtr { .. } => true,
            Self::Array { elem, .. } => elem.has_raw_ptr_v2(),
            Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem } => elem.has_raw_ptr_v2(),
            Self::Tuple { fields } => fields.iter().any(Self::has_raw_ptr_v2),
            Self::Vec { elem } => elem.has_raw_ptr_v2(),
            Self::Box { pointee } => pointee.has_raw_ptr_v2(),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_raw_ptr_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::has_raw_ptr_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_raw_ptr_v2),
            Self::RecAdt { defn, .. } => defn.has_raw_ptr_v2(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.has_raw_ptr_v2(),
            // A back edge stands for its enclosing binder, whose `defn` is
            // scanned by the `RecAdt` arm.
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::Ref { .. }
            | Self::Slice { .. }
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::FmtFormatter => false,
        }
    }

    /// Whether this type is or contains a two-level `&&T` reference or a
    /// mutable reference to a shared-ref struct/enum (`&mut S` where
    /// `S.is_shared_ref_struct_or_enum()`), mirroring
    /// `Trusted.MirSemantics.tyHasNestedRefV2`.
    pub fn has_nested_ref_v2(&self) -> bool {
        match self {
            Self::Ref { mutability, pointee } => {
                matches!(pointee.as_ref(), Self::Ref { .. })
                    || (*mutability == Mutability::Mut && pointee.is_shared_ref_struct_or_enum())
            }
            Self::Tuple { fields } => fields.iter().any(Self::has_nested_ref_v2),
            Self::Option { elem } => elem.has_nested_ref_v2(),
            Self::UnsafeCell { inner } => inner.has_nested_ref_v2(),
            _ => false,
        }
    }

    /// For a payload enum with the shape of `Result<T, E>` (two variants with
    /// one field each), `(T, E)` (`Trusted.MirSemantics.adtResultShapeV2`).
    pub fn adt_result_payloads(&self) -> Option<(&Ty, &Ty)> {
        let Self::AdtEnum(aty) = self else {
            return None;
        };
        match aty.variants() {
            [Self::Struct(ok), Self::Struct(err)]
                if ok.fields().len() == 1 && err.fields().len() == 1 =>
            {
                Some((&ok.fields()[0], &err.fields()[0]))
            }
            _ => None,
        }
    }

    /// For a `ControlFlow<B, C>`-shaped payload enum (two variants with one
    /// field each, `Continue(C)` first), `(C, B)`
    /// (`Trusted.MirSemantics.adtControlFlowV2`).
    pub fn adt_control_flow_payloads(&self) -> Option<(&Ty, &Ty)> {
        self.adt_result_payloads()
    }

    /// For a payload enum with the shape of `Option<T>` (variant 0 without
    /// fields, variant 1 with one field), `T`
    /// (`Trusted.MirSemantics.adtOptionShapeV2`).
    pub fn adt_option_payload(&self) -> Option<&Ty> {
        let Self::AdtEnum(aty) = self else {
            return None;
        };
        match aty.variants() {
            [Self::Struct(none), Self::Struct(some)]
                if none.fields().is_empty() && some.fields().len() == 1 =>
            {
                some.fields().first()
            }
            _ => None,
        }
    }

    /// Whether this type is or contains an owned `Vec` or `Box` handle,
    /// mirroring `Trusted.MirSemantics.tyHasHeapHandleV2`.
    pub fn has_heap_handle_v2(&self) -> bool {
        match self {
            Self::Vec { .. } | Self::Box { .. } => true,
            Self::Array { elem, .. } | Self::Option { elem } => elem.has_heap_handle_v2(),
            Self::Tuple { fields } => fields.iter().any(Self::has_heap_handle_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_heap_handle_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::has_heap_handle_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_heap_handle_v2),
            Self::RecAdt { defn, .. } => defn.has_heap_handle_v2(),
            Self::UnsafeCell { inner } => inner.has_heap_handle_v2(),
            _ => false,
        }
    }

    /// Whether this type contains a raw pointer anywhere inside it, including
    /// behind references and slices, mirroring
    /// `Trusted.MirSemantics.tyHasRawPtrTb`.
    pub fn has_raw_ptr_tb(&self) -> bool {
        match self {
            Self::RawPtr { .. } => true,
            Self::Ref { pointee, .. } | Self::Box { pointee } => pointee.has_raw_ptr_tb(),
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Vec { elem } => elem.has_raw_ptr_tb(),
            Self::Tuple { fields } => fields.iter().any(Self::has_raw_ptr_tb),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_raw_ptr_tb),
            Self::Union(uty) => uty.fields().iter().any(Self::has_raw_ptr_tb),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_raw_ptr_tb),
            Self::RecAdt { defn, .. } => defn.has_raw_ptr_tb(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.has_raw_ptr_tb(),
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::FmtFormatter => false,
        }
    }

    /// Whether this type is or reaches a `Vec`/`Box` handle anywhere inside it,
    /// including behind references, raw pointers, and slices, mirroring
    /// `Trusted.MirSemantics.tyHasHeapHandleTb`.
    pub fn has_heap_handle_tb(&self) -> bool {
        match self {
            Self::Vec { .. } | Self::Box { .. } => true,
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } => {
                pointee.has_heap_handle_tb()
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem } => elem.has_heap_handle_tb(),
            Self::Tuple { fields } => fields.iter().any(Self::has_heap_handle_tb),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_heap_handle_tb),
            Self::Union(uty) => uty.fields().iter().any(Self::has_heap_handle_tb),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_heap_handle_tb),
            Self::RecAdt { defn, .. } => defn.has_heap_handle_tb(),
            Self::UnsafeCell { inner } => inner.has_heap_handle_tb(),
            Self::Atomic { .. } => false,
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::FmtFormatter => false,
        }
    }

    /// Whether this type contains any `DynTrait` or `DynMetadata`, mirroring
    /// `Trusted.MirSemantics.tyHasDynV2`.
    pub fn has_dyn_v2(&self) -> bool {
        match self {
            Self::DynTrait { .. } | Self::DynMetadata { .. } => true,
            Self::Tuple { fields } => fields.iter().any(Self::has_dyn_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_dyn_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::has_dyn_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_dyn_v2),
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                pointee.has_dyn_v2()
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem } => elem.has_dyn_v2(),
            Self::RecAdt { defn, .. } => defn.has_dyn_v2(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.has_dyn_v2(),
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RecSelf { .. } => false,
        }
    }

    /// Record every `trait_id` referenced by any `DynTrait` or `DynMetadata`
    /// occurring inside this type, mirroring
    /// `Trusted.MirSemantics.tyDynTraitIdsAdmittedV2`.
    pub fn collect_dyn_trait_ids(&self, out: &mut BTreeSet<u32>) {
        match self {
            Self::DynTrait { trait_id } | Self::DynMetadata { trait_id } => {
                out.insert(*trait_id);
            }
            Self::Tuple { fields } => {
                for field in fields {
                    field.collect_dyn_trait_ids(out);
                }
            }
            Self::Struct(sty) => {
                for field in sty.fields() {
                    field.collect_dyn_trait_ids(out);
                }
            }
            Self::Union(uty) => {
                for field in uty.fields() {
                    field.collect_dyn_trait_ids(out);
                }
            }
            Self::AdtEnum(aty) => {
                for variant in aty.variants() {
                    variant.collect_dyn_trait_ids(out);
                }
            }
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                pointee.collect_dyn_trait_ids(out);
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => elem.collect_dyn_trait_ids(out),
            Self::RecAdt { defn, .. } => defn.collect_dyn_trait_ids(out),
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RecSelf { .. } => {}
        }
    }

    /// Whether this type is structurally inhabited in Profile v2, mirroring
    /// `Trusted.MirSemantics.isInhabitedV2Ty`.
    pub fn is_inhabited_v2(&self) -> bool {
        match self {
            Self::Bool
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::DynMetadata { .. }
            | Self::RecSelf { .. }
            | Self::Option { .. }
            | Self::RawPtr { .. }
            | Self::Vec { .. } => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::Never
            | Self::Str
            | Self::FmtFormatter
            | Self::Slice { .. }
            | Self::DynTrait { .. } => false,
            Self::Enum(_) => true,
            Self::OverflowPair(_) => true,
            Self::Array { elem, len } => *len == 0 || elem.is_inhabited_v2(),
            Self::Tuple { fields } => fields.iter().all(Self::is_inhabited_v2),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_inhabited_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::is_inhabited_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::is_inhabited_v2),
            Self::RecAdt { defn, .. } => defn.is_inhabited_v2(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.is_inhabited_v2(),
            Self::Ref { mutability, pointee } => match &**pointee {
                Self::Slice { .. } | Self::Str | Self::DynTrait { .. } => true,
                Self::FmtFormatter => *mutability == Mutability::Mut,
                other => other.is_inhabited_v2(),
            },
            Self::Box { pointee } => match &**pointee {
                Self::Slice { .. } => true,
                other => other.is_inhabited_v2(),
            },
            Self::RangeTo { elem } | Self::RangeFrom { elem } | Self::Range { elem } => {
                matches!(
                    &**elem,
                    Self::Int(IntTy { width: IntWidth::Isize, signed: false })
                )
            }
        }
    }

    /// Whether this type is an admissible concrete receiver behind a
    /// `VTableDesc`, mirroring `Trusted.MirSemantics.isDynV2ConcreteTyCore`.
    pub fn is_dyn_v2_concrete_ty(&self) -> bool {
        (self.is_supported_v2_pointee()
            || self.is_owned_data()
            || self.is_shared_ref_struct_or_enum()
            || matches!(
                self,
                Self::Ref {
                    mutability: Mutability::Shared,
                    pointee,
                } if pointee.is_supported_v2_pointee() || pointee.is_shared_ref_struct_or_enum()
            ))
            && !self.has_dyn_v2()
            && self.is_sized()
            && self.is_inhabited_v2()
            && self.rec_ty_wf(None)
    }

    /// Whether this type uses Profile v2 extensions.
    pub fn is_profile_v2(&self) -> bool {
        match self {
            Self::Tuple { .. }
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::FmtFormatter
            | Self::Array { .. }
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::Struct(_)
            | Self::Union(_)
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::Option { .. }
            | Self::RecAdt { .. }
            | Self::RecSelf { .. }
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::AdtEnum(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::UnsafeCell { .. }
            | Self::Atomic { .. } => true,
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::Enum(_)
            | Self::OverflowPair(_) => false,
        }
    }

    /// Record every nominal [`EnumTy::id`] embedded in this type.
    ///
    /// Keep the match exhaustive so any future compound type variant must
    /// recurse into its constituent types rather than hiding an enum key from
    /// collision checks.
    pub fn collect_enum_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_nested(&mut |ty| match ty {
            Self::Enum(ety) => match &ety.instance {
                Some((_, def)) => {
                    out.insert(*def);
                }
                None if ety.local => {
                    out.insert(ety.id());
                }
                None => {}
            },
            Self::AdtEnum(aty) => match &aty.instance {
                Some((_, def)) => {
                    out.insert(*def);
                }
                None if aty.local => {
                    out.insert(aty.layout().id());
                }
                None => {}
            },
            _ => {}
        });
    }

    /// Collect every enum embedded in this type whose id is not a nominal
    /// definition key: generic crate-local fieldless or payload enum
    /// instantiations and sysroot payload instantiations such as
    /// `Result<T, E>`.
    pub fn collect_keyed_enums(&self, out: &mut Vec<KeyedEnum>) {
        self.for_each_nested(&mut |ty| match ty {
            Self::Enum(ety) if ety.instance.is_some() || !ety.local => {
                out.push(KeyedEnum::Fieldless(ety.clone()));
            }
            Self::AdtEnum(aty) if aty.instance.is_some() || !aty.local => {
                out.push(KeyedEnum::Payload((**aty).clone()));
            }
            _ => {}
        });
    }

    /// Well-formedness of self-recursive structs, mirroring
    /// `Trusted.MirSemantics.recTyWfV2`: `scope` is the id of the innermost
    /// enclosing [`Self::RecAdt`]. Every [`Self::RecSelf`] must be the direct
    /// pointee of a `Box` or `Vec` (possibly inside `Option`) and name the
    /// innermost binder, so each type is closed and a binder's definition
    /// mentions no outer binder; a binder must not rebind an enclosing id, and
    /// its definition must be the struct or payload enum with layout id equal
    /// to its id.
    pub fn rec_ty_wf(&self, scope: Option<u32>) -> bool {
        match self {
            Self::RecSelf { .. } => false,
            Self::Box { pointee: inner } | Self::Vec { elem: inner } => match &**inner {
                Self::RecSelf { id } => scope == Some(*id),
                other => other.rec_ty_wf(scope),
            },
            Self::RecAdt { id, defn } => {
                scope != Some(*id)
                    && match &**defn {
                        Self::Struct(sty) => sty.layout().id() == *id,
                        Self::AdtEnum(aty) => aty.layout().id() == *id,
                        _ => false,
                    }
                    && defn.rec_ty_wf(Some(*id))
            }
            Self::Tuple { fields } => fields.iter().all(|t| t.rec_ty_wf(scope)),
            Self::Struct(sty) => sty.fields().iter().all(|t| t.rec_ty_wf(scope)),
            Self::Union(uty) => uty.fields().iter().all(|t| t.rec_ty_wf(scope)),
            Self::AdtEnum(aty) => aty.variants().iter().all(|t| t.rec_ty_wf(scope)),
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } => pointee.rec_ty_wf(scope),
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => elem.rec_ty_wf(scope),
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. } => true,
        }
    }

    /// Replace every [`Self::RecSelf`] `id` by `r`, leaving nested binders
    /// unchanged (`Trusted.MirSemantics.substRecSelfV2`).
    pub(super) fn subst_rec_self(&self, id: u32, r: &Ty) -> Ty {
        let sub = |t: &Ty| Box::new(t.subst_rec_self(id, r));
        match self {
            Self::RecSelf { id: j } if *j == id => r.clone(),
            Self::Tuple { fields } => {
                Self::Tuple { fields: fields.iter().map(|t| t.subst_rec_self(id, r)).collect() }
            }
            Self::Ref { mutability, pointee } => {
                Self::Ref { mutability: *mutability, pointee: sub(pointee) }
            }
            Self::RawPtr { mutability, pointee } => {
                Self::RawPtr { mutability: *mutability, pointee: sub(pointee) }
            }
            Self::Slice { elem } => Self::Slice { elem: sub(elem) },
            Self::Array { elem, len } => Self::Array { elem: sub(elem), len: *len },
            Self::Vec { elem } => Self::Vec { elem: sub(elem) },
            Self::Box { pointee } => Self::Box { pointee: sub(pointee) },
            Self::RangeTo { elem } => Self::RangeTo { elem: sub(elem) },
            Self::RangeFrom { elem } => Self::RangeFrom { elem: sub(elem) },
            Self::Range { elem } => Self::Range { elem: sub(elem) },
            Self::Option { elem } => Self::Option { elem: sub(elem) },
            Self::UnsafeCell { inner } => Self::UnsafeCell { inner: sub(inner) },
            Self::Atomic { inner } => Self::Atomic { inner: sub(inner) },
            Self::Struct(sty) => Self::Struct(StructTy {
                layout: sty.layout.clone(),
                fields: sty.fields.iter().map(|t| t.subst_rec_self(id, r)).collect(),
                synthetic: sty.synthetic.clone(),
                instance_def: sty.instance_def,
            }),
            Self::Union(uty) => Self::Union(UnionTy {
                layout: uty.layout.clone(),
                fields: uty.fields.iter().map(|t| t.subst_rec_self(id, r)).collect(),
                synthetic: uty.synthetic.clone(),
                instance_def: uty.instance_def,
            }),
            Self::AdtEnum(aty) => Self::AdtEnum(Box::new(AdtEnumTy {
                layout: aty.layout.clone(),
                local: aty.local,
                variants: aty.variants.iter().map(|t| t.subst_rec_self(id, r)).collect(),
                instance: aty.instance.clone(),
            })),
            other => other.clone(),
        }
    }

    /// One unfolding of a [`Self::RecAdt`]
    /// (`Trusted.MirSemantics.unfoldRecV2`): its definition with each back
    /// edge replaced by the closed binder.
    pub fn unfold_rec(&self) -> Option<Ty> {
        match self {
            Self::RecAdt { id, defn } => Some(defn.subst_rec_self(*id, self)),
            _ => None,
        }
    }

    /// The payload enum this type is, unfolding a recursive one so that its
    /// variants' back edges are the closed binder
    /// (`Trusted.MirSemantics.adtVariantsV2`).
    pub fn as_adt_enum(&self) -> Option<AdtEnumTy> {
        match self {
            Self::AdtEnum(aty) => Some((**aty).clone()),
            Self::RecAdt { .. } => match self.unfold_rec() {
                Some(Self::AdtEnum(aty)) => Some(*aty),
                _ => None,
            },
            _ => None,
        }
    }

    /// Walk this type for [`check_rec_tys`], mirroring
    /// `Trusted.MirSemantics.recAdmitWalkV2`: `scope` is the id of the
    /// innermost enclosing [`Self::RecAdt`]. Fail when this type is not
    /// well-formed ([`Self::rec_ty_wf`]), when a binder id has two different
    /// definitions, or when a binder id is also a plain layout id; otherwise
    /// record the definition of each binder id in `defs` and the layout ids
    /// of the structs and payload enums that do not head a binder's
    /// definition in `plain`. A binder's head and definition are checked only
    /// when its id is first recorded, in the binder's own scope; a binder
    /// whose id already has an equal definition is not walked again. A binder
    /// that rebinds the enclosing id is part of the definition being walked
    /// for that id, so it differs from it and fails as incoherent.
    pub(super) fn walk_rec_admit<'a>(
        &'a self,
        scope: Option<u32>,
        defs: &mut BTreeMap<u32, &'a Ty>,
        plain: &mut BTreeSet<u32>,
    ) -> Result<(), String> {
        let ill_formed = || Err(format!("ill-formed recursive type {self:?}"));
        match self {
            Self::RecSelf { .. } => ill_formed(),
            Self::Box { pointee: inner } | Self::Vec { elem: inner }
                if matches!(&**inner, Self::RecSelf { .. }) =>
            {
                if matches!(&**inner, Self::RecSelf { id } if scope == Some(*id)) {
                    Ok(())
                } else {
                    ill_formed()
                }
            }
            Self::RecAdt { id, defn } => {
                if plain.contains(id) {
                    return Err(format!(
                        "recursive type id {id} is reused by a plain struct or payload enum"
                    ));
                }
                if let Some(first) = defs.get(id) {
                    if **first != **defn {
                        return Err(format!("recursive type {id} has two different definitions"));
                    }
                    return Ok(());
                }
                defs.insert(*id, defn);
                match &**defn {
                    Self::Struct(sty) if sty.layout().id() == *id => {
                        for field in sty.fields() {
                            field.walk_rec_admit(Some(*id), defs, plain)?;
                        }
                        Ok(())
                    }
                    Self::AdtEnum(aty) if aty.layout().id() == *id => {
                        for variant in aty.variants() {
                            variant.walk_rec_admit(Some(*id), defs, plain)?;
                        }
                        Ok(())
                    }
                    _ => ill_formed(),
                }
            }
            Self::Struct(sty) => {
                Self::record_plain_id(sty.layout().id(), defs, plain)?;
                for field in sty.fields() {
                    field.walk_rec_admit(scope, defs, plain)?;
                }
                Ok(())
            }
            Self::Union(uty) => {
                Self::record_plain_id(uty.layout().id(), defs, plain)?;
                for field in uty.fields() {
                    field.walk_rec_admit(scope, defs, plain)?;
                }
                Ok(())
            }
            Self::Tuple { fields } => {
                for field in fields {
                    field.walk_rec_admit(scope, defs, plain)?;
                }
                Ok(())
            }
            Self::AdtEnum(aty) => {
                Self::record_plain_id(aty.layout().id(), defs, plain)?;
                for variant in aty.variants() {
                    variant.walk_rec_admit(scope, defs, plain)?;
                }
                Ok(())
            }
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                pointee.walk_rec_admit(scope, defs, plain)
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => elem.walk_rec_admit(scope, defs, plain),
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. } => Ok(()),
        }
    }

    /// Record the plain layout id `id` for [`Self::walk_rec_admit`],
    /// failing when a binder already uses it.
    pub(super) fn record_plain_id(
        id: u32,
        defs: &BTreeMap<u32, &Ty>,
        plain: &mut BTreeSet<u32>,
    ) -> Result<(), String> {
        if defs.contains_key(&id) {
            return Err(format!(
                "recursive type id {id} is reused by a plain struct or payload enum"
            ));
        }
        plain.insert(id);
        Ok(())
    }

    /// Record every nominal [`StructLayout::id`] embedded in this type, and
    /// the definition key of every generic struct instantiation.
    pub fn collect_struct_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_nested(&mut |ty| {
            if let Self::Struct(sty) = ty {
                if let Some(def) = sty.instance_def {
                    out.insert(def);
                } else if !sty.is_synthetic() {
                    out.insert(sty.layout().id());
                }
            } else if let Self::Union(uty) = ty {
                if let Some(def) = uty.instance_def {
                    out.insert(def);
                } else if !uty.is_synthetic() {
                    out.insert(uty.layout().id());
                }
            }
        });
    }

    /// Collect every synthetic (non-local) union embedded in this type.
    pub fn collect_synthetic_unions(&self, out: &mut Vec<UnionTy>) {
        self.for_each_nested(&mut |ty| {
            if let Self::Union(uty) = ty
                && uty.is_synthetic()
            {
                out.push(uty.clone());
            }
        });
    }

    /// Collect every synthetic (non-local) struct embedded in this type.
    pub fn collect_synthetic_structs(&self, out: &mut Vec<StructTy>) {
        self.for_each_nested(&mut |ty| {
            if let Self::Struct(sty) = ty
                && sty.is_synthetic()
            {
                out.push(sty.clone());
            }
        });
    }

    /// Visit this type and every type nested inside it, in pre-order.
    pub(super) fn for_each_nested(&self, f: &mut dyn FnMut(&Ty)) {
        f(self);
        match self {
            Self::Tuple { fields } => {
                for field in fields {
                    field.for_each_nested(f);
                }
            }
            Self::Struct(sty) => {
                for field in sty.fields() {
                    field.for_each_nested(f);
                }
            }
            Self::Union(uty) => {
                for field in uty.fields() {
                    field.for_each_nested(f);
                }
            }
            // A variant's payload struct is not a nominal struct, so only its
            // fields are visited.
            Self::AdtEnum(aty) => {
                for variant in aty.variants() {
                    if let Self::Struct(sty) = variant {
                        for field in sty.fields() {
                            field.for_each_nested(f);
                        }
                    }
                }
            }
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                pointee.for_each_nested(f);
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => {
                elem.for_each_nested(f);
            }
            Self::RecAdt { defn, .. } => {
                defn.for_each_nested(f);
            }
            Self::RecSelf { .. } => {}
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Str
            | Self::FmtFormatter
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. } => {}
        }
    }

    pub fn ast_nodes(&self) -> usize {
        match self {
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Str
            | Self::FmtFormatter
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. } => 1,
            Self::OverflowPair(_) => 3,
            Self::Enum(ety) => 1 + ety.discriminants.len(),
            Self::Tuple { fields } => 1 + fields.iter().map(Self::ast_nodes).sum::<usize>(),
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                1 + pointee.ast_nodes()
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::Vec { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => 1 + elem.ast_nodes(),
            Self::Struct(st) => {
                1 + st.fields().len() + st.fields().iter().map(Self::ast_nodes).sum::<usize>()
            }
            Self::Union(ut) => {
                1 + ut.fields().len() + ut.fields().iter().map(Self::ast_nodes).sum::<usize>()
            }
            Self::RecAdt { defn, .. } => 2 + defn.ast_nodes(),
            Self::RecSelf { .. } => 2,
            Self::DynTrait { .. } | Self::DynMetadata { .. } => 2,
            Self::AdtEnum(aty) => {
                1 + aty.layout().discriminants().len()
                    + aty.variants().iter().map(Self::ast_nodes).sum::<usize>()
            }
        }
    }
}

/// Byte entry in immutable `.rodata` constant memory
/// (`Trusted.MirAst.RodataByte`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RodataByte {
    Uninit,
    Init { byte: u8 },
}

/// Constant literal payload matching `Trusted.MirAst.ConstLit` 1-to-1.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ConstLit {
    ZeroSized,
    Scalar {
        #[serde(serialize_with = "serialize_u128_decimal")]
        bits: u128,
    },
    RodataBytes {
        bytes: Vec<RodataByte>,
    },
    RodataRef {
        bytes: Vec<RodataByte>,
        align_log2: u32,
        offset_bytes: usize,
        slice_len: Option<usize>,
    },
    /// Promoted `&'static [&'static str; N]` constant array of immutable UTF-8
    /// string literals (e.g., `#[derive(Debug)]` field-name tables).
    StrArrayRef {
        strings: Vec<Vec<u8>>,
    },
    /// Constant function pointer (`GlobalAlloc::Function` at offset `0`)
    /// resolving to captured body `Program::bodies[callee]`.
    FnPtr {
        callee: usize,
    },
}

/// Validate that `with_retag` is admitted for destination type `dst_ty`.
///
/// `lean.rs` renders `Rvalue::Use` without its retag flag, so the flag may be
/// erased only when [`Ty::is_retag_noop`] holds for the destination type
/// (retagging `Use` on reference-bearing types uses
/// [`super::Rvalue::UseRetag`]).
pub fn check_use_retag(dst_ty: &Ty, with_retag: bool) -> Result<(), String> {
    admit_retag(dst_ty.is_retag_noop(), with_retag)
}

/// Refuse erasing a `WithRetag::Yes` that could change the assigned value.
pub(super) fn admit_retag(retag_noop: bool, with_retag: bool) -> Result<(), String> {
    if with_retag && !retag_noop {
        return Err("retagging Use rvalues on reference-bearing types are unsupported".into());
    }
    Ok(())
}

/// Validate that an unprojected `PlaceMention` is an operational no-op for
/// `local_ty`.
///
/// `lean.rs` renders an unprojected [`super::Statement::PlaceMention`] as
/// `Trusted.MirAst.StatementKind.nop`, which is sound only when the place has
/// no projections (enforced in `extract.rs`) and its local type is `Sized`
/// (`local_to_place` neither loads memory nor checks liveness; unsized
/// [`Ty::Slice`] returns `false` from [`Ty::is_sized`]).
pub fn check_place_mention(local_ty: &Ty) -> Result<(), String> {
    admit_place_mention(local_ty.is_sized())
}

/// Refuse rendering a `PlaceMention` of an unsized local as a no-op.
pub(super) fn admit_place_mention(is_sized: bool) -> Result<(), String> {
    if !is_sized {
        return Err("PlaceMention on unsized locals is unsupported".into());
    }
    Ok(())
}

/// The byte size that `Trusted.MirSemantics.layoutOfTyV2` gives each type
/// [`niche_scalar_ranges`] walks through, or `None` for any other type (so the
/// walk refuses where the Lean one might not).
pub(super) fn niche_walk_size(ty: &Ty) -> Option<usize> {
    match ty {
        Ty::Bool => Some(1),
        Ty::Int(ity) => Some(ity.width.bits() as usize / 8),
        Ty::Struct(sty) => Some(sty.layout().size()),
        Ty::AdtEnum(aty) => Some(aty.layout().size()),
        Ty::Vec { .. } => Some(24),
        // A niche-free `Option<int>`: a tag as wide as the integer, then it.
        Ty::Option { elem } => match &**elem {
            Ty::Int(ity) => Some(2 * (ity.width.bits() as usize / 8)),
            _ => None,
        },
        _ => None,
    }
}

/// The values the `w` bytes at offset `off` of any valid value of `ty` can
/// hold, as closed ranges, mirroring
/// `Trusted.MirSemantics.nicheScalarRangesV2`: a `bool`'s byte, the tag of a
/// niche-free `Option<int>`, a `Vec`'s capacity word (at most `isize::MAX`,
/// at offset `0` in the model's word order, [`check_vec_layout`]), or those
/// of the struct field that contains the span. `None` otherwise.
pub(super) fn niche_scalar_ranges(ty: &Ty, off: usize, w: usize) -> Option<Vec<(u128, u128)>> {
    match ty {
        Ty::Bool => (off == 0 && w == 1).then(|| vec![(0, 1)]),
        Ty::Option { elem } if matches!(&**elem, Ty::Int(_)) => {
            let tag = niche_walk_size(elem)?;
            (off == 0 && w == tag).then(|| vec![(0, 1)])
        }
        Ty::Vec { .. } => (off == 0 && w == 8).then(|| vec![(0, (1u128 << 63) - 1)]),
        Ty::Struct(sty) => {
            for (&o, field) in sty.layout().field_offsets().iter().zip(sty.fields()) {
                let size = niche_walk_size(field)?;
                if o <= off && off + w <= o + size {
                    return niche_scalar_ranges(field, off - o, w);
                }
                if !(off + w <= o || o + size <= off) {
                    return None;
                }
            }
            None
        }
        _ => None,
    }
}

/// Whether every value in `ranges`, as the tag of the niche enum `layout`
/// with niche variants `first..=last` starting at tag `start`, decodes as
/// the untagged variant: outside the niche values and inside the tag's valid
/// range, both wrapping (`Trusted.MirSemantics.nicheRangesUntaggedV2`).
pub(super) fn niche_ranges_untagged(
    layout: &AdtEnumLayout,
    first: u32,
    last: u32,
    start: u128,
    ranges: &[(u128, u128)],
) -> bool {
    let bits = layout.tag.width.bits();
    if bits >= 128 || last < first {
        return false;
    }
    let m = 1u128 << bits;
    let (valid_start, valid_end) = layout.tag_valid_range();
    let rel = |base: u128, x: u128| if base <= x { x - base } else { x + m - base };
    ranges.iter().all(|&(lo, hi)| {
        lo <= hi
            && hi < m
            && start < m
            && valid_start < m
            && valid_end < m
            && u128::from(last - first) < rel(start, lo)
            && rel(start, lo) + (hi - lo) < m
            && rel(valid_start, lo) + (hi - lo) <= rel(valid_start, valid_end)
    })
}

/// Whether field `fi` of variant `vi` of the payload enum `aty`, of type
/// `field_ty`, may be borrowed mutably although the enum is niche-encoded,
/// mirroring `Trusted.MirSemantics.adtNicheFieldUntaggedV2`: `vi` is the
/// untagged variant, and the field either lies outside the tag or contains
/// all of it with every value a valid `field_ty` can leave there decoding as
/// that variant.
pub(super) fn niche_field_untagged(aty: &AdtEnumTy, vi: usize, fi: usize, field_ty: &Ty) -> bool {
    let layout = aty.layout();
    let AdtTagEncoding::Niche { untagged, first, last, start } = layout.encoding else {
        return false;
    };
    if vi != untagged as usize {
        return false;
    }
    let Some(payload) = aty.variant(vi) else {
        return false;
    };
    let (Some(&off), Some(field)) =
        (payload.layout().field_offsets().get(fi), payload.fields().get(fi))
    else {
        return false;
    };
    if field != field_ty {
        return false;
    }
    let Some(size) = niche_walk_size(field_ty) else {
        return false;
    };
    let (tag_off, tag_w) = layout.tag_span();
    if size == 0 || tag_w == 0 || off + size <= tag_off || tag_off + tag_w <= off {
        return true;
    }
    off <= tag_off
        && tag_off + tag_w <= off + size
        && niche_scalar_ranges(field_ty, tag_off - off, tag_w)
            .is_some_and(|ranges| niche_ranges_untagged(layout, first, last, start, &ranges))
}

/// Check the self-recursive struct and payload enum types in `tys`, mirroring
/// `Trusted.MirSemantics.programRecTysAdmittedV2`: every type is well-formed
/// ([`Ty::rec_ty_wf`]), all binders with the same id have the same
/// definition, and no plain struct or payload enum reuses a binder's layout
/// id.
pub fn check_rec_tys<'a>(tys: impl IntoIterator<Item = &'a Ty>) -> Result<(), String> {
    // Each binder is compared with the first one of its id and each distinct
    // definition is walked once, so this is near-linear in the total size of
    // `tys` with repeated definitions counted once; checking every binder
    // occurrence separately does not finish on Starnix eBPF's verifier.
    let mut defs = BTreeMap::new();
    let mut plain = BTreeSet::new();
    for ty in tys {
        ty.walk_rec_admit(None, &mut defs, &mut plain)?;
    }
    Ok(())
}

/// Mirror `Trusted.MirSemantics.rodataAdtVariantDataOkV2`: return `true` when
/// `ty` is an owned payload enum (`Ty::AdtEnum` or `Ty::RecAdt` wrapping
/// `Ty::AdtEnum`) whose active variant decoded from provenance-free `bytes`
/// is heap-free owned data (zero heap handles and zero `RecSelf`, admitting
/// heap-free `Option` and nested payload-enum fields).
pub(super) fn rodata_adt_variant_is_heap_free_owned(ty: &Ty, bytes: &[RodataByte]) -> bool {
    if !ty.is_owned_data() {
        return false;
    }
    let aty = match ty {
        Ty::AdtEnum(aty) => aty,
        Ty::RecAdt { defn, .. } => match &**defn {
            Ty::AdtEnum(aty) => aty,
            _ => return false,
        },
        _ => return false,
    };
    let layout = aty.layout();
    if layout.size() == 0 || bytes.len() != layout.size() {
        return false;
    }
    let variant_idx: Option<usize> = match layout.encoding() {
        AdtTagEncoding::Empty => None,
        AdtTagEncoding::Single => usize::try_from(layout.tag_valid_range().0).ok(),
        enc => {
            let tag_size = (layout.tag().width.bits() / 8) as usize;
            let end = match layout.tag_offset().checked_add(tag_size) {
                Some(e) if e <= bytes.len() => e,
                _ => return false,
            };
            let mut tag: u128 = 0;
            for (idx, b) in bytes[layout.tag_offset()..end].iter().enumerate() {
                let RodataByte::Init { byte } = b else {
                    return false;
                };
                tag |= (*byte as u128) << (idx * 8);
            }
            let (start_v, end_v) = layout.tag_valid_range();
            let in_range = if start_v <= end_v {
                tag >= start_v && tag <= end_v
            } else {
                tag >= start_v || tag <= end_v
            };
            match enc {
                AdtTagEncoding::Niche { untagged, first, last, start } => {
                    let mask = layout.tag().width.mask();
                    let rel = tag.wrapping_sub(start) & mask;
                    let span = (last as u128).saturating_sub(first as u128);
                    if rel <= span {
                        let cand = (first as u128) + rel;
                        if cand == untagged as u128 { None } else { usize::try_from(cand).ok() }
                    } else if in_range {
                        Some(untagged as usize)
                    } else {
                        None
                    }
                }
                AdtTagEncoding::Direct => {
                    if !in_range {
                        None
                    } else {
                        let discr = tag_bits_to_discr_bits(layout.tag(), layout.discr().width, tag);
                        layout.discriminants().iter().position(|&d| d == discr)
                    }
                }
                AdtTagEncoding::Empty | AdtTagEncoding::Single => unreachable!(),
            }
        }
    };
    variant_idx.and_then(|idx| aty.variant(idx)).is_some_and(|sty| {
        sty.fields().iter().all(|f| f.is_owned_data() && !f.has_heap_handle_v2())
    })
}

/// Validate a typed constant literal against `evalConstLit` / Profile v2
/// `.rodata` invariants.
pub fn validate_constant(ty: &Ty, lit: &ConstLit) -> Result<(), String> {
    match (ty, lit) {
        (Ty::Unit, ConstLit::ZeroSized) => Ok(()),
        (
            Ty::Unit,
            ConstLit::Scalar { .. }
            | ConstLit::RodataBytes { .. }
            | ConstLit::RodataRef { .. }
            | ConstLit::StrArrayRef { .. }
            | ConstLit::FnPtr { .. },
        ) => Err("zero-sized constant must use ZeroSized literal".into()),
        (Ty::Never, ConstLit::ZeroSized) => {
            Err("ZeroSized constant requires unit or zero-sized enum type".into())
        }
        (Ty::Never, _) => Err("the never type has no constants".into()),
        (Ty::OverflowPair(_), _) => Err("overflow-pair tuple constants are unsupported".into()),
        (Ty::Bool, ConstLit::Scalar { bits }) => {
            // `Scalar::to_bool` maps `0` and `1` to `false` and `true` and
            // raises `InvalidBool` for every other byte.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/value.rs#L344-L351
            if *bits <= 1 { Ok(()) } else { Err("invalid Boolean constant".into()) }
        }
        (Ty::Bool, _) => Err("boolean constant must use Scalar literal".into()),
        (Ty::Char, ConstLit::Scalar { bits }) => {
            if is_unicode_scalar(*bits) {
                Ok(())
            } else {
                Err(format!("invalid char constant {bits:#x}: outside Unicode scalar range"))
            }
        }
        (Ty::Char, _) => Err("char constant must use Scalar literal".into()),
        (Ty::Ordering, ConstLit::Scalar { bits }) => {
            // `core::cmp::Ordering` is `#[repr(i8)]` whose "three variants
            // `Less`/`Equal`/`Greater` remain `-1_i8`/`0_i8`/`+1_i8`
            // respectively" (`0xff`, `0`, `1` as 8-bit unsigned tags).
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L400-L415
            if matches!(*bits, 0 | 1 | 0xff) {
                Ok(())
            } else {
                Err(format!("invalid Ordering tag constant {bits:#x}"))
            }
        }
        (Ty::Ordering, _) => Err("Ordering constant must use Scalar literal".into()),
        (Ty::Int(ity), ConstLit::Scalar { bits }) => {
            if *bits > ity.width.mask() {
                return Err(format!(
                    "scalar constant {bits:#x} exceeds {}-bit width",
                    ity.width.bits()
                ));
            }
            Ok(())
        }
        (Ty::Int(_), _) => Err("integer constant must use Scalar literal".into()),
        (Ty::NonZero(ity), ConstLit::Scalar { bits }) => {
            if *bits > ity.width.mask() {
                return Err(format!(
                    "scalar constant {bits:#x} exceeds {}-bit width",
                    ity.width.bits()
                ));
            }
            if *bits == 0 {
                return Err("NonZero constant must be non-zero".into());
            }
            Ok(())
        }
        (Ty::NonZero(_), _) => Err("NonZero constant must use Scalar literal".into()),
        // A float constant is its exact IEEE 754 bit pattern; every pattern
        // (including every NaN payload) is a valid value.
        (Ty::Float { width }, ConstLit::Scalar { bits }) => {
            if *bits > width.bits_width().mask() {
                return Err(format!(
                    "scalar constant {bits:#x} exceeds {}-bit width",
                    width.bits_width().bits()
                ));
            }
            Ok(())
        }
        (Ty::Float { .. }, _) => Err("float constant must use Scalar literal".into()),
        (
            Ty::Simd { elem, lanes, align_log2 },
            ConstLit::RodataBytes { bytes },
        ) => {
            if !simd_admitted(*elem, *lanes, *align_log2) {
                return Err(format!("unadmitted SIMD constant type {ty:?}"));
            }
            let expected_size = lanes * elem.byte_size();
            if bytes.len() != expected_size {
                return Err(format!(
                    "SIMD constant byte length {} disagrees with layout size {expected_size}",
                    bytes.len()
                ));
            }
            Ok(())
        }
        (Ty::Simd { .. }, _) => Err("SIMD constant must use RodataBytes literal".into()),
        // A `FnDef` value is a zero-sized nominal item
        // (`ConstValue::ZeroSized`).
        (Ty::FnDef { .. }, ConstLit::ZeroSized) => Ok(()),
        (Ty::FnDef { .. }, _) => Err("fn item constant must use ZeroSized literal".into()),
        // A `FnPtr` constant is an opaque non-null 64-bit scalar; null (`0`) is
        // invalid under Rust's function-pointer validity invariant.
        (Ty::FnPtr { .. }, ConstLit::Scalar { bits }) => {
            if *bits == 0 {
                return Err("null fn pointer constant is invalid".into());
            }
            if *bits > IntWidth::Isize.mask() {
                return Err(format!(
                    "scalar constant {bits:#x} exceeds 64-bit fn pointer width"
                ));
            }
            Ok(())
        }
        (Ty::FnPtr { .. }, ConstLit::FnPtr { .. }) => Ok(()),
        (Ty::FnPtr { .. }, _) => {
            Err("fn pointer constant must use Scalar or FnPtr literal".into())
        }
        // A zero-sized struct value is the compiler's `ZeroSized` constant
        // ("Only for ZSTs."), and every other struct constant is a by-value
        // byte image of its full layout size, padding included.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L38-L39
        (Ty::Struct(sty), ConstLit::ZeroSized) => {
            if sty.layout().size() == 0 {
                Ok(())
            } else {
                Err("ZeroSized constant requires a zero-sized struct type".into())
            }
        }
        // A struct owning a `Vec`/`Box` buffer would decode `rustc`'s byte
        // image under the model-internal handle encoding, so its constants
        // are refused (`Trusted.MirSemantics.evalOperandToSlotV2`).
        (Ty::Struct(_), ConstLit::RodataBytes { .. }) if !ty.is_supported_v2_data() => {
            Err("constant of a struct owning a heap buffer is unsupported".into())
        }
        (Ty::Struct(sty), ConstLit::RodataBytes { bytes }) => {
            let size = sty.layout().size();
            if size == 0 {
                return Err("zero-sized struct constant must use ZeroSized literal".into());
            }
            if bytes.len() != size {
                return Err(format!(
                    "struct constant byte length {} disagrees with layout size {size}",
                    bytes.len()
                ));
            }
            Ok(())
        }
        (Ty::Struct(_), _) => {
            Err("struct constant must use ZeroSized or RodataBytes literal".into())
        }
        (Ty::Union(uty), ConstLit::ZeroSized) => {
            if uty.layout().size() == 0 {
                Ok(())
            } else {
                Err("ZeroSized constant requires a zero-sized union type".into())
            }
        }
        (Ty::Union(_), ConstLit::RodataBytes { .. }) if !ty.is_supported_v2_data() => {
            Err("constant of a union outside the Profile v2 data fragment is unsupported".into())
        }
        (Ty::Union(uty), ConstLit::RodataBytes { bytes }) => {
            let size = uty.layout().size();
            if size == 0 {
                return Err("zero-sized union constant must use ZeroSized literal".into());
            }
            if bytes.len() != size {
                return Err(format!(
                    "union constant byte length {} disagrees with layout size {size}",
                    bytes.len()
                ));
            }
            Ok(())
        }
        (Ty::Union(_), _) => Err("union constant must use ZeroSized or RodataBytes literal".into()),
        // A zero-sized payload enum constant uses `ZeroSized`; every other
        // payload enum constant is its provenance-free byte image, decoded at
        // its type (`Trusted.MirSemantics.evalOperandToSlotV2`). A heap-owning
        // payload enum or recursive payload enum (`RecAdt(AdtEnum)`) is
        // admitted only when its active variant carries no heap handles or
        // `RecSelf` (`rodata_adt_variant_is_heap_free_owned`).
        (Ty::AdtEnum(aty), ConstLit::ZeroSized) => {
            if ty.has_heap_handle_v2() {
                return Err("constant of a payload enum owning a heap buffer is unsupported".into());
            }
            if ty.has_overflow_pair_v2() {
                return Err(
                    "constant of a payload enum carrying an overflow pair is unsupported".into(),
                );
            }
            if aty.layout().encoding() == AdtTagEncoding::Empty {
                return Err("uninhabited payload enum has no constants".into());
            }
            if aty.layout().size() == 0 {
                Ok(())
            } else {
                Err("ZeroSized constant requires a zero-sized payload enum type".into())
            }
        }
        (Ty::AdtEnum(aty), ConstLit::RodataBytes { bytes }) => {
            let size = aty.layout().size();
            if size == 0 {
                return Err("zero-sized payload enum constant must use ZeroSized literal".into());
            }
            if bytes.len() != size {
                return Err(format!(
                    "payload enum constant byte length {} disagrees with layout size {size}",
                    bytes.len()
                ));
            }
            if !rodata_adt_variant_is_heap_free_owned(ty, bytes) {
                return Err("payload enum constant must select a heap-free owned variant".into());
            }
            Ok(())
        }
        (Ty::AdtEnum(_), _) => {
            Err("payload enum constant must use ZeroSized or RodataBytes literal".into())
        }
        (Ty::RecAdt { defn, .. }, ConstLit::RodataBytes { bytes })
            if matches!(&**defn, Ty::AdtEnum(_)) =>
        {
            if !rodata_adt_variant_is_heap_free_owned(ty, bytes) {
                return Err(
                    "recursive payload enum constant must select a heap-free variant".into()
                );
            }
            Ok(())
        }
        (Ty::RecAdt { .. } | Ty::RecSelf { .. }, _) => {
            Err("recursive struct constants are unsupported".into())
        }
        (Ty::Array { elem, .. }, ConstLit::RodataBytes { bytes }) => {
            if !elem.is_supported_v2_data() {
                return Err(format!("unsupported element type {elem:?} in array constant"));
            }
            let Some((expected_size, _)) = ty.v2_layout() else {
                return Err(format!("array constant type {ty:?} lacks layout"));
            };
            if bytes.len() != expected_size {
                return Err(format!(
                    "array constant byte length {} disagrees with layout size {expected_size}",
                    bytes.len()
                ));
            }
            Ok(())
        }
        (
            Ty::Ref { mutability: Mutability::Shared, pointee },
            ConstLit::StrArrayRef { strings },
        ) => match &**pointee {
            Ty::Array { elem, len }
                if matches!(
                    &**elem,
                    Ty::Ref { mutability: Mutability::Shared, pointee: p } if **p == Ty::Str
                ) && *len == strings.len() =>
            {
                for s in strings {
                    if std::str::from_utf8(s).is_err() {
                        return Err("str array ref constant contains non-UTF-8 bytes".into());
                    }
                }
                Ok(())
            }
            _ => Err(format!("str array ref constant has unsupported type {ty:?}")),
        },
        (
            Ty::Ref { mutability: Mutability::Shared, pointee }
            | Ty::RawPtr { mutability: Mutability::Shared, pointee },
            ConstLit::RodataRef { bytes, align_log2, offset_bytes, slice_len },
        ) => match (&**pointee, slice_len) {
            (Ty::Slice { elem }, Some(len)) if matches!(&**elem, Ty::Int(_)) => {
                let Some((elem_size, elem_align_log2)) = elem.v2_layout() else {
                    return Err(format!("slice element type {elem:?} lacks layout"));
                };
                let slice_bytes = len
                    .checked_mul(elem_size)
                    .ok_or_else(|| "rodata slice byte size overflow".to_string())?;
                let end = offset_bytes
                    .checked_add(slice_bytes)
                    .ok_or_else(|| "rodata slice offset overflow".to_string())?;
                if end > bytes.len() {
                    return Err(format!(
                        "rodata slice range [{offset_bytes}..{end}) exceeds rodata size {}",
                        bytes.len()
                    ));
                }
                let align_bytes = 1usize.checked_shl(elem_align_log2).unwrap_or(usize::MAX);
                if *align_log2 < elem_align_log2 || *offset_bytes % align_bytes != 0 {
                    return Err("rodata slice reference is misaligned".into());
                }
                Ok(())
            }
            (Ty::Str, Some(len))
                if matches!(ty, Ty::Ref { mutability: Mutability::Shared, .. }) =>
            {
                let max_bytes = 1usize << 63;
                if bytes.len() >= max_bytes || *align_log2 > 29 || *len >= max_bytes {
                    return Err(
                        "rodata str allocation or length exceeds size or alignment limit".into()
                    );
                }
                let end = offset_bytes
                    .checked_add(*len)
                    .ok_or_else(|| "rodata str offset overflow".to_string())?;
                if end > bytes.len() {
                    return Err(format!(
                        "rodata str range [{offset_bytes}..{end}) exceeds rodata size {}",
                        bytes.len()
                    ));
                }
                let mut raw_bytes = Vec::with_capacity(*len);
                for byte in &bytes[*offset_bytes..end] {
                    match byte {
                        RodataByte::Init { byte } => raw_bytes.push(*byte),
                        RodataByte::Uninit => {
                            return Err("uninitialized byte in rodata &str constant".into());
                        }
                    }
                }
                std::str::from_utf8(&raw_bytes)
                    .map_err(|_| "non-UTF-8 rodata &str constant is unsupported".to_string())?;
                Ok(())
            }
            (pt, None) => {
                let Some((pt_size, pt_align_log2)) = pt.v2_layout() else {
                    return Err(format!("rodata pointee type {pt:?} lacks layout"));
                };
                let end = offset_bytes
                    .checked_add(pt_size)
                    .ok_or_else(|| "rodata pointer offset overflow".to_string())?;
                if end > bytes.len() {
                    return Err(format!(
                        "rodata pointer range [{offset_bytes}..{end}) exceeds rodata size {}",
                        bytes.len()
                    ));
                }
                let is_ref = matches!(ty, Ty::Ref { .. });
                let ok_adt =
                    is_ref && rodata_adt_variant_is_heap_free_owned(pt, &bytes[*offset_bytes..end]);
                if !pt.is_supported_v2_data() && !ok_adt {
                    return Err(format!(
                        "unsupported rodata reference pointee {pointee:?} \
                         / slice_len {slice_len:?}"
                    ));
                }
                let align_bytes = 1usize.checked_shl(pt_align_log2).unwrap_or(usize::MAX);
                if *align_log2 < pt_align_log2 || *offset_bytes % align_bytes != 0 {
                    return Err("rodata pointer is misaligned".into());
                }
                Ok(())
            }
            _ => Err(format!(
                "unsupported rodata reference pointee {pointee:?} / slice_len {slice_len:?}"
            )),
        },
        (
            Ty::Array { .. }
            | Ty::Tuple { .. }
            | Ty::Ref { .. }
            | Ty::RawPtr { .. }
            | Ty::Slice { .. }
            | Ty::Str
            | Ty::FmtFormatter
            | Ty::Vec { .. }
            | Ty::Box { .. }
            | Ty::RangeTo { .. }
            | Ty::RangeFrom { .. }
            | Ty::Range { .. }
            | Ty::Option { .. }
            | Ty::DynTrait { .. }
            | Ty::DynMetadata { .. }
            | Ty::UnsafeCell { .. }
            | Ty::Atomic { .. },
            _,
        ) => Err(format!("constants of compound/pointer type {ty:?} are unsupported")),
        (Ty::Enum(ety), lit) => match (ety.tag_repr, lit) {
            (EnumTagRepr::ZeroSized, ConstLit::ZeroSized) => Ok(()),
            (EnumTagRepr::ZeroSized, _) => {
                Err("zero-sized constant must use ZeroSized literal".into())
            }
            (EnumTagRepr::Scalar(_), ConstLit::ZeroSized) => {
                Err("ZeroSized constant requires unit or zero-sized enum type".into())
            }
            (EnumTagRepr::Scalar(tag), ConstLit::Scalar { bits }) => {
                if *bits > tag.width.mask() {
                    return Err(format!(
                        "enum tag constant {bits:#x} exceeds {}-bit tag width",
                        tag.width.bits()
                    ));
                }
                let discr = tag_bits_to_discr_bits(tag, ety.discr().width, *bits);
                if !ety.discriminants.contains(&discr) {
                    return Err(format!(
                        "enum tag constant {bits:#x} does not match any declared variant"
                    ));
                }
                Ok(())
            }
            (EnumTagRepr::Scalar(_), _) => {
                Err("scalar enum constant must use Scalar literal".into())
            }
        },
    }
}
