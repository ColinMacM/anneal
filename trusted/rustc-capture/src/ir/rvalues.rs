// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use serde::Serialize;

use super::types::{ConstLit, IntTy, IntWidth, Mutability, Ty};

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PlaceElem {
    Deref,
    Field { index: usize, ty: Ty },
    ConstantIndex { offset: usize, min_length: usize, from_end: bool },
    Subslice {
        from: usize,
        to: usize,
        from_end: bool,
    },
    Downcast { variant_idx: usize },
    Index { local: u32 },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Place {
    pub local: u32,
    pub projection: Vec<PlaceElem>,
}

impl Place {
    pub(super) fn for_each_ty(&self, f: &mut dyn FnMut(&Ty)) {
        for elem in &self.projection {
            if let PlaceElem::Field { ty, .. } = elem {
                f(ty);
            }
        }
    }

    pub(super) fn ast_nodes(&self) -> usize {
        1 + self
            .projection
            .iter()
            .map(|elem| match elem {
                PlaceElem::Deref
                | PlaceElem::ConstantIndex { .. }
                | PlaceElem::Subslice { .. }
                | PlaceElem::Downcast { .. }
                | PlaceElem::Index { .. } => 1,
                PlaceElem::Field { ty, .. } => 1 + ty.ast_nodes(),
            })
            .sum::<usize>()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Operand {
    Copy { local: u32 },
    Move { local: u32 },
    CopyPlace { place: Place },
    MovePlace { place: Place },
    Constant { ty: Ty, lit: ConstLit },
}

impl Operand {
    pub(super) fn for_each_ty(&self, f: &mut dyn FnMut(&Ty)) {
        match self {
            Self::Copy { .. } | Self::Move { .. } => {}
            Self::CopyPlace { place } | Self::MovePlace { place } => place.for_each_ty(f),
            Self::Constant { ty, .. } => f(ty),
        }
    }

    pub fn is_profile_v2(&self) -> bool {
        match self {
            Self::CopyPlace { .. } | Self::MovePlace { .. } => true,
            Self::Copy { .. } | Self::Move { .. } => false,
            Self::Constant { ty, lit } => {
                ty.is_profile_v2() || !matches!(lit, ConstLit::ZeroSized | ConstLit::Scalar { .. })
            }
        }
    }

    pub(super) fn ast_nodes(&self) -> usize {
        match self {
            Self::Copy { .. } | Self::Move { .. } => 1,
            Self::CopyPlace { place } | Self::MovePlace { place } => 1 + place.ast_nodes(),
            Self::Constant { ty, .. } => 1 + ty.ast_nodes(),
        }
    }
}

/// Admitted MIR unary operators (`rustc_middle::mir::UnOp`): "The `!`
/// operator for logical inversion", "The `-` operator for negation", and
/// `PtrMetadata`, which "Gets the metadata `M` from a
/// `*const`/`*mut`/`&`/`&mut` to `impl Pointee<Metadata = M>`" ("a `()`
/// from `*const i32`, a `usize` from `&mut [u8]`"), matching
/// `Trusted.MirAst.UnOp`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1603-L1617
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum UnOp {
    Not,
    Neg,
    PtrMetadata,
}

/// Admitted MIR cast kinds (`rustc_middle::mir::CastKind::IntToInt`,
/// `PtrToPtr`, `PointerWithExposedProvenance` as `IntToPtr`, and
/// `PointerExposeProvenance` as `PtrToInt`), matching
/// `Trusted.MirAst.CastKind`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1491-L1532
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CastKind {
    IntToInt,
    PtrToPtr,
    IntToPtr,
    /// `CastKind::PointerExposeProvenance` ("Cast a pointer to an integer,
    /// exposing its provenance."). [`check_cast_types_for_mode`] admits thin
    /// raw pointers (`*const T` / `*mut T` with sized `T`) to any integer type.
    PtrToInt,
    Unsize,
    /// The `*const P` that `ElaborateBoxDerefs` builds for a `*b` dereference
    /// (`extract::try_peel_box_raw_ptr_transmute`). Internal to capture:
    /// `extract::promote_box_as_ref` rewrites the admitted uses to `BoxAsRef`,
    /// and `check_cast_types` refuses any that remain, because a body with a
    /// `Box` and a raw-pointer local mixes references and raw pointers. It is
    /// never rendered to Lean.
    // RUSTC-WORKAROUND(#4367): exists only for rustc 1.98's `Box` deref
    // lowering.
    BoxAsRawPtr,
    BoxAsRef,
    /// `CastKind::Transmute` ("Reinterpret the bits of the input as a
    /// different type."). [`check_cast_types`] admits equal-size plain data
    /// types (`Ty::is_transmute_data_v2`), same-width raw pointers (excluding
    /// `*const` to `*mut`), same-extent shared references, and `CoerceShared`
    /// struct reborrows (`is_coerce_shared_struct_pair_v2`), matching
    /// `Trusted.MirSemantics.isBitsTransmutePairV2`,
    /// `Trusted.MirSemantics.isSharedRefTransmutePairV2`, and
    /// `Trusted.MirSemantics.isCoerceSharedStructPairV2`.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1515-L1519
    Transmute,
    /// `PointerCoercion::UnsafeFnPointer`: widens a safe `fn(...) -> ...`
    /// pointer into an `unsafe fn(...) -> ...` pointer with identical runtime
    /// value and provenance.
    UnsafeFnPointer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum BinOp {
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    ShlUnchecked,
    Shr,
    ShrUnchecked,
    Add,
    Sub,
    Mul,
    AddUnchecked,
    SubUnchecked,
    MulUnchecked,
    Div,
    Rem,
    AddWithOverflow,
    SubWithOverflow,
    MulWithOverflow,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Cmp,
    Offset,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Rvalue {
    Use {
        operand: Operand,
        with_retag: bool,
    },
    UseRetag {
        operand: Operand,
    },
    Binary {
        op: BinOp,
        left: Operand,
        right: Operand,
    },
    Unary {
        op: UnOp,
        operand: Operand,
    },
    Cast {
        cast_kind: CastKind,
        operand: Operand,
        ty: Ty,
    },
    Discriminant {
        place: Place,
    },
    Ref {
        mutability: Mutability,
        place: Place,
    },
    AddressOf {
        mutability: Mutability,
        place: Place,
    },
    FakeAddressOf {
        place: Place,
    },
    AggregateTuple {
        fields: Vec<Operand>,
    },
    AggregateArray {
        elem_ty: Ty,
        elems: Vec<Operand>,
    },
    AggregateStruct {
        ty: Ty,
        fields: Vec<Operand>,
    },
    AggregateUnion {
        union_ty: Ty,
        field_idx: usize,
        val: Operand,
    },
    AggregateRawPtr {
        pointee_ty: Ty,
        mutability: Mutability,
        data_ptr: Operand,
        meta: Operand,
    },
    Repeat {
        operand: Operand,
        elem_ty: Ty,
        count: usize,
    },
    AggregateRangeTo {
        elem_ty: Ty,
        end: Operand,
    },
    AggregateRangeFrom {
        elem_ty: Ty,
        start: Operand,
    },
    AggregateRange {
        elem_ty: Ty,
        start: Operand,
        end: Operand,
    },
    AggregateOption {
        variant_idx: usize,
        inner_ty: Ty,
        payload: Option<Box<Operand>>,
    },
    AggregateOrdering {
        tag_bits: u8,
    },
    /// Variant `variant_idx` of the payload enum `ty`
    /// (`Trusted.MirAst.Rvalue.aggregateAdtEnum`), with its fields in
    /// `FieldIdx` order, or of the fieldless enum `ty` (`Ty::Enum`), with no
    /// fields.
    AggregateAdtEnum {
        ty: Ty,
        variant_idx: usize,
        fields: Vec<Operand>,
    },
    /// `PointerCoercion::ReifyFnPointer`: reifies a crate-local `FnDef`
    /// operand into a callable non-null `FnPtr` carrying reserved symbolic
    /// provenance for `Program::bodies[callee]`.
    ReifyFnPtr {
        callee: usize,
        operand: Operand,
        ty: Ty,
    },
}

impl Rvalue {
    pub(super) fn ast_nodes(&self) -> usize {
        match self {
            Self::Use { operand, .. }
            | Self::UseRetag { operand }
            | Self::Unary { operand, .. } => 1 + operand.ast_nodes(),
            Self::Binary { left, right, .. } => 1 + left.ast_nodes() + right.ast_nodes(),
            Self::Cast { operand, ty, .. } => 1 + operand.ast_nodes() + ty.ast_nodes(),
            Self::Discriminant { place } => 1 + place.ast_nodes(),
            Self::Ref { place, .. }
            | Self::AddressOf { place, .. }
            | Self::FakeAddressOf { place } => 1 + place.ast_nodes(),
            Self::AggregateTuple { fields } => {
                1 + fields.iter().map(Operand::ast_nodes).sum::<usize>()
            }
            Self::AggregateArray { elem_ty, elems } => {
                1 + elem_ty.ast_nodes() + elems.iter().map(Operand::ast_nodes).sum::<usize>()
            }
            Self::Repeat { elem_ty, operand, .. } => 1 + elem_ty.ast_nodes() + operand.ast_nodes(),
            Self::AggregateRangeTo { elem_ty, end } => 1 + elem_ty.ast_nodes() + end.ast_nodes(),
            Self::AggregateRangeFrom { elem_ty, start } => {
                1 + elem_ty.ast_nodes() + start.ast_nodes()
            }
            Self::AggregateRange { elem_ty, start, end } => {
                1 + elem_ty.ast_nodes() + start.ast_nodes() + end.ast_nodes()
            }
            Self::AggregateOrdering { .. } => 1,
            Self::AggregateStruct { ty, fields } => {
                1 + ty.ast_nodes() + fields.iter().map(Operand::ast_nodes).sum::<usize>()
            }
            Self::AggregateUnion { union_ty, val, .. } => {
                1 + union_ty.ast_nodes() + val.ast_nodes()
            }
            Self::AggregateRawPtr { pointee_ty, data_ptr, meta, .. } => {
                1 + pointee_ty.ast_nodes() + data_ptr.ast_nodes() + meta.ast_nodes()
            }
            Self::AggregateOption { inner_ty, payload, .. } => {
                1 + inner_ty.ast_nodes() + payload.as_ref().map_or(0, |op| op.ast_nodes())
            }
            Self::AggregateAdtEnum { ty, fields, .. } => {
                1 + ty.ast_nodes() + fields.iter().map(Operand::ast_nodes).sum::<usize>()
            }
            Self::ReifyFnPtr { operand, ty, .. } => 1 + operand.ast_nodes() + ty.ast_nodes(),
        }
    }

    pub(crate) fn try_visit_fn_ptr_callees_mut<E>(
        &mut self,
        f: &mut impl FnMut(&mut usize) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::Use { operand, .. }
            | Self::UseRetag { operand }
            | Self::Unary { operand, .. }
            | Self::Cast { operand, .. }
            | Self::Repeat { operand, .. }
            | Self::AggregateRangeTo { end: operand, .. }
            | Self::AggregateRangeFrom { start: operand, .. }
            | Self::AggregateUnion { val: operand, .. } => {
                operand.try_visit_fn_ptr_callees_mut(f)
            }
            Self::ReifyFnPtr { callee, operand, .. } => {
                f(callee)?;
                operand.try_visit_fn_ptr_callees_mut(f)
            }
            Self::Binary { left, right, .. }
            | Self::AggregateRange { start: left, end: right, .. }
            | Self::AggregateRawPtr { data_ptr: left, meta: right, .. } => {
                left.try_visit_fn_ptr_callees_mut(f)?;
                right.try_visit_fn_ptr_callees_mut(f)
            }
            Self::AggregateTuple { fields: ops }
            | Self::AggregateArray { elems: ops, .. }
            | Self::AggregateStruct { fields: ops, .. }
            | Self::AggregateAdtEnum { fields: ops, .. } => {
                for op in ops {
                    op.try_visit_fn_ptr_callees_mut(f)?;
                }
                Ok(())
            }
            Self::AggregateOption { payload, .. } => {
                if let Some(op) = payload {
                    op.try_visit_fn_ptr_callees_mut(f)?;
                }
                Ok(())
            }
            Self::Discriminant { .. }
            | Self::Ref { .. }
            | Self::AddressOf { .. }
            | Self::FakeAddressOf { .. }
            | Self::AggregateOrdering { .. } => Ok(()),
        }
    }

    pub(crate) fn for_each_fn_ptr_callee(&self, f: &mut impl FnMut(usize)) {
        match self {
            Self::Use { operand, .. }
            | Self::UseRetag { operand }
            | Self::Unary { operand, .. }
            | Self::Cast { operand, .. }
            | Self::Repeat { operand, .. }
            | Self::AggregateRangeTo { end: operand, .. }
            | Self::AggregateRangeFrom { start: operand, .. }
            | Self::AggregateUnion { val: operand, .. } => operand.for_each_fn_ptr_callee(f),
            Self::ReifyFnPtr { callee, operand, .. } => {
                f(*callee);
                operand.for_each_fn_ptr_callee(f);
            }
            Self::Binary { left, right, .. }
            | Self::AggregateRange { start: left, end: right, .. }
            | Self::AggregateRawPtr { data_ptr: left, meta: right, .. } => {
                left.for_each_fn_ptr_callee(f);
                right.for_each_fn_ptr_callee(f);
            }
            Self::AggregateTuple { fields: ops }
            | Self::AggregateArray { elems: ops, .. }
            | Self::AggregateStruct { fields: ops, .. }
            | Self::AggregateAdtEnum { fields: ops, .. } => {
                for op in ops {
                    op.for_each_fn_ptr_callee(f);
                }
            }
            Self::AggregateOption { payload, .. } => {
                if let Some(op) = payload {
                    op.for_each_fn_ptr_callee(f);
                }
            }
            Self::Discriminant { .. }
            | Self::Ref { .. }
            | Self::AddressOf { .. }
            | Self::FakeAddressOf { .. }
            | Self::AggregateOrdering { .. } => {}
        }
    }
}

impl Operand {
    pub(crate) fn try_visit_fn_ptr_callees_mut<E>(
        &mut self,
        f: &mut impl FnMut(&mut usize) -> Result<(), E>,
    ) -> Result<(), E> {
        if let Self::Constant { lit: ConstLit::FnPtr { callee }, .. } = self {
            f(callee)?;
        }
        Ok(())
    }

    pub(crate) fn for_each_fn_ptr_callee(&self, f: &mut impl FnMut(usize)) {
        if let Self::Constant { lit: ConstLit::FnPtr { callee }, .. } = self {
            f(*callee);
        }
    }
}

impl Statement {
    pub(crate) fn try_visit_fn_ptr_callees_mut<E>(
        &mut self,
        f: &mut impl FnMut(&mut usize) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::Assign { value, .. } | Self::AssignPlace { value, .. } => {
                value.try_visit_fn_ptr_callees_mut(f)
            }
            Self::IntrinsicAssume { cond } => cond.try_visit_fn_ptr_callees_mut(f),
            Self::IntrinsicCopyNonoverlapping { src, dst, count, .. } => {
                src.try_visit_fn_ptr_callees_mut(f)?;
                dst.try_visit_fn_ptr_callees_mut(f)?;
                count.try_visit_fn_ptr_callees_mut(f)
            }
            Self::StorageLive { .. }
            | Self::StorageDead { .. }
            | Self::PlaceMention { .. }
            | Self::PlaceMentionPlace { .. }
            | Self::SetDiscriminant { .. }
            | Self::Nop => Ok(()),
        }
    }

    pub(crate) fn for_each_fn_ptr_callee(&self, f: &mut impl FnMut(usize)) {
        match self {
            Self::Assign { value, .. } | Self::AssignPlace { value, .. } => {
                value.for_each_fn_ptr_callee(f);
            }
            Self::IntrinsicAssume { cond } => cond.for_each_fn_ptr_callee(f),
            Self::IntrinsicCopyNonoverlapping { src, dst, count, .. } => {
                src.for_each_fn_ptr_callee(f);
                dst.for_each_fn_ptr_callee(f);
                count.for_each_fn_ptr_callee(f);
            }
            Self::StorageLive { .. }
            | Self::StorageDead { .. }
            | Self::PlaceMention { .. }
            | Self::PlaceMentionPlace { .. }
            | Self::SetDiscriminant { .. }
            | Self::Nop => {}
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Statement {
    Assign {
        local: u32,
        value: Rvalue,
    },
    AssignPlace {
        place: Place,
        value: Rvalue,
    },
    StorageLive {
        local: u32,
    },
    StorageDead {
        local: u32,
    },
    PlaceMention {
        local: u32,
    },
    /// A `PlaceMention` of a place with at least one projection
    /// (`Trusted.MirAst.StatementKind.placeMention`), such as the
    /// `PlaceMention((*_2).3)` that `let _ = (*p).f;` or `match (*p).f { .. }`
    /// emits. Computing the place reads every dereferenced pointer and
    /// index local and must stay in bounds, so it is not a no-op;
    /// `Trusted.MirSemantics.evalStatementV2` evaluates it as a non-moving
    /// read and discards the value. [`super::Body::try_new`] checks the place
    /// as a read operand.
    PlaceMentionPlace {
        place: Place,
    },
    /// `StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(cond))`
    /// (`Trusted.MirAst.StatementKind.intrinsicAssume`). Evaluates
    /// `cond: bool`; if `true`, execution continues with no state change other
    /// than any move of `cond`; if `false` (or uninitialized), execution
    /// faults with `.undefined`.
    IntrinsicAssume { cond: Operand },
    /// `StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping)`
    /// (`Trusted.MirAst.StatementKind.intrinsicCopyNonoverlapping`). Copies
    /// `count * size_of::<elem>()` untyped bytes from `src: *const elem` to
    /// `dst: *mut elem`, reusing `execPtrCopyNonoverlapping`.
    IntrinsicCopyNonoverlapping {
        elem: Ty,
        src: Operand,
        dst: Operand,
        count: Operand,
    },
    /// `StatementKind::SetDiscriminant { place, variant_index }`
    /// (`Trusted.MirAst.StatementKind.setDiscriminant`). Sets the discriminant
    /// of the enum at `place` to `variant_idx`, writing the tag scalar bytes
    /// for tagged variants or validating the implicit tag for untagged niche
    /// and single-variant layouts (`rustc_const_eval`'s `write_discriminant`).
    SetDiscriminant {
        place: Place,
        variant_idx: usize,
    },
    Nop,
}

impl Statement {
    pub(super) fn ast_nodes(&self) -> usize {
        match self {
            Self::Assign { value, .. } => 1 + value.ast_nodes(),
            Self::AssignPlace { place, value } => 1 + place.ast_nodes() + value.ast_nodes(),
            Self::PlaceMentionPlace { place } => 1 + place.ast_nodes(),
            Self::IntrinsicAssume { cond } => 1 + cond.ast_nodes(),
            Self::IntrinsicCopyNonoverlapping {
                elem,
                src,
                dst,
                count,
            } => 1 + elem.ast_nodes() + src.ast_nodes() + dst.ast_nodes() + count.ast_nodes(),
            Self::SetDiscriminant { place, .. } => 1 + place.ast_nodes(),
            Self::StorageLive { .. }
            | Self::StorageDead { .. }
            | Self::PlaceMention { .. }
            | Self::Nop => 1,
        }
    }
}

/// Check static operand and destination typing for [`Rvalue::Binary`], matching
/// `Trusted.MirSemantics.evalBinOp`, `evalFloatBinOp`, and `writePlace`.
/// [`check_binary_types`] under aliasing mode `mode`. Profile v3 Tree Borrows
/// additionally admits `==` and `!=` on two thin raw pointers of the same type
/// (`Trusted.MirSemantics.evalRawPtrEqRvalueTb`), which the sysroot slice
/// iterators compare. Pointer comparisons are decided only where the model
/// determines the addresses (both in one allocation, or both without one) and
/// fail closed otherwise.
pub(super) fn check_binary_types_for_mode(
    op: BinOp,
    l_ty: &Ty,
    r_ty: &Ty,
    dst_ty: &Ty,
    mode: AliasingMode,
) -> Result<(), String> {
    if mode == AliasingMode::TreeBorrowsV3
        && matches!(op, BinOp::Eq | BinOp::Ne)
        && l_ty == r_ty
        && matches!(l_ty, Ty::RawPtr { pointee, .. } if pointee.is_sized())
        && *dst_ty == Ty::Bool
    {
        return Ok(());
    }
    check_binary_types(op, l_ty, r_ty, dst_ty)
}

pub(super) fn check_binary_types(
    op: BinOp,
    l_ty: &Ty,
    r_ty: &Ty,
    dst_ty: &Ty,
) -> Result<(), String> {
    match op {
        BinOp::Shl | BinOp::ShlUnchecked | BinOp::Shr | BinOp::ShrUnchecked => match (l_ty, r_ty) {
            (Ty::Int(l_ity), Ty::Int(_)) if *dst_ty == Ty::Int(*l_ity) => Ok(()),
            _ => Err(format!(
                "invalid shift operand or destination types: ({l_ty:?}, {r_ty:?}) -> {dst_ty:?}"
            )),
        },
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::AddUnchecked
        | BinOp::SubUnchecked
        | BinOp::MulUnchecked
        | BinOp::Div
        | BinOp::Rem => match (l_ty, r_ty) {
            (Ty::Int(l_ity), Ty::Int(r_ity)) if l_ity == r_ity && *dst_ty == Ty::Int(*l_ity) => {
                Ok(())
            }
            _ => Err(format!(
                "invalid arithmetic operand or destination types for {op:?}: \
                 ({l_ty:?}, {r_ty:?}) -> {dst_ty:?}"
            )),
        },
        BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow => {
            match (l_ty, r_ty) {
                (Ty::Int(l_ity), Ty::Int(r_ity))
                    if l_ity == r_ity && *dst_ty == Ty::OverflowPair(*l_ity) =>
                {
                    Ok(())
                }
                _ => Err(format!(
                    "invalid overflowing arithmetic types for {op:?}: \
                     ({l_ty:?}, {r_ty:?}) -> {dst_ty:?}"
                )),
            }
        }
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => match (l_ty, r_ty) {
            (Ty::Int(l_ity), Ty::Int(r_ity)) if l_ity == r_ity && *dst_ty == Ty::Int(*l_ity) => {
                Ok(())
            }
            (Ty::Bool, Ty::Bool) if *dst_ty == Ty::Bool => Ok(()),
            _ => Err(format!(
                "invalid bitwise operand or destination types for {op:?}: \
                 ({l_ty:?}, {r_ty:?}) -> {dst_ty:?}"
            )),
        },
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            if l_ty == r_ty
                && matches!(l_ty, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Float { .. } | Ty::FnPtr { .. })
                && *dst_ty == Ty::Bool
            {
                Ok(())
            } else {
                Err(format!(
                    "invalid comparison operand or destination types for {op:?}: \
                     ({l_ty:?}, {r_ty:?}) -> {dst_ty:?}"
                ))
            }
        }
        // `BinOp::Cmp` "is supported only on the integer types and `char`,
        // always returning [`rustc_hir::LangItem::OrderingEnum`]".
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1697-L1706
        BinOp::Cmp => {
            if l_ty == r_ty && matches!(l_ty, Ty::Int(_) | Ty::Char) && *dst_ty == Ty::Ordering {
                Ok(())
            } else {
                Err(format!(
                    "invalid three-way comparison types: ({l_ty:?}, {r_ty:?}) -> {dst_ty:?}"
                ))
            }
        }
        // `BinOp::Offset` accepts an `isize` or `usize` element count
        // ("This uses the same type as `right`, which can be `isize` or
        // `usize`.").
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/operator.rs#L321-L342
        BinOp::Offset => match (l_ty, r_ty) {
            (Ty::RawPtr { pointee, .. }, Ty::Int(IntTy { width: IntWidth::Isize, .. }))
                if pointee.is_sized() && dst_ty == l_ty =>
            {
                Ok(())
            }
            _ => Err(format!("invalid pointer offset types: ({l_ty:?}, {r_ty:?}) -> {dst_ty:?}")),
        },
    }
}

/// Check static operand and destination typing for [`Rvalue::Unary`], matching
/// `Trusted.MirSemantics.evalUnOp`, `evalFloatUnOp`, and `UnOp.ptrMetadata`.
pub(super) fn check_unary_types(op: UnOp, op_ty: &Ty, dst_ty: &Ty) -> Result<(), String> {
    if op == UnOp::PtrMetadata {
        return match op_ty {
            Ty::Ref { pointee, .. } => match &**pointee {
                Ty::Slice { .. } | Ty::Str
                    if *dst_ty
                        == Ty::Int(IntTy {
                            width: IntWidth::Isize,
                            signed: false,
                        }) =>
                {
                    Ok(())
                }
                Ty::DynTrait { trait_id }
                    if *dst_ty == Ty::DynMetadata { trait_id: *trait_id } =>
                {
                    Ok(())
                }
                pt if pt.is_sized() && *dst_ty == Ty::Unit => Ok(()),
                _ => Err(format!("invalid PtrMetadata destination {dst_ty:?} for {op_ty:?}")),
            },
            Ty::RawPtr { pointee, .. } => match &**pointee {
                // A raw `str` pointer's metadata is its byte length, like a
                // raw slice pointer's element count; neither read validates
                // the target (`Trusted.MirSemantics.evalRvalueV2`).
                Ty::Slice { .. } | Ty::Str
                    if *dst_ty == Ty::Int(IntTy { width: IntWidth::Isize, signed: false }) =>
                {
                    Ok(())
                }
                Ty::DynTrait { trait_id }
                    if *dst_ty == Ty::DynMetadata { trait_id: *trait_id } =>
                {
                    Ok(())
                }
                pt if pt.is_sized() && *dst_ty == Ty::Unit => Ok(()),
                _ => Err(format!("invalid PtrMetadata destination {dst_ty:?} for {op_ty:?}")),
            },
            _ => Err(format!("invalid PtrMetadata operand type {op_ty:?}")),
        };
    }
    if op_ty != dst_ty {
        return Err("unary rvalue operand type disagrees with destination local".into());
    }
    match (op, op_ty) {
        (UnOp::Not, Ty::Bool | Ty::Int(_)) => Ok(()),
        (UnOp::Neg, Ty::Int(IntTy { signed: true, .. }) | Ty::Float { .. }) => Ok(()),
        _ => Err(format!("invalid unary operator {op:?} for type {op_ty:?}")),
    }
}

/// Refuse a pointer to an overflow pair `(T, bool)`, which must stay a
/// non-addressable local (see [`Ty::is_supported_v2_local`]).
/// [`super::body::validate_local_tys`] already refuses every local typed as
/// such a pointer; this check names the cause at the rvalue or cast.
pub(super) fn refuse_overflow_pair_pointee(pointee: &Ty, what: &str) -> Result<(), String> {
    if matches!(pointee, Ty::OverflowPair(_)) {
        return Err(format!(
            "{what} to an overflow pair `(T, bool)` is unsupported: its \
             `#[repr(Rust)]` tuple layout is unchecked, so overflow pairs are not addressable"
        ));
    }
    Ok(())
}

/// Aliasing validation mode for MIR capture (`NoAliasingV2` is the default
/// Profile v2 fail-closed mode; `TreeBorrowsV3` is opt-in experimental
/// Profile v3 permitting mixed ref/raw-pointer locals, `*const -> *mut` casts,
/// `&*raw`, and `&raw *ref` for `MirProfileV3Tb`; `ConcurrentV2` is opt-in
/// Profile v2 weak-memory concurrent mode permitting `UnsafeCell<T>`,
/// `Atomic<T>`, `Ordering`, and confined raw pointers).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum AliasingMode {
    #[default]
    NoAliasingV2,
    TreeBorrowsV3,
    ConcurrentV2,
}

/// Return `true` when `src_field` may be coerced to `dst_field` inside a
/// `CoerceShared` struct reborrow
/// (`Trusted.MirSemantics.isCoerceSharedFieldPairV2`): downgrading `&mut T`
/// to `&T` with identical pointee `T`, keeping `&T` identical, recursing on
/// matching-layout structs, or keeping an identical `is_transmute_data_v2`
/// field. Never upgrades `&T` to `&mut T` or changes pointees.
fn is_coerce_shared_field_pair_v2(src_field: &Ty, dst_field: &Ty) -> bool {
    match (src_field, dst_field) {
        (
            Ty::Ref {
                mutability: Mutability::Mut,
                pointee: sp,
            },
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: dp,
            },
        ) => {
            sp == dp
                && src_field.is_ptr_or_ref_struct_field_v2()
                && dst_field.is_ptr_or_ref_struct_field_v2()
        }
        (
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: sp,
            },
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: dp,
            },
        ) => sp == dp && src_field.is_ptr_or_ref_struct_field_v2(),
        (Ty::Struct(s), Ty::Struct(d)) => {
            s.layout().size() == d.layout().size()
                && s.layout().align_log2() == d.layout().align_log2()
                && s.layout().field_offsets().len() == s.fields().len()
                && s.layout().field_offsets() == d.layout().field_offsets()
                && s.fields().len() == d.fields().len()
                && s.fields()
                    .iter()
                    .zip(d.fields().iter())
                    .all(|(sf, df)| is_coerce_shared_field_pair_v2(sf, df))
        }
        (s, d) => s == d && s.is_transmute_data_v2(),
    }
}

/// Return `true` when `src` and `dst` are matching-layout reference-bearing
/// structs related by `core::marker::CoerceShared`
/// (`Trusted.MirSemantics.isCoerceSharedStructPairV2`): each field downgrades
/// `&mut T` to `&T` (identical pointee `T`), preserves `&T`, recurses on a
/// matching-layout struct, or keeps an identical plain-data field at the exact
/// same byte offset. Excludes raw pointers and heap handles.
pub(crate) fn is_coerce_shared_struct_pair_v2(src: &Ty, dst: &Ty) -> bool {
    let (Ty::Struct(s), Ty::Struct(d)) = (src, dst) else {
        return false;
    };
    src.has_ref_v2()
        && dst.has_ref_v2()
        && !src.has_raw_ptr_v2()
        && !dst.has_raw_ptr_v2()
        && !src.has_heap_handle_v2()
        && !dst.has_heap_handle_v2()
        && s.layout().size() == d.layout().size()
        && s.layout().align_log2() == d.layout().align_log2()
        && s.layout().field_offsets().len() == s.fields().len()
        && s.layout().field_offsets() == d.layout().field_offsets()
        && s.fields().len() == d.fields().len()
        && s.fields()
            .iter()
            .zip(d.fields().iter())
            .all(|(sf, df)| is_coerce_shared_field_pair_v2(sf, df))
}

/// Check static source, target, and destination typing for [`Rvalue::Cast`].
///
/// `IntToInt` matches `cast_from_int_like` ("can take 'int-like' input type
/// (basically everything with a scalar layout) to int/float/char types",
/// where `ty::Char` executes `u8::try_from(v).unwrap().into()`) and
/// `Trusted.MirSemantics.castTypesValid` / `evalIntToIntCast`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/cast.rs#L258-L312
///
/// `PtrToPtr` matches `ptr_to_ptr` ("Thin or wide pointer that just has the
/// ptr kind of target type changed" plus wide-to-thin metadata drop to a sized
/// target), admitting only raw-pointer sources with both pointees sized, two
/// slices with admitted sized element types (preserving `(ptr, len)` verbatim
/// without rescaling `len`), or a slice wide pointer with a sized element cast
/// to a sized pointee, and never a `*const T` to `*mut T` cast, mirroring
/// `Trusted.MirSemantics.evalPtrToPtrCastV2`:
/// Profile v2 models no aliasing rules, and that cast is how a body could
/// write to an immutable binding. Reference sources stay
/// refused: upstream says "reference-to-raw-ptr casts are translated into
/// `&raw mut/const *r`, i.e., they are not actually casts", and such a body
/// would mix reference and non-fake raw-pointer locals, which
/// [`super::validate_local_tys_with_exemptions`] refuses. `IntToPtr`
/// (`PointerWithExposedProvenance`) admits any integer source and a sized
/// raw-pointer target, matching `pointer_with_exposed_provenance_cast`
/// ("First cast to usize."). `PtrToInt` (`PointerExposeProvenance`) admits a
/// sized raw-pointer source and any integer target, matching
/// `pointer_expose_provenance_cast`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/cast.rs#L189-L218
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/cast.rs#L240-L256
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1499-L1500
#[cfg(test)]
pub(super) fn check_cast_types(
    kind: CastKind,
    src_ty: &Ty,
    cast_ty: &Ty,
    dst_ty: &Ty,
) -> Result<(), String> {
    check_cast_types_for_mode(kind, src_ty, cast_ty, dst_ty, AliasingMode::NoAliasingV2)
}

/// The mutability and pointee of a raw-pointer-shaped type: `*const T`,
/// `*mut T`, or `NonNull<T>` (which has `*mut T`'s layout and values).
fn raw_ptr_like_parts(t: &Ty) -> Option<(Mutability, &Ty)> {
    match t {
        Ty::RawPtr { mutability, pointee } => Some((*mutability, pointee)),
        Ty::NonNull { pointee } => Some((Mutability::Mut, pointee)),
        _ => None,
    }
}

pub(super) fn check_cast_types_for_mode(
    kind: CastKind,
    src_ty: &Ty,
    cast_ty: &Ty,
    dst_ty: &Ty,
    mode: AliasingMode,
) -> Result<(), String> {
    if cast_ty != dst_ty {
        return Err("cast target type disagrees with destination local".into());
    }
    match (kind, src_ty, cast_ty) {
        (CastKind::IntToInt, Ty::Int(_) | Ty::Bool | Ty::Char, Ty::Int(_)) => Ok(()),
        (CastKind::IntToInt, Ty::Int(IntTy { width: IntWidth::I8, signed: false }), Ty::Char) => {
            Ok(())
        }
        (CastKind::PtrToPtr, Ty::Ref { .. }, _) => Err(format!(
            "PtrToPtr cast from reference {src_ty:?} is unsupported: runtime MIR \
             expresses reference-to-raw-pointer conversion as `&raw (*r)`, \
             and Profile v2 refuses bodies mixing references and raw pointers"
        )),
        (
            CastKind::PtrToPtr,
            Ty::RawPtr { mutability: Mutability::Shared, .. },
            Ty::RawPtr { mutability: Mutability::Mut, .. },
        ) if mode != AliasingMode::TreeBorrowsV3 => Err(format!(
            "PtrToPtr cast from {src_ty:?} to {cast_ty:?} is unsupported: \
             Profile v2 models no aliasing rules, so it refuses `*const T` to \
             `*mut T` casts, which could write to an immutable binding"
        )),
        (
            CastKind::PtrToPtr,
            Ty::RawPtr { pointee: src_pt, .. },
            Ty::RawPtr { pointee: dst_pt, .. },
        ) => match (&**src_pt, &**dst_pt) {
            (pt @ Ty::OverflowPair(_), _) | (_, pt @ Ty::OverflowPair(_)) => {
                refuse_overflow_pair_pointee(pt, "PtrToPtr cast")
            }
            (Ty::Slice { elem }, _) | (_, Ty::Slice { elem })
                if matches!(elem.as_ref(), Ty::OverflowPair(_)) =>
            {
                refuse_overflow_pair_pointee(elem, "PtrToPtr cast slice element")
            }
            (Ty::Slice { elem: e1 }, Ty::Slice { elem: e2 }) if e1.is_sized() && e2.is_sized() => {
                Ok(())
            }
            // `str` is a wide pointee whose metadata is a byte length, so a
            // raw `str` pointer casts like a raw slice pointer: `(ptr, len)`
            // is preserved verbatim to another wide pointee, and the length
            // is dropped to a sized one
            // (`Trusted.MirSemantics.evalPtrToPtrCastV2`).
            (Ty::Slice { elem }, Ty::Str) | (Ty::Str, Ty::Slice { elem }) if elem.is_sized() => {
                Ok(())
            }
            (Ty::Str, Ty::Str) => Ok(()),
            (Ty::Str, d) if d.is_sized() => Ok(()),
            (Ty::Slice { elem }, d) if elem.is_sized() && d.is_sized() => Ok(()),
            (s, d) if s.is_sized() && d.is_sized() => Ok(()),
            _ => Err(format!("unsupported PtrToPtr cast from {src_ty:?} to {cast_ty:?}")),
        },
        (
            CastKind::IntToPtr,
            Ty::Int(_),
            Ty::RawPtr { pointee, .. },
        ) if pointee.is_sized() => refuse_overflow_pair_pointee(pointee, "IntToPtr cast"),
        (
            CastKind::PtrToInt,
            Ty::RawPtr { pointee, .. },
            Ty::Int(_),
        ) if pointee.is_sized() => refuse_overflow_pair_pointee(pointee, "PtrToInt cast"),
        (CastKind::Unsize, src_ptr, dst_ptr) => match (src_ptr, dst_ptr) {
            (
                Ty::Ref { mutability: src_mut, pointee: src_pt },
                Ty::Ref { mutability: dst_mut, pointee: dst_pt },
            )
            | (
                Ty::RawPtr { mutability: src_mut, pointee: src_pt },
                Ty::RawPtr { mutability: dst_mut, pointee: dst_pt },
            ) => match (&**src_pt, &**dst_pt) {
                (Ty::Array { elem: e1, .. }, Ty::Slice { elem: e2 })
                    if e1 == e2
                        && e1.is_sized()
                        && !(*src_mut == Mutability::Shared && *dst_mut == Mutability::Mut) =>
                {
                    Ok(())
                }
                (Ty::DynTrait { trait_id: t1 }, Ty::DynTrait { trait_id: t2 })
                    if t1 == t2
                        && !(*src_mut == Mutability::Shared && *dst_mut == Mutability::Mut) =>
                {
                    Ok(())
                }
                (src, Ty::DynTrait { .. })
                    if src.is_dyn_v2_concrete_ty()
                        && !(*src_mut == Mutability::Shared && *dst_mut == Mutability::Mut) =>
                {
                    Ok(())
                }
                _ => Err(format!("unsupported Unsize cast from {src_ty:?} to {cast_ty:?}")),
            },
            _ => Err(format!("unsupported Unsize cast from {src_ty:?} to {cast_ty:?}")),
        },
        (CastKind::BoxAsRawPtr, _, _) => Err(format!(
            "raw pointer {cast_ty:?} from a `Box` dereference mixes a `Box` with a \
             raw-pointer local, which Profile v2 refuses"
        )),
        (
            CastKind::BoxAsRef,
            Ty::Box { pointee: src_pt },
            Ty::Ref { mutability: Mutability::Shared, pointee: dst_pt },
        ) if src_pt == dst_pt => Ok(()),
        (CastKind::UnsafeFnPointer, Ty::FnPtr { .. }, Ty::FnPtr { .. }) => Ok(()),
        // Plain data-to-data transmutes of equal layout size execute via
        // `encodeValV2` / `decodeValV2`, which preserves padding as uninit and
        // faults `.undefined` on invalid target bit patterns (matching
        // `Trusted.MirSemantics.evalBitsTransmuteV2`).
        (CastKind::Transmute, s, d) if s.is_transmute_data_v2() && d.is_transmute_data_v2() => {
            match (s.v2_layout(), d.v2_layout()) {
                (Some((src_size, _)), Some((dst_size, _))) if src_size == dst_size => Ok(()),
                _ => Err(format!(
                    "unsupported cast Transmute from {src_ty:?} to {cast_ty:?}: \
                     transmute source and target sizes disagree or lack layout"
                )),
            }
        }
        // Raw pointers and `NonNull` (a `*mut T`-shaped pointer whose null
        // value is invalid, `Trusted.MirSemantics.decodeValV2`) transmute
        // between each other at equal width. Profile v2 refuses `*const T` to
        // `*mut T` or `NonNull<T>`, which could write to an immutable binding;
        // under Tree Borrows a raw pointer's mutability grants no permission
        // (its tag does), so Profile v3 admits it, as for `PtrToPtr`.
        (CastKind::Transmute, s, d)
            if raw_ptr_like_parts(s).is_some() && raw_ptr_like_parts(d).is_some() =>
        {
            let (Some((src_mut, src_pt)), Some((dst_mut, dst_pt))) =
                (raw_ptr_like_parts(s), raw_ptr_like_parts(d))
            else {
                unreachable!("checked by the guard");
            };
            if src_mut == Mutability::Shared
                && dst_mut == Mutability::Mut
                && mode != AliasingMode::TreeBorrowsV3
            {
                return Err(format!(
                    "unsupported cast Transmute from {src_ty:?} to {cast_ty:?}: \
                     Profile v2 models no aliasing rules, so it refuses `*const T` to \
                     `*mut T` or `NonNull<T>` transmutes, which could write to an \
                     immutable binding"
                ));
            }
            for pt in [src_pt, dst_pt] {
                match pt {
                    Ty::OverflowPair(_) => return refuse_overflow_pair_pointee(pt, "Transmute cast"),
                    Ty::Slice { elem } if matches!(elem.as_ref(), Ty::OverflowPair(_)) => {
                        return refuse_overflow_pair_pointee(elem, "Transmute cast slice element");
                    }
                    _ => {}
                }
            }
            match (src_pt, dst_pt) {
                (Ty::Slice { elem: e1 }, Ty::Slice { elem: e2 })
                    if e1.is_sized() && e2.is_sized() =>
                {
                    Ok(())
                }
                (Ty::Slice { elem }, Ty::Str) | (Ty::Str, Ty::Slice { elem }) if elem.is_sized() => {
                    Ok(())
                }
                (Ty::Str, Ty::Str) => Ok(()),
                (s, d) if s.is_sized() && d.is_sized() => Ok(()),
                _ => Err(format!(
                    "unsupported cast Transmute from {src_ty:?} to {cast_ty:?}"
                )),
            }
        }
        (
            CastKind::Transmute,
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: src_pt,
            },
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: dst_pt,
            },
        ) => {
            let wide_elem_size = |pt: &Ty| -> Option<usize> {
                match pt {
                    Ty::Str => Some(1),
                    Ty::Slice { elem } if elem.is_transmute_data_v2() => {
                        elem.v2_layout().map(|(sz, _)| sz)
                    }
                    _ => None,
                }
            };
            match (wide_elem_size(src_pt), wide_elem_size(dst_pt)) {
                (Some(s_sz), Some(d_sz)) if s_sz == d_sz => Ok(()),
                (None, None)
                    if src_pt.is_transmute_data_v2() && dst_pt.is_transmute_data_v2() =>
                {
                    match (src_pt.v2_layout(), dst_pt.v2_layout()) {
                        (Some((s_sz, _)), Some((d_sz, _))) if s_sz == d_sz => Ok(()),
                        _ => Err(format!(
                            "unsupported cast Transmute from {src_ty:?} to {cast_ty:?}"
                        )),
                    }
                }
                _ => Err(format!(
                    "unsupported cast Transmute from {src_ty:?} to {cast_ty:?}"
                )),
            }
        }
        // `CoerceShared` struct reborrows downgrade matching-layout structs
        // holding `&mut T` fields to `&T` with identical pointees and offsets
        // (`Trusted.MirSemantics.isCoerceSharedStructPairV2`).
        (CastKind::Transmute, s, d) if is_coerce_shared_struct_pair_v2(s, d) => Ok(()),
        _ => Err(format!("unsupported cast {kind:?} from {src_ty:?} to {cast_ty:?}")),
    }
}
