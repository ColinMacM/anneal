// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Open `GenArgs`-parameterized MIR family IR.
//!
//! Each generic body lowers once into a [`FamilyBody`] indexed by positional
//! slots into `Anneal.Generics.GenArgs` (`tys`, `consts`, `layouts`, `callees`,
//! `instName`). Concrete instantiation ([`FamilyBody::instantiate_concrete`])
//! specializes the open family at closed [`FamilyGenArgs`] to produce a
//! standard [`ir::Body`] for structural parity checking against concrete
//! monomorphized capture.
//!
//! Scalar char encoding, MIR place/rvalue/unwind syntax, and ABI layout fields
//! match pinned `rust-lang/rust` (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/value.rs#L353-L359
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1182-L1216
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1488
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1027-L1055
//!   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L597-L615

use std::collections::BTreeMap;

use super::hypotheses::HypSpec;
use crate::ir::{self, ConstLit, IntTy, IntWidth};

/// Type-parameter slot in `GenArgs.tys`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TyParamSlot {
    pub slot: usize,
    pub rust_index: u32,
    pub name: String,
}

/// Concrete scalar const-generic argument stored in [`FamilyGenArgs::consts`].
///
/// Preserves the full signed `i128` (`[-2^127, 2^127 - 1]`) and unsigned
/// `u128` (`[0, 2^128 - 1]`) domains without truncating `u128 >= 2^127`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyConstVal {
    Signed(i128),
    Unsigned(u128),
}

impl FamilyConstVal {
    pub fn to_usize(self) -> Option<usize> {
        match self {
            Self::Signed(v) => usize::try_from(v).ok(),
            Self::Unsigned(u) => usize::try_from(u).ok(),
        }
    }

    pub fn to_u64(self) -> Option<u64> {
        match self {
            Self::Signed(v) => u64::try_from(v).ok(),
            Self::Unsigned(u) => u64::try_from(u).ok(),
        }
    }
}

impl std::fmt::Display for FamilyConstVal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Signed(v) => write!(f, "{v}"),
            Self::Unsigned(u) => write!(f, "{u}"),
        }
    }
}

/// Supported scalar constant-parameter kind for `GenArgs.consts : List Int`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstParamKind {
    Bool,
    Char,
    Int(IntTy),
}

impl ConstParamKind {
    pub fn to_ir_ty(self) -> ir::Ty {
        match self {
            Self::Bool => ir::Ty::Bool,
            Self::Char => ir::Ty::Char,
            Self::Int(ity) => ir::Ty::Int(ity),
        }
    }

    /// Encode a concrete [`FamilyConstVal`] parameter argument into an
    /// [`ir::ConstLit`].
    pub fn encode_const_lit(self, val: FamilyConstVal) -> Result<ConstLit, String> {
        match self {
            Self::Bool => match val {
                FamilyConstVal::Signed(0) | FamilyConstVal::Unsigned(0) => {
                    Ok(ConstLit::Scalar { bits: 0 })
                }
                FamilyConstVal::Signed(1) | FamilyConstVal::Unsigned(1) => {
                    Ok(ConstLit::Scalar { bits: 1 })
                }
                other => Err(format!("boolean const argument {other} out of range (0..=1)")),
            },
            Self::Char => {
                let code = match val {
                    FamilyConstVal::Signed(v) => u32::try_from(v).ok(),
                    FamilyConstVal::Unsigned(u) => u32::try_from(u).ok(),
                }
                .ok_or_else(|| format!("char const argument {val} out of range"))?;
                if char::from_u32(code).is_none() {
                    return Err(format!(
                        "const argument {val} is not a valid Unicode scalar value"
                    ));
                }
                Ok(ConstLit::Scalar { bits: u128::from(code) })
            }
            Self::Int(ity) => {
                let bits = if ity.signed {
                    let s = match val {
                        FamilyConstVal::Signed(v) => v,
                        FamilyConstVal::Unsigned(u) => i128::try_from(u).map_err(|_| {
                            format!("signed const argument {val} overflows {:?}", ity.width)
                        })?,
                    };
                    if ity.width != IntWidth::I128 {
                        let min = -(1i128 << (ity.width.bits() - 1));
                        let max = (1i128 << (ity.width.bits() - 1)) - 1;
                        if s < min || s > max {
                            return Err(format!(
                                "signed const argument {val} overflows {:?}",
                                ity.width
                            ));
                        }
                    }
                    (s as u128) & ity.width.mask()
                } else {
                    let u = match val {
                        FamilyConstVal::Unsigned(u) => u,
                        FamilyConstVal::Signed(v) => u128::try_from(v).map_err(|_| {
                            format!("unsigned const argument {val} cannot be negative")
                        })?,
                    };
                    if u > ity.width.mask() {
                        return Err(format!(
                            "unsigned const argument {val} overflows {:?}",
                            ity.width
                        ));
                    }
                    u
                };
                Ok(ConstLit::Scalar { bits })
            }
        }
    }
}

/// Const-parameter slot in `GenArgs.consts`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstParamSlot {
    pub slot: usize,
    pub rust_index: u32,
    pub name: String,
    pub kind: ConstParamKind,
}

/// Representation invariant on a generic struct slot in `GenArgs.layouts`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StructReprKind {
    ReprCPlain,
    ReprCAlign(u32),
    ReprTransparent,
    ReprRust,
}

/// Template argument applied to a generic struct slot, enabling exact
/// reconstruction of monomorphized `ty::Ty<'tcx>` during `GenArgs` extraction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyGenericArg {
    LifetimeErased,
    Type(FamilyTy),
    LocalZeroVariantEnum { def_path: String },
    CoreEnum { kind: FamilyEnumKind, args: Vec<FamilyGenericArg> },
    Const(FamilyConst, ConstParamKind),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayoutSlotTarget {
    LocalStruct { struct_id: u32, def_path: String },
    LocalClosure { def_path: String },
    SyntheticTuple,
    EnumVariant { enum_layout_slot: usize, variant_idx: usize },
}

/// Struct-layout slot in `GenArgs.layouts`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutSlot {
    pub slot: usize,
    pub target: LayoutSlotTarget,
    pub repr: StructReprKind,
    pub generic_args: Vec<FamilyGenericArg>,
    pub fields: Vec<FamilyTy>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyEnumKind {
    Local { enum_id: u32, def_path: String },
    CoreResult,
    CoreControlFlow,
    CoreOption,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumLayoutSlot {
    pub slot: usize,
    pub kind: FamilyEnumKind,
    pub generic_args: Vec<FamilyGenericArg>,
    pub variants: Vec<FamilyTy>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyEnumLayoutVal {
    pub layout: ir::AdtEnumLayout,
    pub local: bool,
    pub instance: Option<(String, u32)>,
}

/// Linking discipline for a callee slot in `GenArgs.callees`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CalleeSlotKind {
    /// Non-generic crate-local function or closed concrete instantiation
    /// (e.g. `math::dot::<4>`, `math::normalize::<3>`).
    Closed {
        expected_identity: String,
        param_tys: Vec<FamilyTy>,
        ret_ty: FamilyTy,
    },
    /// Open call to another crate-local generic family
    /// (e.g. `compose::<A, B, C>`, `rotate_pair::<M, N>`).
    OpenFamily {
        callee_slug: String,
        /// Maps caller's generic args to callee's `ty` and `const` args.
        callee_args: Vec<FamilyGenericArg>,
    },
    /// Open call to a safe trait method whose resolved crate-local impl body
    /// depends on the caller's generic arguments.
    TraitMethod {
        trait_def_path: String,
        is_local_trait: bool,
        method_args: Vec<FamilyGenericArg>,
        param_tys: Vec<FamilyTy>,
        ret_ty: FamilyTy,
    },
    CoreCombinator {
        combinator_args: Vec<FamilyGenericArg>,
        ret_ty: FamilyTy,
        arg_tys: Vec<FamilyTy>,
    },
    FnTraitCall {
        fn_kind: FamilyFnTraitKind,
        self_slot: usize,
        env_ty: FamilyTy,
        arg_tys: Vec<FamilyTy>,
        ret_ty: FamilyTy,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyFnTraitKind {
    Fn,
    FnMut,
    FnOnce,
}

/// Direct crate-local callee slot in `GenArgs.callees`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalleeSlot {
    pub slot: usize,
    pub def_path: String,
    pub kind: CalleeSlotKind,
}

/// Complete schema mapping a crate-local generic item's parameters and
/// structural slots onto `Anneal.Generics.GenArgs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilySchema {
    pub def_path: String,
    pub declared_env: BTreeMap<String, String>,
    pub tys: Vec<TyParamSlot>,
    pub consts: Vec<ConstParamSlot>,
    pub layouts: Vec<LayoutSlot>,
    pub enum_layouts: Vec<EnumLayoutSlot>,
    pub callees: Vec<CalleeSlot>,
    pub dropped_tys: Vec<FamilyTy>,
    pub size_of_tys: Vec<FamilyTy>,
    pub slice_is_empty_elems: Vec<FamilyTy>,
    pub slice_split_at_elems: Vec<FamilyTy>,
    pub mem_replace_tys: Vec<FamilyTy>,
    pub mem_zeroed_tys: Vec<FamilyTy>,
    pub size_of_val_tys: Vec<FamilyTy>,
    pub pointee_layout_tys: Vec<FamilyTy>,
    pub raw_ptr_pointee_tys: Vec<FamilyTy>,
    pub ptr_cast_src_tys: Vec<FamilyTy>,
    pub ptr_cast_dst_tys: Vec<FamilyTy>,
    pub address_of_base_tys: Vec<FamilyTy>,
}

/// Concrete `Trusted.MirAst.StructLayout` stored inside [`FamilyGenArgs`],
/// together with its canonical synthetic instantiation key and nominal
/// definition key so [`FamilyTy::Struct::instantiate`] matches concrete
/// capture's [`ir::StructTy`] representation verbatim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyStructLayoutVal {
    pub id: u32,
    pub size: usize,
    pub align_log2: u32,
    pub field_offsets: Vec<usize>,
    pub key: String,
    pub instance_def: Option<u32>,
}

/// Closed `Anneal.Generics.GenArgs` record for one concrete instantiation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyGenArgs {
    pub tys: Vec<ir::Ty>,
    pub consts: Vec<FamilyConstVal>,
    pub layouts: Vec<FamilyStructLayoutVal>,
    pub enum_layouts: Vec<FamilyEnumLayoutVal>,
    pub callees: Vec<usize>,
    pub inst_name: String,
}

/// Binary operator in a parameterized const-generic expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyConstBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}

/// Unary operator in a parameterized const-generic expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyConstUnOp {
    Neg,
    Not,
}

/// Pure scalar const-generic expression over `GenArgs.consts` slots
/// (e.g. `N + 1`, `N * M`, `2 * N - 1`, `(N as u64) + 1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyConstExpr {
    ConstParam { slot: usize, kind: ConstParamKind },
    Lit { val: FamilyConstVal, kind: ConstParamKind },
    Binary {
        op: FamilyConstBinOp,
        lhs: Box<FamilyConstExpr>,
        rhs: Box<FamilyConstExpr>,
        kind: ConstParamKind,
    },
    Unary {
        op: FamilyConstUnOp,
        operand: Box<FamilyConstExpr>,
        kind: ConstParamKind,
    },
    Cast {
        operand: Box<FamilyConstExpr>,
        from: ConstParamKind,
        to: ConstParamKind,
    },
}

impl FamilyConstExpr {
    pub fn kind(&self) -> ConstParamKind {
        match self {
            Self::ConstParam { kind, .. }
            | Self::Lit { kind, .. }
            | Self::Binary { kind, .. }
            | Self::Unary { kind, .. } => *kind,
            Self::Cast { to, .. } => *to,
        }
    }

    pub fn has_param(&self) -> bool {
        match self {
            Self::ConstParam { .. } => true,
            Self::Lit { .. } => false,
            Self::Binary { lhs, rhs, .. } => lhs.has_param() || rhs.has_param(),
            Self::Unary { operand, .. } | Self::Cast { operand, .. } => operand.has_param(),
        }
    }

    /// Evaluate the expression against concrete `GenArgs.consts` values with
    /// exact Rust CTFE range/overflow checking (failing closed on overflow or
    /// division by zero).
    pub fn eval_with_consts(&self, consts: &[FamilyConstVal]) -> Result<FamilyConstVal, String> {
        match self {
            Self::ConstParam { slot, .. } => consts
                .get(*slot)
                .copied()
                .ok_or_else(|| format!("missing const slot {slot} in GenArgs")),
            Self::Lit { val, .. } => Ok(*val),
            Self::Unary { op, operand, kind } => {
                let v = operand.eval_with_consts(consts)?;
                match (op, kind) {
                    (FamilyConstUnOp::Neg, ConstParamKind::Int(ity)) if ity.signed => {
                        let s = match v {
                            FamilyConstVal::Signed(s) => s,
                            FamilyConstVal::Unsigned(u) => i128::try_from(u)
                                .map_err(|_| format!("const expr neg overflow on {u}"))?,
                        };
                        let res = s
                            .checked_neg()
                            .ok_or_else(|| format!("const expr neg overflow on {s}"))?;
                        let out = FamilyConstVal::Signed(res);
                        kind.encode_const_lit(out)?;
                        Ok(out)
                    }
                    (FamilyConstUnOp::Not, ConstParamKind::Bool) => {
                        let b = match v {
                            FamilyConstVal::Signed(0) | FamilyConstVal::Unsigned(0) => 1u128,
                            FamilyConstVal::Signed(1) | FamilyConstVal::Unsigned(1) => 0u128,
                            other => return Err(format!("invalid bool const expr value {other}")),
                        };
                        Ok(FamilyConstVal::Unsigned(b))
                    }
                    (FamilyConstUnOp::Not, ConstParamKind::Int(ity)) => {
                        let ConstLit::Scalar { bits } = kind.encode_const_lit(v)? else {
                            return Err("non-scalar const expr".to_owned());
                        };
                        let inverted = (!bits) & ity.width.mask();
                        if ity.signed {
                            let width = ity.width.bits();
                            let signed = if width == 128 {
                                inverted as i128
                            } else {
                                let shift = 128 - width;
                                ((inverted << shift) as i128) >> shift
                            };
                            Ok(FamilyConstVal::Signed(signed))
                        } else {
                            Ok(FamilyConstVal::Unsigned(inverted))
                        }
                    }
                    _ => Err(format!("unsupported unary const expr {op:?} on {kind:?}")),
                }
            }
            Self::Cast { operand, from: _, to } => {
                let v = operand.eval_with_consts(consts)?;
                let raw_bits: u128 = match v {
                    FamilyConstVal::Unsigned(u) => u,
                    FamilyConstVal::Signed(s) => s as u128,
                };
                match to {
                    ConstParamKind::Int(ity) => {
                        let masked = raw_bits & ity.width.mask();
                        if ity.signed {
                            let width = ity.width.bits();
                            let signed = if width == 128 {
                                masked as i128
                            } else {
                                let shift = 128 - width;
                                ((masked << shift) as i128) >> shift
                            };
                            Ok(FamilyConstVal::Signed(signed))
                        } else {
                            Ok(FamilyConstVal::Unsigned(masked))
                        }
                    }
                    _ => Err(format!("unsupported const expr cast target {to:?}")),
                }
            }
            Self::Binary { op, lhs, rhs, kind } => {
                let lv = lhs.eval_with_consts(consts)?;
                let rv = rhs.eval_with_consts(consts)?;
                let ConstParamKind::Int(ity) = *kind else {
                    return Err(format!("unsupported binary const expr {op:?} on {kind:?}"));
                };
                if ity.signed {
                    let a = match lv {
                        FamilyConstVal::Signed(s) => s,
                        FamilyConstVal::Unsigned(u) => i128::try_from(u)
                            .map_err(|_| format!("signed const expr operand overflow: {u}"))?,
                    };
                    let b = match rv {
                        FamilyConstVal::Signed(s) => s,
                        FamilyConstVal::Unsigned(u) => i128::try_from(u)
                            .map_err(|_| format!("signed const expr operand overflow: {u}"))?,
                    };
                    let res = match op {
                        FamilyConstBinOp::Add => a.checked_add(b),
                        FamilyConstBinOp::Sub => a.checked_sub(b),
                        FamilyConstBinOp::Mul => a.checked_mul(b),
                        FamilyConstBinOp::Div => {
                            if b == 0 {
                                None
                            } else {
                                a.checked_div(b)
                            }
                        }
                        FamilyConstBinOp::Rem => {
                            if b == 0 {
                                None
                            } else {
                                a.checked_rem(b)
                            }
                        }
                        FamilyConstBinOp::BitAnd => Some(a & b),
                        FamilyConstBinOp::BitOr => Some(a | b),
                        FamilyConstBinOp::BitXor => Some(a ^ b),
                        FamilyConstBinOp::Shl => {
                            let sh = u32::try_from(b).ok().filter(|&s| s < ity.width.bits());
                            sh.map(|s| {
                                let bits = ((a as u128).wrapping_shl(s)) & ity.width.mask();
                                let w = ity.width.bits();
                                if w == 128 {
                                    bits as i128
                                } else {
                                    let shift = 128 - w;
                                    ((bits << shift) as i128) >> shift
                                }
                            })
                        }
                        FamilyConstBinOp::Shr => {
                            let sh = u32::try_from(b).ok().filter(|&s| s < ity.width.bits());
                            sh.map(|s| a >> s)
                        }
                    }
                    .ok_or_else(|| format!("const expr {a} {op:?} {b} overflow or div-by-zero"))?;
                    let out = FamilyConstVal::Signed(res);
                    kind.encode_const_lit(out)?;
                    Ok(out)
                } else {
                    let a = match lv {
                        FamilyConstVal::Unsigned(u) => u,
                        FamilyConstVal::Signed(s) => u128::try_from(s)
                            .map_err(|_| format!("unsigned const expr negative operand: {s}"))?,
                    };
                    let b = match rv {
                        FamilyConstVal::Unsigned(u) => u,
                        FamilyConstVal::Signed(s) => u128::try_from(s)
                            .map_err(|_| format!("unsigned const expr negative operand: {s}"))?,
                    };
                    let res = match op {
                        FamilyConstBinOp::Add => a.checked_add(b),
                        FamilyConstBinOp::Sub => a.checked_sub(b),
                        FamilyConstBinOp::Mul => a.checked_mul(b),
                        FamilyConstBinOp::Div => a.checked_div(b),
                        FamilyConstBinOp::Rem => a.checked_rem(b),
                        FamilyConstBinOp::BitAnd => Some(a & b),
                        FamilyConstBinOp::BitOr => Some(a | b),
                        FamilyConstBinOp::BitXor => Some(a ^ b),
                        FamilyConstBinOp::Shl => {
                            let sh = u32::try_from(b).ok().filter(|&s| s < ity.width.bits());
                            sh.map(|s| (a.wrapping_shl(s)) & ity.width.mask())
                        }
                        FamilyConstBinOp::Shr => {
                            let sh = u32::try_from(b).ok().filter(|&s| s < ity.width.bits());
                            sh.map(|s| a >> s)
                        }
                    }
                    .ok_or_else(|| format!("const expr {a} {op:?} {b} overflow or div-by-zero"))?;
                    let out = FamilyConstVal::Unsigned(res);
                    kind.encode_const_lit(out)?;
                    Ok(out)
                }
            }
        }
    }
}

/// Fixed or parameterized array/repeat length.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyArrayLen {
    Concrete(usize),
    ConstParam(usize),
    Expr(Box<FamilyConstExpr>),
}

impl FamilyArrayLen {
    pub fn has_param(&self) -> bool {
        match self {
            Self::Concrete(_) => false,
            Self::ConstParam(_) => true,
            Self::Expr(expr) => expr.has_param(),
        }
    }

    pub fn instantiate(&self, args: &FamilyGenArgs) -> Result<usize, String> {
        match self {
            Self::Concrete(n) => Ok(*n),
            Self::ConstParam(slot) => {
                let &val = args
                    .consts
                    .get(*slot)
                    .ok_or_else(|| format!("missing const slot {slot} in GenArgs"))?;
                val.to_usize()
                    .ok_or_else(|| format!("array length const slot {slot}={val} invalid usize"))
            }
            Self::Expr(expr) => {
                let val = expr.eval_with_consts(&args.consts)?;
                val.to_usize()
                    .ok_or_else(|| format!("array length const expr evaluated to invalid usize {val}"))
            }
        }
    }
}

/// Open MIR type parameterized over `GenArgs` (`tys`, `consts`, `layouts`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyTy {
    /// Closed type with no generic parameters, delegated to `extract::ty`.
    Concrete(ir::Ty),
    /// Type parameter slot index into `GenArgs.tys`.
    Param(usize),
    Ref {
        mutability: ir::Mutability,
        pointee: Box<FamilyTy>,
    },
    RawPtr {
        mutability: ir::Mutability,
        pointee: Box<FamilyTy>,
    },
    Slice(Box<FamilyTy>),
    Array {
        elem: Box<FamilyTy>,
        len: FamilyArrayLen,
    },
    Tuple(Vec<FamilyTy>),
    Box(Box<FamilyTy>),
    Vec(Box<FamilyTy>),
    Option(Box<FamilyTy>),
    Struct {
        layout_slot: usize,
        fields: Vec<FamilyTy>,
    },
    AdtEnum {
        enum_layout_slot: usize,
        variants: Vec<FamilyTy>,
    },
}

impl FamilyTy {
    pub fn has_param(&self) -> bool {
        match self {
            Self::Concrete(_) => false,
            Self::Param(_) => true,
            Self::Ref { pointee, .. }
            | Self::RawPtr { pointee, .. }
            | Self::Slice(pointee)
            | Self::Box(pointee)
            | Self::Vec(pointee)
            | Self::Option(pointee) => pointee.has_param(),
            Self::Array { elem, len } => elem.has_param() || len.has_param(),
            Self::Tuple(fields) => fields.iter().any(Self::has_param),
            Self::Struct { fields, .. } => fields.iter().any(Self::has_param),
            Self::AdtEnum { variants, .. } => variants.iter().any(Self::has_param),
        }
    }

    pub fn instantiate(&self, args: &FamilyGenArgs) -> Result<ir::Ty, String> {
        Ok(match self {
            Self::Concrete(ty) => ty.clone(),
            Self::Param(slot) => args
                .tys
                .get(*slot)
                .cloned()
                .ok_or_else(|| format!("missing type slot {slot} in GenArgs"))?,
            Self::Ref { mutability, pointee } => ir::Ty::Ref {
                mutability: *mutability,
                pointee: Box::new(pointee.instantiate(args)?),
            },
            Self::RawPtr { mutability, pointee } => ir::Ty::RawPtr {
                mutability: *mutability,
                pointee: Box::new(pointee.instantiate(args)?),
            },
            Self::Slice(elem) => ir::Ty::Slice { elem: Box::new(elem.instantiate(args)?) },
            Self::Array { elem, len } => ir::Ty::Array {
                elem: Box::new(elem.instantiate(args)?),
                len: len.instantiate(args)?,
            },
            Self::Tuple(fields) => ir::Ty::Tuple {
                fields: fields
                    .iter()
                    .map(|f| f.instantiate(args))
                    .collect::<Result<Vec<_>, _>>()?,
            },
            Self::Box(pointee) => ir::Ty::Box { pointee: Box::new(pointee.instantiate(args)?) },
            Self::Vec(elem) => ir::Ty::Vec { elem: Box::new(elem.instantiate(args)?) },
            Self::Option(elem) => ir::Ty::Option { elem: Box::new(elem.instantiate(args)?) },
            Self::Struct { layout_slot, fields } => {
                let layout = args
                    .layouts
                    .get(*layout_slot)
                    .ok_or_else(|| format!("missing layout slot {layout_slot} in GenArgs"))?;
                let inst_fields =
                    fields.iter().map(|f| f.instantiate(args)).collect::<Result<Vec<_>, _>>()?;
                let sty = if layout.key.is_empty() {
                    if inst_fields.iter().all(ir::Ty::is_inhabited_v2) {
                        ir::StructTy::try_new_variant(
                            layout.id,
                            layout.size,
                            layout.align_log2,
                            layout.field_offsets.clone(),
                            inst_fields,
                        )?
                    } else {
                        ir::StructTy::try_new_uninhabited_variant(
                            layout.id,
                            layout.size,
                            layout.align_log2,
                            layout.field_offsets.clone(),
                            inst_fields,
                        )?
                    }
                } else {
                    let mut s = ir::StructTy::try_new_synthetic_ptr_or_ref(
                        layout.key.clone(),
                        layout.size,
                        layout.align_log2,
                        layout.field_offsets.clone(),
                        inst_fields,
                    )?;
                    if let Some(inst_def) = layout.instance_def {
                        s = s.with_instance_def(inst_def)?;
                    }
                    if s.layout().id() != layout.id {
                        return Err(format!(
                            "layout slot {layout_slot} id {} disagrees with synthetic key `{}`",
                            layout.id, layout.key
                        ));
                    }
                    s
                };
                ir::Ty::Struct(sty)
            }
            Self::AdtEnum { enum_layout_slot, variants } => {
                let eval = args.enum_layouts.get(*enum_layout_slot).ok_or_else(|| {
                    format!("missing enum layout slot {enum_layout_slot} in GenArgs")
                })?;
                let inst_variants =
                    variants.iter().map(|v| v.instantiate(args)).collect::<Result<Vec<_>, _>>()?;
                let l = &eval.layout;
                let mut aety = ir::AdtEnumTy::try_new(
                    l.id(),
                    eval.local,
                    l.size(),
                    l.align_log2(),
                    l.discr(),
                    l.discriminants().to_vec(),
                    l.tag_offset(),
                    l.tag(),
                    l.tag_valid_range(),
                    l.encoding(),
                    inst_variants,
                )?;
                if let Some((key, def)) = &eval.instance {
                    aety = aety.with_instance_key(key.clone(), *def)?;
                }
                ir::Ty::AdtEnum(Box::new(aety))
            }
        })
    }
}

/// Constant operand expression in an open family body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyConst {
    Concrete(ConstLit),
    ConstParam { slot: usize, kind: ConstParamKind },
    Expr { expr: Box<FamilyConstExpr>, kind: ConstParamKind },
}

impl FamilyConst {
    pub fn instantiate(&self, args: &FamilyGenArgs) -> Result<ConstLit, String> {
        match self {
            Self::Concrete(lit) => Ok(lit.clone()),
            Self::ConstParam { slot, kind } => {
                let &val = args
                    .consts
                    .get(*slot)
                    .ok_or_else(|| format!("missing const slot {slot} in GenArgs"))?;
                kind.encode_const_lit(val)
            }
            Self::Expr { expr, kind } => {
                let val = expr.eval_with_consts(&args.consts)?;
                kind.encode_const_lit(val)
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyPlaceElem {
    Deref,
    Field { index: usize, ty: FamilyTy },
    ConstantIndex { offset: usize, min_length: usize, from_end: bool },
    Downcast { variant_idx: usize },
    Index { local: u32 },
}

impl FamilyPlaceElem {
    pub fn instantiate(&self, args: &FamilyGenArgs) -> Result<ir::PlaceElem, String> {
        Ok(match self {
            Self::Deref => ir::PlaceElem::Deref,
            Self::Field { index, ty } => {
                ir::PlaceElem::Field { index: *index, ty: ty.instantiate(args)? }
            }
            Self::ConstantIndex { offset, min_length, from_end } => ir::PlaceElem::ConstantIndex {
                offset: *offset,
                min_length: *min_length,
                from_end: *from_end,
            },
            Self::Downcast { variant_idx } => ir::PlaceElem::Downcast { variant_idx: *variant_idx },
            Self::Index { local } => ir::PlaceElem::Index { local: *local },
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyPlace {
    pub local: u32,
    pub projection: Vec<FamilyPlaceElem>,
}

impl FamilyPlace {
    pub fn instantiate(&self, args: &FamilyGenArgs) -> Result<ir::Place, String> {
        let projection =
            self.projection.iter().map(|e| e.instantiate(args)).collect::<Result<Vec<_>, _>>()?;
        Ok(ir::Place { local: self.local, projection })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyOperand {
    Copy { local: u32 },
    Move { local: u32 },
    CopyPlace { place: FamilyPlace },
    MovePlace { place: FamilyPlace },
    Constant { ty: FamilyTy, val: FamilyConst },
}

impl FamilyOperand {
    pub fn instantiate(&self, args: &FamilyGenArgs) -> Result<ir::Operand, String> {
        Ok(match self {
            Self::Copy { local } => ir::Operand::Copy { local: *local },
            Self::Move { local } => ir::Operand::Move { local: *local },
            Self::CopyPlace { place } => ir::Operand::CopyPlace { place: place.instantiate(args)? },
            Self::MovePlace { place } => ir::Operand::MovePlace { place: place.instantiate(args)? },
            Self::Constant { ty, val } => {
                ir::Operand::Constant { ty: ty.instantiate(args)?, lit: val.instantiate(args)? }
            }
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyRvalue {
    Use { operand: FamilyOperand, with_retag: bool },
    UseRetag { operand: FamilyOperand },
    Binary { op: ir::BinOp, left: FamilyOperand, right: FamilyOperand },
    Unary { op: ir::UnOp, operand: FamilyOperand },
    Cast { cast_kind: ir::CastKind, operand: FamilyOperand, ty: FamilyTy },
    Discriminant { place: FamilyPlace },
    Ref { mutability: ir::Mutability, place: FamilyPlace },
    AddressOf { mutability: ir::Mutability, place: FamilyPlace },
    FakeAddressOf { place: FamilyPlace },
    AggregateTuple { fields: Vec<FamilyOperand> },
    AggregateArray { elem_ty: FamilyTy, elems: Vec<FamilyOperand> },
    AggregateStruct { ty: FamilyTy, fields: Vec<FamilyOperand> },
    AggregateAdtEnum {
        ty: FamilyTy,
        variant_idx: usize,
        fields: Vec<FamilyOperand>,
    },
    AggregateOption {
        variant_idx: usize,
        inner_ty: FamilyTy,
        payload: Option<Box<FamilyOperand>>,
    },
    Repeat { operand: FamilyOperand, elem_ty: FamilyTy, count: FamilyArrayLen },
}

impl FamilyRvalue {
    /// Instantiate into `ir::Rvalue`, applying the `.useRetag -> .use`
    /// normalization whenever `dst_ty.is_retag_noop()` (required by
    /// [`ir::Body::try_new`], while open Lean `bodyOf_f` keeps `.useRetag`).
    pub fn instantiate(&self, dst_ty: &ir::Ty, args: &FamilyGenArgs) -> Result<ir::Rvalue, String> {
        Ok(match self {
            Self::Use { operand, with_retag } => {
                ir::Rvalue::Use { operand: operand.instantiate(args)?, with_retag: *with_retag }
            }
            Self::UseRetag { operand } => {
                let op_ir = operand.instantiate(args)?;
                if dst_ty.is_retag_noop() {
                    ir::Rvalue::Use { operand: op_ir, with_retag: false }
                } else {
                    ir::Rvalue::UseRetag { operand: op_ir }
                }
            }
            Self::Binary { op, left, right } => ir::Rvalue::Binary {
                op: *op,
                left: left.instantiate(args)?,
                right: right.instantiate(args)?,
            },
            Self::Unary { op, operand } => {
                ir::Rvalue::Unary { op: *op, operand: operand.instantiate(args)? }
            }
            Self::Cast { cast_kind, operand, ty } => ir::Rvalue::Cast {
                cast_kind: *cast_kind,
                operand: operand.instantiate(args)?,
                ty: ty.instantiate(args)?,
            },
            Self::Discriminant { place } => {
                ir::Rvalue::Discriminant { place: place.instantiate(args)? }
            }
            Self::Ref { mutability, place } => {
                ir::Rvalue::Ref { mutability: *mutability, place: place.instantiate(args)? }
            }
            Self::AddressOf { mutability, place } => {
                ir::Rvalue::AddressOf { mutability: *mutability, place: place.instantiate(args)? }
            }
            Self::FakeAddressOf { place } => {
                ir::Rvalue::FakeAddressOf { place: place.instantiate(args)? }
            }
            Self::AggregateTuple { fields } => ir::Rvalue::AggregateTuple {
                fields: fields
                    .iter()
                    .map(|f| f.instantiate(args))
                    .collect::<Result<Vec<_>, _>>()?,
            },
            Self::AggregateArray { elem_ty, elems } => ir::Rvalue::AggregateArray {
                elem_ty: elem_ty.instantiate(args)?,
                elems: elems.iter().map(|e| e.instantiate(args)).collect::<Result<Vec<_>, _>>()?,
            },
            Self::AggregateStruct { ty, fields } => ir::Rvalue::AggregateStruct {
                ty: ty.instantiate(args)?,
                fields: fields
                    .iter()
                    .map(|f| f.instantiate(args))
                    .collect::<Result<Vec<_>, _>>()?,
            },
            Self::AggregateAdtEnum { ty, variant_idx, fields } => ir::Rvalue::AggregateAdtEnum {
                ty: ty.instantiate(args)?,
                variant_idx: *variant_idx,
                fields: fields
                    .iter()
                    .map(|f| f.instantiate(args))
                    .collect::<Result<Vec<_>, _>>()?,
            },
            Self::AggregateOption { variant_idx, inner_ty, payload } => {
                ir::Rvalue::AggregateOption {
                    variant_idx: *variant_idx,
                    inner_ty: inner_ty.instantiate(args)?,
                    payload: match payload {
                        None => None,
                        Some(op) => Some(Box::new(op.instantiate(args)?)),
                    },
                }
            }
            Self::Repeat { operand, elem_ty, count } => ir::Rvalue::Repeat {
                operand: operand.instantiate(args)?,
                elem_ty: elem_ty.instantiate(args)?,
                count: count.instantiate(args)?,
            },
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyStatement {
    Assign { local: u32, value: FamilyRvalue },
    AssignPlace { place: FamilyPlace, value: FamilyRvalue },
    StorageLive { local: u32 },
    StorageDead { local: u32 },
    PlaceMention { local: u32 },
    PlaceMentionPlace { place: FamilyPlace },
    Nop,
}

impl FamilyStatement {
    pub fn instantiate(
        &self,
        local_tys: &[ir::Ty],
        args: &FamilyGenArgs,
    ) -> Result<ir::Statement, String> {
        Ok(match self {
            Self::Assign { local, value } => {
                let dst_ty = local_tys
                    .get(*local as usize)
                    .ok_or_else(|| format!("destination local {local} out of bounds"))?;
                ir::Statement::Assign { local: *local, value: value.instantiate(dst_ty, args)? }
            }
            Self::AssignPlace { place, value } => {
                let dst_ty = projected_place_ty(local_tys, place, args)?;
                ir::Statement::AssignPlace {
                    place: place.instantiate(args)?,
                    value: value.instantiate(&dst_ty, args)?,
                }
            }
            Self::StorageLive { local } => ir::Statement::StorageLive { local: *local },
            Self::StorageDead { local } => ir::Statement::StorageDead { local: *local },
            Self::PlaceMention { local } => ir::Statement::PlaceMention { local: *local },
            Self::PlaceMentionPlace { place } => {
                ir::Statement::PlaceMentionPlace { place: place.instantiate(args)? }
            }
            Self::Nop => ir::Statement::Nop,
        })
    }
}

fn projected_place_ty(
    local_tys: &[ir::Ty],
    place: &FamilyPlace,
    args: &FamilyGenArgs,
) -> Result<ir::Ty, String> {
    let mut cur = local_tys
        .get(place.local as usize)
        .cloned()
        .ok_or_else(|| format!("place local {} out of bounds", place.local))?;
    for elem in &place.projection {
        cur = match elem {
            FamilyPlaceElem::Deref => match cur {
                ir::Ty::Ref { pointee, .. }
                | ir::Ty::RawPtr { pointee, .. }
                | ir::Ty::Box { pointee } => *pointee,
                other => return Err(format!("cannot deref non-pointer local type {other:?}")),
            },
            FamilyPlaceElem::Field { ty, .. } => ty.instantiate(args)?,
            FamilyPlaceElem::ConstantIndex { .. } | FamilyPlaceElem::Index { .. } => match cur {
                ir::Ty::Array { elem, .. } | ir::Ty::Slice { elem } => *elem,
                other => return Err(format!("cannot index non-sequence type {other:?}")),
            },
            FamilyPlaceElem::Downcast { .. } => {
                return Err("AssignPlace with downcast projection is unsupported".into());
            }
        };
    }
    Ok(cur)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyCoreCallOp {
    PanicAbort,
    MemSizeOf(FamilyTy),
    MemZeroed(FamilyTy),
    MemSizeOfVal(FamilyTy),
    MemReplace(FamilyTy),
    PtrAdd { mutability: ir::Mutability, pointee: FamilyTy },
    PtrCast { mutability: ir::Mutability },
    PtrIsNull { mutability: ir::Mutability, pointee: FamilyTy },
    PtrIsAligned { mutability: ir::Mutability, pointee: FamilyTy },
    PtrReadUnaligned { mutability: ir::Mutability, ty: FamilyTy },
    PtrWriteUnaligned { ty: FamilyTy },
    PtrCopyNonoverlapping { src_mutability: ir::Mutability, elem: FamilyTy },
    PtrCopyFromNonoverlapping { elem: FamilyTy },
    NonNullNewUnchecked(FamilyTy),
    SliceLen,
    SliceIsEmpty(FamilyTy),
    SliceSplitAt { mutability: ir::Mutability, elem: FamilyTy },
    FloatAbs { width: ir::FloatWidth },
    FloatToBits { width: ir::FloatWidth },
    FloatFromBits { width: ir::FloatWidth },
    FloatMin { width: ir::FloatWidth },
    FloatMax { width: ir::FloatWidth },
    FloatClamp { width: ir::FloatWidth },
    FloatNextDown { width: ir::FloatWidth },
    FloatNextUp { width: ir::FloatWidth },
    FloatCopysign { width: ir::FloatWidth },
    ResultIsOk { ok_ty: FamilyTy, err_ty: FamilyTy },
    ResultIsErr { ok_ty: FamilyTy, err_ty: FamilyTy },
    TryBranchResult { ok: FamilyTy, err: FamilyTy },
    FromResidualResult { ok: FamilyTy, err: FamilyTy },
    UnitPartialEq { is_ne: bool },
    OptionOkOr { ok: FamilyTy, err: FamilyTy },
    NumCheckedAdd(ir::IntTy),
    NumCheckedSub(ir::IntTy),
    NumCheckedMul(ir::IntTy),
    IntFromInt { src: ir::IntTy, dst: ir::IntTy },
    IntFromBool { dst: ir::IntTy },
    CmpMin(ir::IntTy),
    CmpMax(ir::IntTy),
    ArrayEq { elem: FamilyTy, len: FamilyArrayLen },
    StructuralArrayEq { elem: FamilyTy, len: FamilyArrayLen },
    RefValPartialEq { ty: FamilyTy, is_ne: bool },
    ScalarClone { ty: FamilyTy },
    RefClone { ty: FamilyTy },
    OptionIsSome { inner: FamilyTy },
    OptionIsNone { inner: FamilyTy },
    SliceGet { elem: FamilyTy },
    FmtWriteStr,
    FmtDebugCall,
    FmtBuilderNew,
    FmtBuilderStep,
}

impl FamilyCoreCallOp {
    pub fn instantiate(&self, args: &FamilyGenArgs) -> Result<ir::CoreCallOp, String> {
        Ok(match self {
            Self::PanicAbort => ir::CoreCallOp::PanicAbort,
            Self::FmtWriteStr => ir::CoreCallOp::FmtWriteStr,
            Self::FmtDebugCall => ir::CoreCallOp::FmtDebugCall,
            Self::FmtBuilderNew => ir::CoreCallOp::FmtBuilderNew,
            Self::FmtBuilderStep => ir::CoreCallOp::FmtBuilderStep,
            Self::MemSizeOf(ty) => ir::CoreCallOp::MemSizeOf { ty: ty.instantiate(args)? },
            Self::MemZeroed(ty) => ir::CoreCallOp::MemZeroed { ty: ty.instantiate(args)? },
            Self::MemSizeOfVal(pointee) => {
                ir::CoreCallOp::MemSizeOfVal { pointee: pointee.instantiate(args)? }
            }
            Self::MemReplace(ty) => ir::CoreCallOp::MemReplace { ty: ty.instantiate(args)? },
            Self::PtrAdd { mutability, pointee } => ir::CoreCallOp::PtrAdd {
                mutability: *mutability,
                pointee: pointee.instantiate(args)?,
            },
            Self::PtrCast { mutability } => ir::CoreCallOp::PtrCast { mutability: *mutability },
            Self::PtrIsNull { mutability, pointee } => ir::CoreCallOp::PtrIsNull {
                mutability: *mutability,
                pointee: pointee.instantiate(args)?,
            },
            Self::PtrIsAligned { mutability, pointee } => ir::CoreCallOp::PtrIsAligned {
                mutability: *mutability,
                pointee: pointee.instantiate(args)?,
            },
            Self::PtrReadUnaligned { mutability, ty } => ir::CoreCallOp::PtrReadUnaligned {
                mutability: *mutability,
                ty: ty.instantiate(args)?,
            },
            Self::PtrWriteUnaligned { ty } => {
                ir::CoreCallOp::PtrWriteUnaligned { ty: ty.instantiate(args)? }
            }
            Self::PtrCopyNonoverlapping { src_mutability, elem } => {
                ir::CoreCallOp::PtrCopyNonoverlapping {
                    src_mutability: *src_mutability,
                    elem: elem.instantiate(args)?,
                }
            }
            Self::PtrCopyFromNonoverlapping { elem } => {
                ir::CoreCallOp::PtrCopyFromNonoverlapping { elem: elem.instantiate(args)? }
            }
            Self::NonNullNewUnchecked(pointee) => {
                ir::CoreCallOp::NonNullNewUnchecked { pointee: pointee.instantiate(args)? }
            }
            Self::SliceLen => ir::CoreCallOp::SliceLen,
            Self::SliceIsEmpty(elem) => {
                ir::CoreCallOp::SliceIsEmpty { elem: elem.instantiate(args)? }
            }
            Self::SliceSplitAt { mutability, elem } => ir::CoreCallOp::SliceSplitAt {
                mutability: *mutability,
                elem: elem.instantiate(args)?,
            },
            Self::FloatAbs { width } => ir::CoreCallOp::FloatAbs { width: *width },
            Self::FloatToBits { width } => ir::CoreCallOp::FloatToBits { width: *width },
            Self::FloatFromBits { width } => ir::CoreCallOp::FloatFromBits { width: *width },
            Self::FloatMin { width } => ir::CoreCallOp::FloatMin { width: *width },
            Self::FloatMax { width } => ir::CoreCallOp::FloatMax { width: *width },
            Self::FloatClamp { width } => ir::CoreCallOp::FloatClamp { width: *width },
            Self::FloatNextDown { width } => ir::CoreCallOp::FloatNextDown { width: *width },
            Self::FloatNextUp { width } => ir::CoreCallOp::FloatNextUp { width: *width },
            Self::FloatCopysign { width } => ir::CoreCallOp::FloatCopysign { width: *width },
            Self::OptionOkOr { ok, err } => ir::CoreCallOp::OptionOkOr {
                ok: ok.instantiate(args)?,
                err: err.instantiate(args)?,
            },
            Self::NumCheckedAdd(ity) => ir::CoreCallOp::NumCheckedAdd(*ity),
            Self::NumCheckedSub(ity) => ir::CoreCallOp::NumCheckedSub(*ity),
            Self::NumCheckedMul(ity) => ir::CoreCallOp::NumCheckedMul(*ity),
            Self::IntFromInt { src, dst } => ir::CoreCallOp::IntFromInt { src: *src, dst: *dst },
            Self::IntFromBool { dst } => ir::CoreCallOp::IntFromBool { dst: *dst },
            Self::CmpMin(ity) => ir::CoreCallOp::CmpMin(*ity),
            Self::CmpMax(ity) => ir::CoreCallOp::CmpMax(*ity),
            Self::ResultIsOk { ok_ty, err_ty } => ir::CoreCallOp::ResultIsOk {
                ok_ty: ok_ty.instantiate(args)?,
                err_ty: err_ty.instantiate(args)?,
            },
            Self::ResultIsErr { ok_ty, err_ty } => ir::CoreCallOp::ResultIsErr {
                ok_ty: ok_ty.instantiate(args)?,
                err_ty: err_ty.instantiate(args)?,
            },
            Self::TryBranchResult { ok, err } => ir::CoreCallOp::TryBranchResult {
                ok: ok.instantiate(args)?,
                err: err.instantiate(args)?,
            },
            Self::FromResidualResult { ok, err } => ir::CoreCallOp::FromResidualResult {
                ok: ok.instantiate(args)?,
                err: err.instantiate(args)?,
            },
            Self::UnitPartialEq { is_ne } => ir::CoreCallOp::UnitPartialEq { is_ne: *is_ne },
            Self::ArrayEq { elem, len } => ir::CoreCallOp::ArrayEq {
                elem: elem.instantiate(args)?,
                len: len.instantiate(args)?,
            },
            Self::StructuralArrayEq { elem, len } => ir::CoreCallOp::StructuralArrayEq {
                elem: elem.instantiate(args)?,
                len: len.instantiate(args)?,
            },
            Self::RefValPartialEq { ty, is_ne } => {
                ir::CoreCallOp::RefValPartialEq { ty: ty.instantiate(args)?, is_ne: *is_ne }
            }
            Self::ScalarClone { ty } => ir::CoreCallOp::ScalarClone { ty: ty.instantiate(args)? },
            Self::RefClone { ty } => ir::CoreCallOp::RefClone { ty: ty.instantiate(args)? },
            Self::OptionIsSome { inner } => {
                ir::CoreCallOp::OptionIsSome { inner: inner.instantiate(args)? }
            }
            Self::OptionIsNone { inner } => {
                ir::CoreCallOp::OptionIsNone { inner: inner.instantiate(args)? }
            }
            Self::SliceGet { elem } => ir::CoreCallOp::SliceGet { elem: elem.instantiate(args)? },
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyCallVia {
    RefPartialEq { negate: bool },
    BoxClone { pointee: FamilyTy },
    PartialOrd { greater: bool, or_equal: bool },
    OptionClone { opt_ty: FamilyTy, inner: FamilyTy },
    OptionPartialEq { opt_ty: FamilyTy, inner: FamilyTy, negate: bool },
}

impl FamilyCallVia {
    pub fn instantiate(&self, args: &FamilyGenArgs) -> Result<ir::CallVia, String> {
        Ok(match self {
            Self::RefPartialEq { negate } => ir::CallVia::RefPartialEq { negate: *negate },
            Self::BoxClone { pointee } => {
                ir::CallVia::BoxClone { pointee: pointee.instantiate(args)? }
            }
            Self::PartialOrd { greater, or_equal } => {
                ir::CallVia::PartialOrd { greater: *greater, or_equal: *or_equal }
            }
            Self::OptionClone { opt_ty, inner } => ir::CallVia::OptionClone {
                opt_ty: opt_ty.instantiate(args)?,
                inner: inner.instantiate(args)?,
            },
            Self::OptionPartialEq { opt_ty, inner, negate } => ir::CallVia::OptionPartialEq {
                opt_ty: opt_ty.instantiate(args)?,
                inner: inner.instantiate(args)?,
                negate: *negate,
            },
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FamilyTerminator {
    Goto {
        block: u32,
    },
    SwitchInt {
        operand: FamilyOperand,
        targets: Vec<(u128, u32)>,
        otherwise: u32,
    },
    Assert {
        cond: FamilyOperand,
        expected: bool,
        msg: ir::AssertKind,
        target: u32,
        unwind: ir::UnwindAction,
    },
    CoreCall {
        op: FamilyCoreCallOp,
        args: Vec<FamilyOperand>,
        dst: FamilyPlace,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    Call {
        callee_slot: usize,
        args: Vec<FamilyOperand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    CallNe {
        callee_slot: usize,
        args: Vec<FamilyOperand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    CallVia {
        via: FamilyCallVia,
        callee_slot: usize,
        args: Vec<FamilyOperand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    Drop {
        place: FamilyPlace,
        target: u32,
        unwind: ir::UnwindAction,
    },
    Ret,
    UnwindResume,
    Unreachable,
    Unsupported,
}

impl FamilyTerminator {
    pub fn instantiate(&self, gen_args: &FamilyGenArgs) -> Result<ir::Terminator, String> {
        Ok(match self {
            Self::Goto { block } => ir::Terminator::Goto { block: *block },
            Self::SwitchInt { operand, targets, otherwise } => ir::Terminator::SwitchInt {
                operand: operand.instantiate(gen_args)?,
                targets: targets.clone(),
                otherwise: *otherwise,
            },
            Self::Assert { cond, expected, msg, target, unwind } => ir::Terminator::Assert {
                cond: cond.instantiate(gen_args)?,
                expected: *expected,
                msg: *msg,
                target: *target,
                unwind: *unwind,
            },
            Self::CoreCall { op, args, dst, target, unwind } => ir::Terminator::CoreCall {
                op: op.instantiate(gen_args)?,
                args: args
                    .iter()
                    .map(|a| a.instantiate(gen_args))
                    .collect::<Result<Vec<_>, _>>()?,
                dst: dst.instantiate(gen_args)?,
                target: *target,
                unwind: *unwind,
            },
            Self::Call { callee_slot, args, dst, target, unwind } => {
                let &callee = gen_args
                    .callees
                    .get(*callee_slot)
                    .ok_or_else(|| format!("missing callee slot {callee_slot} in GenArgs"))?;
                ir::Terminator::Call {
                    callee,
                    args: args
                        .iter()
                        .map(|a| a.instantiate(gen_args))
                        .collect::<Result<Vec<_>, _>>()?,
                    dst: *dst,
                    target: *target,
                    unwind: *unwind,
                }
            }
            Self::CallNe { callee_slot, args, dst, target, unwind } => {
                let &eq_callee = gen_args
                    .callees
                    .get(*callee_slot)
                    .ok_or_else(|| format!("missing callee slot {callee_slot} in GenArgs"))?;
                ir::Terminator::CallNe {
                    eq_callee,
                    args: args
                        .iter()
                        .map(|a| a.instantiate(gen_args))
                        .collect::<Result<Vec<_>, _>>()?,
                    dst: *dst,
                    target: *target,
                    unwind: *unwind,
                }
            }
            Self::CallVia { via, callee_slot, args, dst, target, unwind } => {
                let &callee = gen_args
                    .callees
                    .get(*callee_slot)
                    .ok_or_else(|| format!("missing callee slot {callee_slot} in GenArgs"))?;
                ir::Terminator::CallVia {
                    via: via.instantiate(gen_args)?,
                    callee,
                    args: args
                        .iter()
                        .map(|a| a.instantiate(gen_args))
                        .collect::<Result<Vec<_>, _>>()?,
                    dst: *dst,
                    target: *target,
                    unwind: *unwind,
                }
            }
            Self::Drop { place, target, unwind } => ir::Terminator::Drop {
                place: place.instantiate(gen_args)?,
                target: *target,
                unwind: *unwind,
            },
            Self::Ret => ir::Terminator::Ret,
            Self::UnwindResume => ir::Terminator::UnwindResume,
            Self::Unreachable => ir::Terminator::Unreachable,
            Self::Unsupported => ir::Terminator::Unsupported,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyBlock {
    pub statements: Vec<FamilyStatement>,
    pub terminator: FamilyTerminator,
    pub cleanup: bool,
}

/// Open `GenArgs`-parameterized MIR body for a crate-local generic item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FamilyBody {
    pub schema: FamilySchema,
    pub arg_count: usize,
    pub is_unsafe: bool,
    pub abi: ir::AbiKind,
    pub local_tys: Vec<FamilyTy>,
    pub blocks: Vec<FamilyBlock>,
    pub hypotheses: HypSpec,
}

impl FamilyBody {
    /// Specialize this body family at closed [`FamilyGenArgs`] and validate the
    /// resulting [`ir::Body`].
    pub fn instantiate_concrete(&self, args: &FamilyGenArgs) -> Result<ir::Body, String> {
        if args.tys.len() != self.schema.tys.len() {
            return Err(format!(
                "GenArgs.tys length {} disagrees with schema length {}",
                args.tys.len(),
                self.schema.tys.len()
            ));
        }
        if args.consts.len() != self.schema.consts.len() {
            return Err(format!(
                "GenArgs.consts length {} disagrees with schema length {}",
                args.consts.len(),
                self.schema.consts.len()
            ));
        }
        if args.layouts.len() != self.schema.layouts.len() {
            return Err(format!(
                "GenArgs.layouts length {} disagrees with schema length {}",
                args.layouts.len(),
                self.schema.layouts.len()
            ));
        }
        if args.callees.len() != self.schema.callees.len() {
            return Err(format!(
                "GenArgs.callees length {} disagrees with schema length {}",
                args.callees.len(),
                self.schema.callees.len()
            ));
        }
        if args.inst_name.is_empty() {
            return Err("GenArgs.inst_name must be non-empty".into());
        }

        let local_tys =
            self.local_tys.iter().map(|t| t.instantiate(args)).collect::<Result<Vec<_>, _>>()?;

        let blocks = self
            .blocks
            .iter()
            .map(|blk| {
                let statements = blk
                    .statements
                    .iter()
                    .map(|stmt| stmt.instantiate(&local_tys, args))
                    .collect::<Result<Vec<_>, _>>()?;
                let terminator = blk.terminator.instantiate(args)?;
                Ok(ir::Block { statements, terminator, cleanup: blk.cleanup })
            })
            .collect::<Result<Vec<_>, String>>()?;

        let body = ir::Body::try_new_with_callees_and_abi(
            self.arg_count,
            self.is_unsafe,
            local_tys,
            blocks,
            args.inst_name.clone(),
            Default::default(),
            self.abi,
        )?;
        Ok(body)
    }
}
