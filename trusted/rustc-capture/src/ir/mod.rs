// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Owned capture data. Metadata and semantic constructors stay separate so that
//! Rust names and paths never become executable Lean source.

mod body;
mod rvalues;
mod serialize;
mod terminators;
mod types;

#[cfg(test)]
mod tests;

pub use body::{Block, Body};
pub(crate) use body::{
    dead_local_ty, validate_local_tb_fragment, validate_local_ty_fragment,
    validate_local_tys_for_mode,
};
pub use rvalues::{
    AliasingMode, BinOp, CastKind, Operand, Place, PlaceElem, Rvalue, Statement, UnOp,
};
pub(crate) use rvalues::is_coerce_shared_struct_pair_v2;
pub use serialize::{
    CensusItem, Compiler, Configuration, CrateType, DriverIdentity, DriverLinkage, ExcludedTrait,
    FamilyShardEntry, Instantiation, Manifest, PanicStrategy, Program, Scope, SelectedBody,
    SelectedFamily, SourceFile, StdlibCrate,
    Unsupported,
};
pub use terminators::{
    AbiKind, AssertKind, CallVia, CoreCallOp, FutexEff, SysrootNumKind, SysrootNumOp, Terminator,
    UnwindAction, UnwindTerminateReason, VTableDesc, VTableMethodEntry,
};
#[cfg(test)]
pub use types::check_use_retag;
pub use types::{
    AdtEnumLayout, AdtEnumTy, AdtTagEncoding, ConstLit, EnumTagRepr, EnumTy, FloatWidth, IntTy,
    IntWidth,
    KeyedEnum, MAX_SIMD_LANES, Mutability, OptionHandleNicheKind, RodataByte, SimdElemTy,
    StructTy, TbFreezeSpan, TbLocalFacts, Ty, UnionTy, check_enum_instance_ids,
    check_niche_option_handle_layout, check_synthetic_struct_ids, check_synthetic_union_ids, check_vec_layout, simd_admitted,
    synthetic_struct_id,
    validate_constant,
};

// Version 4 widens integer widths to include `i128` (`IntWidth::I128`), encodes
// 128-bit bit-pattern fields (`ConstLit::Scalar.bits`, `EnumTy.discriminants`,
// and `Terminator::SwitchInt.targets`) as canonical base-10 strings so JSON
// consumers without arbitrary-precision numbers round-trip `0..=u128::MAX`
// losslessly, adds `Ty::{Char, Ordering, OverflowPair}`, `UnOp::{Not, Neg}`,
// `CastKind::IntToInt`, `BinOp::{Div, Rem, AddWithOverflow, SubWithOverflow,
// MulWithOverflow, Cmp}`, and `Rvalue::{Unary, Cast}`, and enforces static
// operand and destination typing across binary, unary, cast, discriminant, and
// switch operations. Version 5 adds `Terminator::{Call, SysrootCall}` with
// their `SysrootNumOp` (`SysrootNumKind`) payloads, and
// `BinOp::{AddUnchecked, SubUnchecked, MulUnchecked}`.
pub const SCHEMA_VERSION: u32 = 5;
pub const COMPILER_COMMIT: &str = "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1";
pub const COMPILER_VERSION: &str = "1.98.0-nightly (f8a08b688 2026-05-30)";
