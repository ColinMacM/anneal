// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Foreign-ABI export manifest parsing, [`ForeignEntryContract`] construction,
//! and strict receipt-envelope validation.
//!
//! Pure, OS-I/O-free logic shared between `cargo anneal verify`,
//! `cargo anneal inspect`, and human-readable receipt rendering.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::core::{
    digest::{is_sha256_hex, sha256_bytes},
    inspect::strict_json::{ObjectCursor, StrictJsonDom},
};

pub const EXPECTED_FFI_EXPORTS_SCHEMA_VERSION: u32 = 1;

/// Byte ceiling for strict DOM parsing of retained `capture.json` and
/// `ffi_exports.json` artifacts (matching `MAX_ARTIFACT_FILE_BYTES`).
const MAX_FOREIGN_ARTIFACT_JSON_BYTES: usize = 128 * 1024 * 1024;

/// Strict JSON container depth bound for `capture.json` and `ffi_exports.json`.
///
/// Sits cleanly above both `parse_capture_receipt`'s 128-level limit (plus
/// outer envelope) and `MAX_FFI_TYPE_DEPTH = 64` nested 1-tuples (2 JSON
/// containers per tuple + outer manifest envelope = 134 containers).
pub const MAX_FOREIGN_ARTIFACT_JSON_DEPTH: usize = 256;

/// Maximum recursive traversal depth across nested `FfiType` and layout graph
/// edges during `collect_referenced_layouts` (matching `rustc-capture`'s
/// `MAX_FFI_TYPE_DEPTH`). Structural validity classification uses iterative
/// post-order traversal without a depth cutoff so memoized record validity
/// never disagrees with `rustc-capture`'s `ValidityReasonCollector`.
const MAX_LAYOUT_WALK_DEPTH: usize = 64;

/// Canonical baseline byte-initialization parameter clause statement shared
/// between contract construction and receipt diffing.
pub(crate) fn canonical_baseline_param_statement(param_name: &str) -> String {
    format!(
        "Parameter `{param_name}` carries Rust's baseline byte-initialization validity \
         requirement: all non-padding bytes must be initialized before entry (applies to \
         integers, raw pointers, Option<extern \"C\" fn>, and #[repr(C)] aggregates, in contrast \
         to MaybeUninit<T>)."
    )
}

/// Fixed ambient clause IDs required on every [`ForeignEntryContract`].
pub const REQUIRED_AMBIENT_CLAUSE_IDS: &[&str] = &[
    "ambient.prototype_match",
    "ambient.symbol_binding",
    "ambient.caller_memory_model",
    "ambient.call_isolation",
    "ambient.psabi_entry_state",
    "ambient.panic_link_consistency",
];

/// Static narrowing assumption recorded in `receipt.assumptions` whenever
/// verified foreign-ABI exports are present.
pub const FOREIGN_ENTRY_RECEIPT_ASSUMPTION: &str = "foreign-ABI export caller obligations are \
    disclosed in foreign_entry_contracts (including baseline byte-initialization validity for \
    non-flagged parameters, in contrast to MaybeUninit<T>, plus any extra-validity warnings)";

/// Calling convention recorded on a captured foreign-ABI body or contract.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ForeignEntryAbi {
    pub kind: String,
    pub unwind: bool,
}

/// Source category of a [`CallerClause`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CallerClauseSource {
    EntryValidity,
    SafetyPre,
    Ambient,
    Protocol,
}

/// Discharge level of a [`CallerClause`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CallerClauseDischarge {
    Residual,
    ByCTyping,
    ByBuildAssert,
    ByFfiCheck,
    ByWrapperProof { theorem: String },
    ByLinkedTheorem { theorem: String },
}

/// One explicit caller obligation in a [`ForeignEntryContract`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallerClause {
    pub id: String,
    pub source: CallerClauseSource,
    pub statement: String,
    pub discharge: CallerClauseDischarge,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evidence_hash: Option<String>,
}

/// Non-fatal first-rung warning emitted for parameters carrying extra Rust
/// validity requirements beyond baseline byte initialization.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ForeignEntryWarning {
    pub code: String,
    pub parameter: String,
    pub message: String,
}

/// Receipt contract describing all caller obligations for one admitted
/// foreign-ABI entry point (`abi != .rust`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ForeignEntryContract {
    pub symbol: String,
    pub abi: ForeignEntryAbi,
    pub rust_identity: String,
    pub signature_hash: String,
    pub manifest_hash: String,
    pub theorem: String,
    pub clauses: Vec<CallerClause>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<ForeignEntryWarning>,
}

/// Minimal captured-body metadata used to cross-check `ffi_exports.json`
/// against `capture.json` fail-closed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapturedForeignBody {
    pub rust_identity: String,
    pub arg_count: usize,
    pub requires_safety_pre: bool,
    pub abi: ForeignEntryAbi,
}

/// Foreign-ABI capture summary extracted from retained `capture.json` bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapturedForeignCaptureInfo {
    /// `Some(true)` if `configuration.allow_foreign_exports` is `true`,
    /// `Some(false)` if `configuration` is present and omits the flag, or
    /// `None` for legacy/stub `capture.json` files without `configuration`.
    pub allow_foreign_exports: Option<bool>,
    /// `configuration.target` from the retained `capture.json`, when present.
    pub target: Option<String>,
    pub foreign_bodies: Vec<CapturedForeignBody>,
}

#[derive(Deserialize)]
struct CaptureJsonRoot {
    #[serde(default)]
    configuration: Option<Value>,
    #[serde(default)]
    program: Option<CaptureJsonProgram>,
}

#[derive(Deserialize)]
struct CaptureJsonProgram {
    bodies: Vec<CaptureJsonBody>,
}

#[derive(Deserialize)]
struct CaptureJsonBody {
    arg_count: usize,
    identity: String,
    #[serde(rename = "is_unsafe")]
    requires_safety_pre: bool,
    #[serde(default)]
    is_external: bool,
    #[serde(default)]
    abi: CaptureJsonAbi,
}

#[derive(Default, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum CaptureJsonAbi {
    #[default]
    Rust,
    C {
        unwind: bool,
    },
    System {
        unwind: bool,
    },
}

/// Extract `configuration.allow_foreign_exports` and all non-external
/// foreign-ABI bodies from raw `capture.json` bytes so
/// `cargo anneal inspect --verify-artifacts` can cross-check retained FFI
/// manifests and receipt contracts without OS I/O.
///
/// When `require_foreign_metadata` is `true` (the receipt carries FFI export
/// metadata or `configuration.allow_foreign_exports = true`), a missing
/// `configuration` or `program` section fails closed; when `false`, minimal
/// stub `capture.json` files without those sections return empty metadata
/// while every real capture is checked in full.
pub fn extract_captured_foreign_info_from_capture_json(
    capture_bytes: &[u8],
    require_foreign_metadata: bool,
) -> Result<CapturedForeignCaptureInfo, String> {
    extract_captured_foreign_info_from_capture_json_with_max_bytes(
        capture_bytes,
        require_foreign_metadata,
        None,
        MAX_FOREIGN_ARTIFACT_JSON_BYTES,
    )
}

/// Same as [`extract_captured_foreign_info_from_capture_json`] with an
/// optional expected receipt target triple and an explicit `max_bytes` ceiling
/// (forwarding `--max-receipt-bytes` when larger than the default artifact
/// cap).
///
/// When `expected_target` is `Some(t)`, external foreign-ABI stubs are also
/// validated against `t`, preventing a non-Linux receipt from passing
/// inspection when paired with a Linux `capture.json` containing an
/// `extern "system"` stub.
pub(crate) fn parse_retained_capture_dom(
    capture_bytes: &[u8],
    max_bytes: usize,
) -> Result<Value, String> {
    StrictJsonDom::parse_with_limits(capture_bytes, max_bytes, MAX_FOREIGN_ARTIFACT_JSON_DEPTH)
        .map_err(|e| format!("malformed retained capture.json: {e}"))
}

pub fn extract_captured_foreign_info_from_capture_json_with_max_bytes(
    capture_bytes: &[u8],
    require_foreign_metadata: bool,
    expected_target: Option<&str>,
    max_bytes: usize,
) -> Result<CapturedForeignCaptureInfo, String> {
    let dom = parse_retained_capture_dom(capture_bytes, max_bytes)?;
    extract_captured_foreign_info_from_dom(dom, require_foreign_metadata, expected_target)
}

pub(crate) fn extract_captured_foreign_info_from_dom(
    dom: Value,
    require_foreign_metadata: bool,
    expected_target: Option<&str>,
) -> Result<CapturedForeignCaptureInfo, String> {
    let root: CaptureJsonRoot =
        serde_json::from_value(dom).map_err(|e| format!("malformed retained capture.json: {e}"))?;
    let (allow_foreign_exports, target) = match root.configuration {
        Some(cfg) => {
            let Some(obj) = cfg.as_object() else {
                return Err(
                    "malformed retained capture.json: `configuration` must be an object".into()
                );
            };
            let allow = match obj.get("allow_foreign_exports") {
                None => Some(false),
                Some(Value::Bool(true)) => Some(true),
                Some(Value::Bool(false)) => {
                    return Err(
                        "malformed retained capture.json: `configuration.allow_foreign_exports` \
                         must be omitted rather than false"
                            .into(),
                    );
                }
                Some(_) => {
                    return Err(
                        "malformed retained capture.json: `configuration.allow_foreign_exports` \
                         must be a boolean"
                            .into(),
                    );
                }
            };
            let target = match obj.get("target") {
                None => None,
                Some(Value::String(t)) => Some(t.clone()),
                Some(_) => {
                    return Err(
                        "malformed retained capture.json: `configuration.target` must be a string"
                            .into(),
                    );
                }
            };
            (allow, target)
        }
        None => {
            if require_foreign_metadata {
                return Err("malformed retained capture.json: missing field `configuration`".into());
            }
            (None, None)
        }
    };
    let Some(program) = root.program else {
        if require_foreign_metadata {
            return Err("malformed retained capture.json: missing field `program`".into());
        }
        return Ok(CapturedForeignCaptureInfo {
            allow_foreign_exports,
            target,
            foreign_bodies: Vec::new(),
        });
    };
    let mut foreign_bodies = Vec::new();
    for body in program.bodies {
        let abi = match body.abi {
            CaptureJsonAbi::Rust => continue,
            CaptureJsonAbi::C { unwind } => ForeignEntryAbi { kind: "c".to_owned(), unwind },
            CaptureJsonAbi::System { unwind } => {
                ForeignEntryAbi { kind: "system".to_owned(), unwind }
            }
        };
        if body.is_external {
            validate_external_foreign_stub_abi(
                &body.identity,
                &abi,
                target.as_deref(),
                "retained capture.json contains",
            )?;
            if let Some(exp) = expected_target {
                validate_external_foreign_stub_abi(
                    &body.identity,
                    &abi,
                    Some(exp),
                    "retained capture.json under receipt target contains",
                )?;
            }
            continue;
        }
        foreign_bodies.push(CapturedForeignBody {
            rust_identity: body.identity,
            arg_count: body.arg_count,
            requires_safety_pre: body.requires_safety_pre,
            abi,
        });
    }
    Ok(CapturedForeignCaptureInfo { allow_foreign_exports, target, foreign_bodies })
}

/// Validate an external foreign-ABI stub (`body.is_external == true`).
///
/// Outgoing non-unwinding `extern "C"` and Linux `extern "system"` declarations
/// admitted via `--assume-stub` are external callee stubs rather than exported
/// entry points, so they do not require `allow_foreign_exports` or
/// `ffi_exports.json`. Unwinding foreign stub ABIs (`abi.unwind == true`) and
/// `extern "system"` stubs on non-Linux or unknown targets fail closed.
pub fn validate_external_foreign_stub_abi(
    identity: &str,
    abi: &ForeignEntryAbi,
    target: Option<&str>,
    context: &str,
) -> Result<(), String> {
    if abi.unwind {
        return Err(format!(
            "{context} external unwinding foreign-ABI body `{identity}` \
             (unwinding foreign-ABI external stubs are unsupported)"
        ));
    }
    match abi.kind.as_str() {
        "c" => Ok(()),
        "system" => match target {
            Some(t) if is_linux_target_triple(t) => Ok(()),
            Some(t) => Err(format!(
                "{context} external `system` foreign-ABI body `{identity}` on non-Linux target \
                 `{t}` (only Linux `extern \"system\"` external stubs are supported)"
            )),
            None => Err(format!(
                "{context} external `system` foreign-ABI body `{identity}` without \
                 `configuration.target` (cannot verify Linux target)"
            )),
        },
        other => Err(format!(
            "{context} external foreign-ABI body `{identity}` with unsupported ABI `{other}`"
        )),
    }
}

/// Residual caller/linker obligation recorded in `ffi_exports.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiAmbientObligation {
    pub id: String,
    pub status: String,
    pub statement: String,
}

/// How an exported symbol name was bound by `rustc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SymbolBindingKind {
    ExportName,
    NoMangle,
    Mangled,
}

/// Validity classification for a foreign-ABI parameter.
///
/// Both classes carry Rust validity obligations: `BaselineInitialized` types
/// (integers, raw pointers, `Option<extern "C" fn>`, and `#[repr(C)]`
/// aggregates of these) still require all non-padding bytes to be initialized
/// (in contrast to `MaybeUninit<T>`), while `ExtraValidity` types additionally
/// impose bit-pattern, alignment, non-null, or aliasing requirements.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ParamValidityClass {
    BaselineInitialized,
    ExtraValidity,
}

/// Target psABI pass mode reported by `rustc`'s `fn_abi_of_instance`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "mode", rename_all = "snake_case", deny_unknown_fields)]
pub enum FfiPassMode {
    Ignore,
    Direct {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        ext: Option<String>,
    },
    Pair,
    Cast {
        pad_i32: bool,
    },
    Indirect {
        on_stack: bool,
    },
}

/// Structural Rust type description mirrored 1:1 from
/// `trusted/rustc-capture/src/ffi_exports.rs`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum FfiType {
    Void {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Bool {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Char {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Int {
        bits: u64,
        signed: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        c_alias: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Float {
        bits: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        c_alias: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Ptr {
        pointee: Box<FfiType>,
        is_const: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Ref {
        pointee: Box<FfiType>,
        is_mut: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    NonNull {
        pointee: Box<FfiType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Box {
        pointee: Box<FfiType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Vec {
        elem: Box<FfiType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    FnPtr {
        abi: String,
        is_unsafe: bool,
        optional: bool,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        c_variadic: bool,
        params: Vec<FfiType>,
        ret: Box<FfiType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Array {
        elem: Box<FfiType>,
        len: u64,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Slice {
        elem: Box<FfiType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Str {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Tuple {
        elems: Vec<FfiType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Record {
        rust_name: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Enum {
        rust_name: String,
        is_fieldless: bool,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Option {
        inner: Box<FfiType>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
    Opaque {
        description: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        source_alias: Option<String>,
    },
}

/// Representation attributes extracted from `AdtDef::repr()`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiReprFlags {
    pub c: bool,
    pub transparent: bool,
    pub packed: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub align_bytes: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pack_bytes: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub int_repr: Option<String>,
}

/// One field layout of a `#[repr(..)]` struct, union, or enum variant.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiFieldLayout {
    pub name: String,
    pub offset_bytes: u64,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub ty: FfiType,
}

/// Layout and representation metadata for a struct or union appearing by-value
/// or behind a pointer in an export signature.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiRecordLayout {
    pub rust_name: String,
    pub is_union: bool,
    pub repr: FfiReprFlags,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub fields: Vec<FfiFieldLayout>,
}

/// One enum variant discriminant entry (plus payload field layouts, when any).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiEnumVariant {
    pub name: String,
    pub value_str: String,
    pub raw_bits_hex: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<FfiFieldLayout>,
}

/// Concrete in-memory discriminant tag representation extracted from `rustc`'s
/// `layout_of`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum FfiEnumTagEncoding {
    Empty,
    Single {
        inhabited_variant: usize,
    },
    Direct {
        tag_offset_bytes: u64,
        tag_bits: u64,
        tag_signed: bool,
    },
    Niche {
        tag_offset_bytes: u64,
        tag_bits: u64,
        tag_signed: bool,
        untagged_variant: usize,
        niche_variants_start: usize,
        niche_variants_end: usize,
        niche_start: String,
    },
}

/// Layout, representation, tag encoding, declared discriminant set, and variant
/// payload layouts for an enum appearing by-value or behind a pointer in an
/// export signature.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiEnumLayout {
    pub rust_name: String,
    pub is_fieldless: bool,
    pub repr: FfiReprFlags,
    pub size_bytes: u64,
    pub align_bytes: u64,
    pub discr_bits: u64,
    pub discr_signed: bool,
    pub tag_encoding: FfiEnumTagEncoding,
    pub discriminants: Vec<FfiEnumVariant>,
}

/// Deserialized `ffi_exports.json` emitted by `anneal-rustc-capture`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiExportsManifestFile {
    pub schema_version: u32,
    pub target: String,
    pub pointer_bits: u64,
    pub c_char_signed: bool,
    pub ambient_obligations: Vec<FfiAmbientObligation>,
    pub exports: Vec<FfiExportManifestEntry>,
    #[serde(default)]
    pub records: Vec<FfiRecordLayout>,
    #[serde(default)]
    pub enums: Vec<FfiEnumLayout>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiExportManifestAbi {
    pub kind: String,
    pub unwind: bool,
    pub c_variadic: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiExportManifestEntry {
    pub rust_identity: String,
    pub symbol: String,
    pub symbol_binding: SymbolBindingKind,
    #[serde(rename = "is_unsafe")]
    pub requires_safety_pre: bool,
    pub abi: FfiExportManifestAbi,
    pub params: Vec<FfiExportManifestParam>,
    pub ret: FfiExportManifestReturn,
    pub signature_sha256: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiExportManifestParam {
    pub index: usize,
    pub name: String,
    pub ty: FfiType,
    pub pass_mode: FfiPassMode,
    pub validity_class: ParamValidityClass,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extra_validity_reasons: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FfiExportManifestReturn {
    pub ty: FfiType,
    pub pass_mode: FfiPassMode,
}

/// Compute the canonical per-export `signature_sha256` digest matching
/// `trusted/rustc-capture/src/ffi_exports.rs::compute_signature_sha256`.
#[allow(clippy::too_many_arguments)]
pub fn compute_export_signature_sha256(
    target: &str,
    pointer_bits: u64,
    c_char_signed: bool,
    export: &FfiExportManifestEntry,
    records: &BTreeMap<String, FfiRecordLayout>,
    enums: &BTreeMap<String, FfiEnumLayout>,
) -> Result<String, String> {
    #[derive(Serialize)]
    struct CanonicalSig<'a> {
        target: &'a str,
        pointer_bits: u64,
        c_char_signed: bool,
        rust_identity: &'a str,
        symbol: &'a str,
        symbol_binding: SymbolBindingKind,
        is_unsafe: bool,
        abi: &'a FfiExportManifestAbi,
        params: &'a [FfiExportManifestParam],
        ret: &'a FfiExportManifestReturn,
        records: &'a BTreeMap<String, FfiRecordLayout>,
        enums: &'a BTreeMap<String, FfiEnumLayout>,
    }
    let bytes = serde_json::to_vec(&CanonicalSig {
        target,
        pointer_bits,
        c_char_signed,
        rust_identity: &export.rust_identity,
        symbol: &export.symbol,
        symbol_binding: export.symbol_binding,
        is_unsafe: export.requires_safety_pre,
        abi: &export.abi,
        params: &export.params,
        ret: &export.ret,
        records,
        enums,
    })
    .map_err(|e| format!("failed to serialize export signature for hashing: {e}"))?;
    Ok(sha256_bytes(&bytes))
}

fn is_valid_raw_bits_hex(raw: &str) -> bool {
    if matches!(raw, "uninhabited" | "untagged" | "none") {
        return true;
    }
    let Some(hex) = raw.strip_prefix("0x") else {
        return false;
    };
    !hex.is_empty() && hex.len() <= 32 && hex.bytes().all(|b| b.is_ascii_hexdigit())
}

fn validate_pass_mode(mode: &FfiPassMode, ctx: &str) -> Result<(), String> {
    if let FfiPassMode::Direct { ext: Some(ext) } = mode
        && !matches!(ext.as_str(), "sext" | "zext")
    {
        return Err(format!("invalid pass_mode ext `{ext}` for {ctx}"));
    }
    Ok(())
}

fn collect_referenced_layouts(
    ty: &FfiType,
    all_records: &BTreeMap<&str, &FfiRecordLayout>,
    all_enums: &BTreeMap<&str, &FfiEnumLayout>,
    out_records: &mut BTreeMap<String, FfiRecordLayout>,
    out_enums: &mut BTreeMap<String, FfiEnumLayout>,
    export_id: &str,
    depth: usize,
) -> Result<(), String> {
    if depth > MAX_LAYOUT_WALK_DEPTH {
        return Err(format!(
            "ffi_exports.json export `{export_id}` exceeds maximum layout nesting depth \
             ({MAX_LAYOUT_WALK_DEPTH})"
        ));
    }
    let next_depth = depth + 1;
    match ty {
        FfiType::Void { .. }
        | FfiType::Bool { .. }
        | FfiType::Char { .. }
        | FfiType::Int { .. }
        | FfiType::Float { .. }
        | FfiType::Str { .. }
        | FfiType::Opaque { .. } => Ok(()),
        FfiType::Ptr { pointee, .. }
        | FfiType::Ref { pointee, .. }
        | FfiType::NonNull { pointee, .. }
        | FfiType::Box { pointee, .. } => collect_referenced_layouts(
            pointee,
            all_records,
            all_enums,
            out_records,
            out_enums,
            export_id,
            next_depth,
        ),
        FfiType::Vec { elem, .. } | FfiType::Array { elem, .. } | FfiType::Slice { elem, .. } => {
            collect_referenced_layouts(
                elem,
                all_records,
                all_enums,
                out_records,
                out_enums,
                export_id,
                next_depth,
            )
        }
        FfiType::Option { inner, .. } => collect_referenced_layouts(
            inner,
            all_records,
            all_enums,
            out_records,
            out_enums,
            export_id,
            next_depth,
        ),
        FfiType::Tuple { elems, .. } => {
            for elem in elems {
                collect_referenced_layouts(
                    elem,
                    all_records,
                    all_enums,
                    out_records,
                    out_enums,
                    export_id,
                    next_depth,
                )?;
            }
            Ok(())
        }
        FfiType::FnPtr { params, ret, .. } => {
            for p in params {
                collect_referenced_layouts(
                    p,
                    all_records,
                    all_enums,
                    out_records,
                    out_enums,
                    export_id,
                    next_depth,
                )?;
            }
            collect_referenced_layouts(
                ret,
                all_records,
                all_enums,
                out_records,
                out_enums,
                export_id,
                next_depth,
            )
        }
        FfiType::Record { rust_name, .. } => {
            let Some(&layout) = all_records.get(rust_name.as_str()) else {
                return Err(format!(
                    "ffi_exports.json export `{export_id}` references missing record layout \
                     `{rust_name}`"
                ));
            };
            if out_records.contains_key(rust_name) {
                return Ok(());
            }
            out_records.insert(rust_name.clone(), layout.clone());
            for field in &layout.fields {
                collect_referenced_layouts(
                    &field.ty,
                    all_records,
                    all_enums,
                    out_records,
                    out_enums,
                    export_id,
                    next_depth,
                )?;
            }
            Ok(())
        }
        FfiType::Enum { rust_name, is_fieldless, .. } => {
            let Some(&layout) = all_enums.get(rust_name.as_str()) else {
                return Err(format!(
                    "ffi_exports.json export `{export_id}` references missing enum layout \
                     `{rust_name}`"
                ));
            };
            if layout.is_fieldless != *is_fieldless {
                return Err(format!(
                    "ffi_exports.json export `{export_id}` enum `{rust_name}` disagrees on \
                     `is_fieldless` with enum layout table"
                ));
            }
            if out_enums.contains_key(rust_name) {
                return Ok(());
            }
            out_enums.insert(rust_name.clone(), layout.clone());
            for variant in &layout.discriminants {
                for field in &variant.fields {
                    collect_referenced_layouts(
                        &field.ty,
                        all_records,
                        all_enums,
                        out_records,
                        out_enums,
                        export_id,
                        next_depth,
                    )?;
                }
            }
            Ok(())
        }
    }
}

/// Returns `true` iff `target` is a Linux target triple
/// (`<arch>-<vendor>-linux[-<env>]`, excluding Android), matching
/// `rustc-capture`'s `Os::Linux` gate for `extern "system"`.
fn is_linux_target_triple(target: &str) -> bool {
    let mut parts = target.split('-');
    let _arch = parts.next();
    let _vendor = parts.next();
    matches!(parts.next(), Some("linux")) && !matches!(parts.next(), Some("android"))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum LayoutNode<'a> {
    Record(&'a str),
    Enum(&'a str),
}

impl<'a> LayoutNode<'a> {
    fn display_kind(self) -> &'static str {
        match self {
            Self::Record(_) => "record",
            Self::Enum(_) => "enum",
        }
    }

    fn rust_name(self) -> &'a str {
        match self {
            Self::Record(name) | Self::Enum(name) => name,
        }
    }
}

/// Push every directly contained by-value [`LayoutNode`] referenced inside `ty`
/// onto `out`, descending through by-value containers (`Array`, `Slice`,
/// `Tuple`, `Option`) and stopping at indirections (`Ptr`, `Ref`, `NonNull`,
/// `Box`, `Vec`, `FnPtr`) that validly break Rust's `E0072` infinite-size
/// recursion rule.
fn collect_direct_by_value_layout_children<'a>(ty: &'a FfiType, out: &mut Vec<LayoutNode<'a>>) {
    let mut work = vec![ty];
    while let Some(cur) = work.pop() {
        match cur {
            FfiType::Void { .. }
            | FfiType::Bool { .. }
            | FfiType::Char { .. }
            | FfiType::Int { .. }
            | FfiType::Float { .. }
            | FfiType::Str { .. }
            | FfiType::Opaque { .. }
            | FfiType::Ptr { .. }
            | FfiType::Ref { .. }
            | FfiType::NonNull { .. }
            | FfiType::Box { .. }
            | FfiType::Vec { .. }
            | FfiType::FnPtr { .. } => {}
            FfiType::Array { elem, .. } | FfiType::Slice { elem, .. } => work.push(elem),
            FfiType::Option { inner, .. } => work.push(inner),
            FfiType::Tuple { elems, .. } => {
                for elem in elems {
                    work.push(elem);
                }
            }
            FfiType::Record { rust_name, .. } => out.push(LayoutNode::Record(rust_name.as_str())),
            FfiType::Enum { rust_name, .. } => out.push(LayoutNode::Enum(rust_name.as_str())),
        }
    }
}

/// Fail-closed iterative 3-color DFS rejecting cyclic by-value `Record`/`Enum`
/// layout graphs (which `rustc` rejects with `E0072`) in `O(V + E)` time, while
/// permitting valid indirection-mediated recursive types (e.g.
/// `struct Node { next: *mut Node }`).
fn validate_acyclic_by_value_layouts(
    records: &BTreeMap<&str, &FfiRecordLayout>,
    enums: &BTreeMap<&str, &FfiEnumLayout>,
) -> Result<(), String> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum VisitState {
        Visiting,
        Visited,
    }

    let mut state: BTreeMap<LayoutNode<'_>, VisitState> = BTreeMap::new();
    let mut stack: Vec<(LayoutNode<'_>, bool)> = Vec::new();
    let mut children: Vec<LayoutNode<'_>> = Vec::new();

    let all_roots = records
        .keys()
        .map(|&name| LayoutNode::Record(name))
        .chain(enums.keys().map(|&name| LayoutNode::Enum(name)));

    for root in all_roots {
        if state.contains_key(&root) {
            continue;
        }
        stack.push((root, false));
        while let Some((node, exiting)) = stack.pop() {
            if exiting {
                state.insert(node, VisitState::Visited);
                continue;
            }
            match state.get(&node).copied() {
                Some(VisitState::Visited) => continue,
                Some(VisitState::Visiting) => {
                    return Err(format!(
                        "ffi_exports.json contains cyclic by-value {} layout `{}`",
                        node.display_kind(),
                        node.rust_name()
                    ));
                }
                None => {}
            }
            state.insert(node, VisitState::Visiting);
            stack.push((node, true));
            children.clear();
            match node {
                LayoutNode::Record(name) => {
                    if let Some(rec) = records.get(name) {
                        for field in &rec.fields {
                            collect_direct_by_value_layout_children(&field.ty, &mut children);
                        }
                    }
                }
                LayoutNode::Enum(name) => {
                    if let Some(en) = enums.get(name) {
                        for variant in &en.discriminants {
                            for field in &variant.fields {
                                collect_direct_by_value_layout_children(&field.ty, &mut children);
                            }
                        }
                    }
                }
            }
            for child in children.drain(..) {
                let exists = match child {
                    LayoutNode::Record(name) => records.contains_key(name),
                    LayoutNode::Enum(name) => enums.contains_key(name),
                };
                if !exists {
                    continue;
                }
                match state.get(&child).copied() {
                    Some(VisitState::Visiting) => {
                        return Err(format!(
                            "ffi_exports.json contains cyclic by-value {} layout `{}`",
                            child.display_kind(),
                            child.rust_name()
                        ));
                    }
                    Some(VisitState::Visited) => {}
                    None => stack.push((child, false)),
                }
            }
        }
    }
    Ok(())
}

/// Fail-closed iterative post-order check: returns `Ok(true)` whenever `ty`
/// structurally imposes extra Rust validity obligations beyond baseline byte
/// initialization (mirroring `ValidityReasonCollector` in
/// `trusted/rustc-capture/src/ffi_exports.rs`), and `Err(...)` if a cyclic
/// by-value record layout is encountered.
///
/// Valid Rust by-value record graphs are acyclic (enforced upfront by
/// [`validate_acyclic_by_value_layouts`]), and `StrictJsonDom` bounds nested
/// `FfiType` JSON container depth, so iterative evaluation with explicit
/// `visiting_records` cycle detection and post-order `memo` caching runs in
/// strictly linear `O(V + E)` time with zero call-stack overflow risk and no
/// artificial depth cutoff that could poison `memo` across shallow callers.
///
/// Note that layout-only niches (e.g. `NonZeroU32` represented as a `Record`
/// with a `u32` field) are marked `ExtraValidity` by capture's `layout_of`
/// check and are allowed to remain `ExtraValidity`, while any structurally
/// extra-validity type is forbidden from being downgraded to
/// `BaselineInitialized`.
fn ty_requires_structural_extra_validity<'a>(
    ty: &'a FfiType,
    records: &BTreeMap<&str, &'a FfiRecordLayout>,
    memo: &mut BTreeMap<String, bool>,
) -> Result<bool, String> {
    enum Frame<'a> {
        Record { rust_name: &'a str, fields: &'a [FfiFieldLayout], next_idx: usize, requires: bool },
        Tuple { elems: &'a [FfiType], next_idx: usize, requires: bool },
    }

    let mut visiting_records: BTreeSet<&'a str> = BTreeSet::new();
    let mut stack: Vec<Frame<'a>> = Vec::new();
    let mut current: Option<&'a FfiType> = Some(ty);
    let mut ret_val = false;

    loop {
        if let Some(mut node) = current.take() {
            // Unwrap single-child `Array` / `Slice` wrappers iteratively so
            // arbitrarily deep arrays consume O(1) explicit stack space.
            while let FfiType::Array { elem, .. } | FfiType::Slice { elem, .. } = node {
                node = elem;
            }

            match node {
                FfiType::Void { .. }
                | FfiType::Int { .. }
                | FfiType::Float { .. }
                | FfiType::Ptr { .. } => {
                    ret_val = false;
                }
                // Every enum carries restricted discriminant validity (matching
                // `ValidityReasonCollector`, which always records a reason).
                FfiType::Bool { .. }
                | FfiType::Char { .. }
                | FfiType::Ref { .. }
                | FfiType::NonNull { .. }
                | FfiType::Box { .. }
                | FfiType::Vec { .. }
                | FfiType::Str { .. }
                | FfiType::Opaque { .. }
                | FfiType::Enum { .. } => {
                    ret_val = true;
                }
                FfiType::FnPtr { optional, .. } => {
                    ret_val = !*optional;
                }
                FfiType::Option { inner, .. } => {
                    ret_val = match inner.as_ref() {
                        FfiType::NonNull { pointee, .. }
                            if !matches!(pointee.as_ref(), FfiType::Opaque { .. }) =>
                        {
                            false
                        }
                        FfiType::FnPtr { optional: false, .. } => false,
                        _ => true,
                    };
                }
                FfiType::Array { .. } | FfiType::Slice { .. } => {
                    unreachable!("Array/Slice wrappers were unwrapped above");
                }
                FfiType::Tuple { elems, .. } => {
                    if let Some((first, rest)) = elems.split_first() {
                        if !rest.is_empty() {
                            stack.push(Frame::Tuple { elems: rest, next_idx: 0, requires: false });
                        }
                        current = Some(first);
                    } else {
                        ret_val = false;
                    }
                }
                FfiType::Record { rust_name, .. } => {
                    if let Some(&cached) = memo.get(rust_name.as_str()) {
                        ret_val = cached;
                    } else if let Some(&rec) = records.get(rust_name.as_str()) {
                        if rec.is_union {
                            memo.insert(rec.rust_name.clone(), false);
                            ret_val = false;
                        } else if let Some(first) = rec.fields.first() {
                            if !visiting_records.insert(rec.rust_name.as_str()) {
                                return Err(format!(
                                    "ffi_exports.json contains cyclic by-value record layout `{}`",
                                    rec.rust_name
                                ));
                            }
                            stack.push(Frame::Record {
                                rust_name: rec.rust_name.as_str(),
                                fields: &rec.fields,
                                next_idx: 1,
                                requires: false,
                            });
                            current = Some(&first.ty);
                        } else {
                            memo.insert(rec.rust_name.clone(), false);
                            ret_val = false;
                        }
                    } else {
                        ret_val = true;
                    }
                }
            }
            continue;
        }

        match stack.last_mut() {
            None => return Ok(ret_val),
            Some(Frame::Tuple { elems, next_idx, requires }) => {
                *requires |= ret_val;
                if *next_idx < elems.len() {
                    let next = &elems[*next_idx];
                    *next_idx += 1;
                    current = Some(next);
                } else {
                    let final_req = *requires;
                    stack.pop();
                    ret_val = final_req;
                }
            }
            Some(Frame::Record { rust_name, fields, next_idx, requires }) => {
                *requires |= ret_val;
                if *next_idx < fields.len() {
                    let next = &fields[*next_idx].ty;
                    *next_idx += 1;
                    current = Some(next);
                } else {
                    let name = *rust_name;
                    let final_req = *requires;
                    stack.pop();
                    visiting_records.remove(name);
                    memo.insert(name.to_owned(), final_req);
                    ret_val = final_req;
                }
            }
        }
    }
}

/// Strictly validate all invariants of a parsed [`FfiExportsManifestFile`],
/// including `ambient_obligations`, record/enum layout tables (including
/// payload enums, `FfiEnumTagEncoding`, and `"uninhabited"` / `"untagged"` /
/// `"none"` discriminants), structural parameter validity classes, and exact
/// per-export `signature_sha256` recomputation.
pub fn validate_ffi_exports_manifest(manifest: &FfiExportsManifestFile) -> Result<(), String> {
    if manifest.schema_version != EXPECTED_FFI_EXPORTS_SCHEMA_VERSION {
        return Err(format!(
            "unsupported ffi_exports.json schema_version {} (expected {EXPECTED_FFI_EXPORTS_SCHEMA_VERSION})",
            manifest.schema_version
        ));
    }
    if manifest.pointer_bits != 64 {
        return Err(format!(
            "ffi_exports.json pointer_bits {} is unsupported (expected 64)",
            manifest.pointer_bits
        ));
    }
    if manifest.exports.is_empty() {
        return Err("ffi_exports.json must contain at least one export entry".into());
    }

    // Validate `ambient_obligations`: non-empty unique entries, strictly
    // recognized IDs with `status == "residual"` (so capture cannot add a
    // residual obligation that Receipt v3 silently drops), and mandatory
    // `ambient.symbol_binding`.
    let mut seen_ambient_ids = BTreeSet::new();
    let mut has_symbol_binding_ambient = false;
    for ob in &manifest.ambient_obligations {
        if ob.id.trim().is_empty() || ob.status.trim().is_empty() || ob.statement.trim().is_empty()
        {
            return Err("ffi_exports.json ambient_obligations entry has empty field".into());
        }
        if !seen_ambient_ids.insert(ob.id.as_str()) {
            return Err(format!(
                "duplicate ambient_obligations id `{}` in ffi_exports.json",
                ob.id
            ));
        }
        if ob.status != "residual" {
            return Err(format!(
                "ffi_exports.json ambient_obligations `{}` must have status `residual`, got `{}`",
                ob.id, ob.status
            ));
        }
        match ob.id.as_str() {
            "ambient.symbol_binding" => {
                has_symbol_binding_ambient = true;
            }
            other => {
                return Err(format!(
                    "ffi_exports.json contains unrecognized ambient_obligations id `{other}` \
                     (cannot silently drop from Receipt v3)"
                ));
            }
        }
    }
    if !has_symbol_binding_ambient {
        return Err(
            "ffi_exports.json is missing required `ambient.symbol_binding` in ambient_obligations"
                .into(),
        );
    }

    // Index and validate `records` and `enums`.
    let mut records_by_name: BTreeMap<&str, &FfiRecordLayout> = BTreeMap::new();
    for rec in &manifest.records {
        if rec.rust_name.trim().is_empty() {
            return Err("ffi_exports.json record layout has empty rust_name".into());
        }
        if rec.align_bytes == 0 || !rec.align_bytes.is_power_of_two() {
            return Err(format!(
                "ffi_exports.json record `{}` has invalid align_bytes {}",
                rec.rust_name, rec.align_bytes
            ));
        }
        if records_by_name.insert(rec.rust_name.as_str(), rec).is_some() {
            return Err(format!("duplicate record layout `{}` in ffi_exports.json", rec.rust_name));
        }
    }

    let mut enums_by_name: BTreeMap<&str, &FfiEnumLayout> = BTreeMap::new();
    for en in &manifest.enums {
        if en.rust_name.trim().is_empty() {
            return Err("ffi_exports.json enum layout has empty rust_name".into());
        }
        if en.align_bytes == 0 || !en.align_bytes.is_power_of_two() {
            return Err(format!(
                "ffi_exports.json enum `{}` has invalid align_bytes {}",
                en.rust_name, en.align_bytes
            ));
        }
        if enums_by_name.insert(en.rust_name.as_str(), en).is_some() {
            return Err(format!("duplicate enum layout `{}` in ffi_exports.json", en.rust_name));
        }
        match &en.tag_encoding {
            FfiEnumTagEncoding::Empty => {
                if !en.discriminants.iter().all(|v| v.raw_bits_hex == "uninhabited") {
                    return Err(format!(
                        "ffi_exports.json empty enum `{}` contains non-uninhabited variant",
                        en.rust_name
                    ));
                }
            }
            FfiEnumTagEncoding::Single { inhabited_variant } => {
                if *inhabited_variant >= en.discriminants.len() {
                    return Err(format!(
                        "ffi_exports.json single-variant enum `{}` has out-of-range \
                         inhabited_variant {}",
                        en.rust_name, inhabited_variant
                    ));
                }
            }
            FfiEnumTagEncoding::Direct { tag_bits, .. } => {
                if *tag_bits == 0 || *tag_bits > 128 {
                    return Err(format!(
                        "ffi_exports.json direct-tagged enum `{}` has invalid tag_bits {}",
                        en.rust_name, tag_bits
                    ));
                }
            }
            FfiEnumTagEncoding::Niche {
                tag_bits,
                untagged_variant,
                niche_variants_start,
                niche_variants_end,
                niche_start,
                ..
            } => {
                if *tag_bits == 0 || *tag_bits > 128 {
                    return Err(format!(
                        "ffi_exports.json niche-tagged enum `{}` has invalid tag_bits {}",
                        en.rust_name, tag_bits
                    ));
                }
                if *untagged_variant >= en.discriminants.len()
                    || *niche_variants_start > *niche_variants_end
                    || *niche_variants_end >= en.discriminants.len()
                {
                    return Err(format!(
                        "ffi_exports.json niche-tagged enum `{}` has out-of-range variant indices",
                        en.rust_name
                    ));
                }
                if niche_start.parse::<u128>().is_err() {
                    return Err(format!(
                        "ffi_exports.json niche-tagged enum `{}` has invalid niche_start `{}`",
                        en.rust_name, niche_start
                    ));
                }
            }
        }
        for variant in &en.discriminants {
            if variant.name.trim().is_empty() || variant.value_str.trim().is_empty() {
                return Err(format!(
                    "ffi_exports.json enum `{}` has variant with empty name or value_str",
                    en.rust_name
                ));
            }
            if !is_valid_raw_bits_hex(&variant.raw_bits_hex) {
                return Err(format!(
                    "ffi_exports.json enum `{}::{}` has invalid raw_bits_hex `{}`",
                    en.rust_name, variant.name, variant.raw_bits_hex
                ));
            }
            if en.is_fieldless && !variant.fields.is_empty() {
                return Err(format!(
                    "ffi_exports.json field-less enum `{}::{}` unexpectedly carries payload fields",
                    en.rust_name, variant.name
                ));
            }
        }
    }

    validate_acyclic_by_value_layouts(&records_by_name, &enums_by_name)?;

    let mut referenced_record_names = BTreeSet::new();
    let mut referenced_enum_names = BTreeSet::new();
    let mut extra_validity_memo = BTreeMap::new();
    for export in &manifest.exports {
        if export.abi.kind == "system" && !is_linux_target_triple(&manifest.target) {
            return Err(format!(
                "ffi_exports.json entry `{}` uses `extern \"system\"` on non-Linux target `{}`",
                export.rust_identity, manifest.target
            ));
        }
        validate_pass_mode(
            &export.ret.pass_mode,
            &format!("export `{}` return", export.rust_identity),
        )?;
        let mut export_records = BTreeMap::new();
        let mut export_enums = BTreeMap::new();
        for param in &export.params {
            validate_pass_mode(
                &param.pass_mode,
                &format!("export `{}` param `{}`", export.rust_identity, param.name),
            )?;
            collect_referenced_layouts(
                &param.ty,
                &records_by_name,
                &enums_by_name,
                &mut export_records,
                &mut export_enums,
                &export.rust_identity,
                0,
            )?;
            let structural_extra = ty_requires_structural_extra_validity(
                &param.ty,
                &records_by_name,
                &mut extra_validity_memo,
            )?;
            match param.validity_class {
                ParamValidityClass::BaselineInitialized => {
                    if !param.extra_validity_reasons.is_empty() {
                        return Err(format!(
                            "ffi_exports.json entry `{}` parameter `{}` marked \
                             baseline_initialized with non-empty extra_validity_reasons",
                            export.rust_identity, param.name
                        ));
                    }
                    if structural_extra {
                        return Err(format!(
                            "ffi_exports.json entry `{}` parameter `{}` has extra-validity type \
                             but was marked baseline_initialized",
                            export.rust_identity, param.name
                        ));
                    }
                }
                ParamValidityClass::ExtraValidity => {
                    if param.extra_validity_reasons.is_empty() {
                        return Err(format!(
                            "ffi_exports.json entry `{}` parameter `{}` marked extra_validity \
                             without reasons",
                            export.rust_identity, param.name
                        ));
                    }
                    if param.extra_validity_reasons.iter().any(|r| r.trim().is_empty()) {
                        return Err(format!(
                            "ffi_exports.json entry `{}` parameter `{}` contains blank \
                             extra_validity_reason",
                            export.rust_identity, param.name
                        ));
                    }
                }
            }
        }
        collect_referenced_layouts(
            &export.ret.ty,
            &records_by_name,
            &enums_by_name,
            &mut export_records,
            &mut export_enums,
            &export.rust_identity,
            0,
        )?;
        if !is_sha256_hex(&export.signature_sha256) {
            return Err(format!(
                "ffi_exports.json entry `{}` has invalid signature_sha256 `{}`",
                export.rust_identity, export.signature_sha256
            ));
        }
        let recomputed = compute_export_signature_sha256(
            &manifest.target,
            manifest.pointer_bits,
            manifest.c_char_signed,
            export,
            &export_records,
            &export_enums,
        )?;
        if !recomputed.eq_ignore_ascii_case(&export.signature_sha256) {
            return Err(format!(
                "ffi_exports.json entry `{}` signature_sha256 mismatch: expected `{recomputed}`, \
                 got `{}`",
                export.rust_identity, export.signature_sha256
            ));
        }
        referenced_record_names.extend(export_records.into_keys());
        referenced_enum_names.extend(export_enums.into_keys());
    }

    for name in records_by_name.keys() {
        if !referenced_record_names.contains(*name) {
            return Err(format!("ffi_exports.json contains unreferenced record layout `{name}`"));
        }
    }
    for name in enums_by_name.keys() {
        if !referenced_enum_names.contains(*name) {
            return Err(format!("ffi_exports.json contains unreferenced enum layout `{name}`"));
        }
    }

    Ok(())
}

/// Parse `ffi_exports.json` bytes strictly (`#[serde(deny_unknown_fields)]`),
/// verify schema version, target binding, layout tables, structural validity
/// classifications, and exact per-export `signature_sha256` hashes.
pub fn parse_ffi_exports_manifest(
    bytes: &[u8],
    expected_target: &str,
) -> Result<FfiExportsManifestFile, String> {
    parse_ffi_exports_manifest_with_max_bytes(
        bytes,
        expected_target,
        MAX_FOREIGN_ARTIFACT_JSON_BYTES,
    )
}

/// Same as [`parse_ffi_exports_manifest`] with an explicit `max_bytes` ceiling
/// (forwarding `--max-receipt-bytes` during retained artifact verification).
pub fn parse_ffi_exports_manifest_with_max_bytes(
    bytes: &[u8],
    expected_target: &str,
    max_bytes: usize,
) -> Result<FfiExportsManifestFile, String> {
    let dom = StrictJsonDom::parse_with_limits(bytes, max_bytes, MAX_FOREIGN_ARTIFACT_JSON_DEPTH)
        .map_err(|e| format!("malformed ffi_exports.json: {e}"))?;
    let manifest: FfiExportsManifestFile =
        serde_json::from_value(dom).map_err(|e| format!("malformed ffi_exports.json: {e}"))?;
    if manifest.schema_version != EXPECTED_FFI_EXPORTS_SCHEMA_VERSION {
        return Err(format!(
            "unsupported ffi_exports.json schema_version {} (expected {EXPECTED_FFI_EXPORTS_SCHEMA_VERSION})",
            manifest.schema_version
        ));
    }
    if manifest.target != expected_target {
        return Err(format!(
            "ffi_exports.json target `{}` differs from requested target `{expected_target}`",
            manifest.target
        ));
    }
    validate_ffi_exports_manifest(&manifest)?;
    Ok(manifest)
}

/// Cross-check `ffi_exports.json` against the foreign-ABI bodies in
/// `capture.json` and build deterministic [`ForeignEntryContract`] records.
pub fn build_foreign_entry_contracts(
    manifest: &FfiExportsManifestFile,
    manifest_sha256: &str,
    captured_foreign_bodies: &[CapturedForeignBody],
    canonical_root: &str,
    panic_strategy: &str,
    spec_manifest_sha256: &str,
) -> Result<Vec<ForeignEntryContract>, String> {
    if !is_sha256_hex(manifest_sha256) {
        return Err(format!("invalid ffi_exports manifest digest `{manifest_sha256}`"));
    }
    if !is_sha256_hex(spec_manifest_sha256) {
        return Err(format!("invalid specification manifest digest `{spec_manifest_sha256}`"));
    }
    validate_ffi_exports_manifest(manifest)?;

    let mut expected_by_id: BTreeMap<&str, &CapturedForeignBody> = BTreeMap::new();
    for body in captured_foreign_bodies {
        if expected_by_id.insert(body.rust_identity.as_str(), body).is_some() {
            return Err(format!(
                "duplicate foreign-ABI body identity `{}` in capture.json",
                body.rust_identity
            ));
        }
    }

    let mut seen_ids: BTreeSet<&str> = BTreeSet::new();
    let mut seen_symbols: BTreeSet<&str> = BTreeSet::new();
    let mut contracts = Vec::with_capacity(manifest.exports.len());
    let (theorem_label, safety_predicate) = resolve_canonical_root_contract(canonical_root)?;

    for export in &manifest.exports {
        if !seen_ids.insert(export.rust_identity.as_str()) {
            return Err(format!(
                "duplicate export rust_identity `{}` in ffi_exports.json",
                export.rust_identity
            ));
        }
        if !seen_symbols.insert(export.symbol.as_str()) {
            return Err(format!("duplicate export symbol `{}` in ffi_exports.json", export.symbol));
        }
        let Some(captured) = expected_by_id.get(export.rust_identity.as_str()) else {
            return Err(format!(
                "ffi_exports.json lists `{}` which is not a foreign-ABI body in capture.json",
                export.rust_identity
            ));
        };
        if export.abi.c_variadic {
            return Err(format!(
                "ffi_exports.json entry `{}` is unexpectedly c_variadic",
                export.rust_identity
            ));
        }
        if export.abi.unwind {
            return Err(format!(
                "ffi_exports.json entry `{}` has unwinding ABI (`unwind: true`), which is refused",
                export.rust_identity
            ));
        }
        if !matches!(export.abi.kind.as_str(), "c" | "system") {
            return Err(format!(
                "ffi_exports.json entry `{}` has unsupported ABI kind `{}`",
                export.rust_identity, export.abi.kind
            ));
        }
        if export.abi.kind == "system" && !is_linux_target_triple(&manifest.target) {
            return Err(format!(
                "ffi_exports.json entry `{}` uses `extern \"system\"` on non-Linux target `{}`",
                export.rust_identity, manifest.target
            ));
        }
        if captured.abi.kind != export.abi.kind
            || captured.abi.unwind != export.abi.unwind
            || captured.requires_safety_pre != export.requires_safety_pre
        {
            return Err(format!(
                "ffi_exports.json entry `{}` disagrees with capture.json ABI or safety",
                export.rust_identity
            ));
        }
        if export.symbol.trim().is_empty() {
            return Err(format!(
                "ffi_exports.json entry `{}` has empty symbol name",
                export.rust_identity
            ));
        }
        if export.params.len() != captured.arg_count {
            return Err(format!(
                "ffi_exports.json entry `{}` has {} parameter(s), disagreeing with capture.json \
                 arg_count {}",
                export.rust_identity,
                export.params.len(),
                captured.arg_count
            ));
        }

        let mut clauses = Vec::new();
        let mut warnings = Vec::new();
        let mut baseline_param_names = Vec::new();
        let mut seen_param_names = BTreeSet::new();

        for (expected_idx, param) in export.params.iter().enumerate() {
            if param.index != expected_idx {
                return Err(format!(
                    "ffi_exports.json entry `{}` parameter `{}` has index {} (expected \
                     contiguous index {expected_idx})",
                    export.rust_identity, param.name, param.index
                ));
            }
            if param.name.trim().is_empty() {
                return Err(format!(
                    "ffi_exports.json entry `{}` parameter index {} has empty name",
                    export.rust_identity, param.index
                ));
            }
            if !seen_param_names.insert(param.name.as_str()) {
                return Err(format!(
                    "ffi_exports.json entry `{}` has duplicate parameter name `{}`",
                    export.rust_identity, param.name
                ));
            }
            match param.validity_class {
                ParamValidityClass::ExtraValidity => {
                    let joined_reasons = param.extra_validity_reasons.join("; ");
                    clauses.push(CallerClause {
                        id: format!("entry_validity.param.{}.{}", param.index, param.name),
                        source: CallerClauseSource::EntryValidity,
                        statement: format!(
                            "Parameter `{}` carries extra Rust validity obligations beyond \
                             baseline byte initialization: {joined_reasons}. All non-padding bytes \
                             must also be initialized before entry.",
                            param.name
                        ),
                        discharge: CallerClauseDischarge::Residual,
                        evidence_hash: None,
                    });
                    warnings.push(ForeignEntryWarning {
                        code: "extra_validity_parameter".to_owned(),
                        parameter: param.name.clone(),
                        message: format!(
                            "export `{}` parameter `{}` carries extra Rust validity obligations \
                             ({joined_reasons}); non-flagged parameters (integers, raw pointers, \
                             Option<extern \"C\" fn>, and #[repr(C)] aggregates, in contrast to \
                             MaybeUninit<T>) still require initialized non-padding bytes and are \
                             never validity-free",
                            export.symbol, param.name
                        ),
                    });
                }
                ParamValidityClass::BaselineInitialized => {
                    baseline_param_names.push(param.name.as_str());
                    clauses.push(CallerClause {
                        id: format!("entry_validity.param.{}.{}", param.index, param.name),
                        source: CallerClauseSource::EntryValidity,
                        statement: canonical_baseline_param_statement(&param.name),
                        discharge: CallerClauseDischarge::Residual,
                        evidence_hash: None,
                    });
                }
            }
        }

        // Always emit an explicit baseline byte-initialization summary clause
        // so non-flagged parameters are never implied by omission to lack
        // validity requirements.
        let baseline_stmt = if !baseline_param_names.is_empty() {
            format!(
                "Baseline byte-initialization validity applies to non-flagged parameter(s) [{}] \
                 (integers, raw pointers, Option<extern \"C\" fn>, and #[repr(C)] aggregates, in \
                 contrast to MaybeUninit<T>): every non-padding byte must be initialized before \
                 entry; omission of an extra-validity warning never implies a parameter is \
                 validity-free.",
                baseline_param_names.join(", ")
            )
        } else {
            "Baseline byte-initialization validity applies to all Rust value parameters (such as \
             integers, raw pointers, Option<extern \"C\" fn>, and #[repr(C)] aggregates, in \
             contrast to MaybeUninit<T>): every non-padding byte must be initialized before entry."
                .to_owned()
        };
        clauses.push(CallerClause {
            id: "entry_validity.baseline_byte_initialization".to_owned(),
            source: CallerClauseSource::EntryValidity,
            statement: baseline_stmt,
            discharge: CallerClauseDischarge::Residual,
            evidence_hash: None,
        });

        // `safety_pre` is emitted ONLY for `unsafe` exports; safe exports are
        // verified for every valid query without caller safety preconditions.
        if export.requires_safety_pre {
            clauses.push(CallerClause {
                id: "safety_pre".to_owned(),
                source: CallerClauseSource::SafetyPre,
                statement: format!(
                    "Non-safe export `{}` requires the caller to satisfy the reviewed safety \
                     precondition `{safety_predicate} \"{}\"`.",
                    export.symbol, export.rust_identity
                ),
                discharge: CallerClauseDischarge::Residual,
                evidence_hash: Some(spec_manifest_sha256.to_owned()),
            });
        }

        // Fixed ambient clauses required on every foreign entry.
        let abi_surface =
            if export.abi.kind == "system" { "extern \"system\"" } else { "extern \"C\"" };
        clauses.push(CallerClause {
            id: "ambient.prototype_match".to_owned(),
            source: CallerClauseSource::Ambient,
            statement: format!(
                "Caller's foreign declaration for `{}` matches the verified {abi_surface} Rust \
                 signature and target layout recorded in ffi_exports.json.",
                export.symbol
            ),
            discharge: CallerClauseDischarge::Residual,
            evidence_hash: Some(manifest_sha256.to_owned()),
        });
        clauses.push(CallerClause {
            id: "ambient.symbol_binding".to_owned(),
            source: CallerClauseSource::Ambient,
            statement: format!(
                "Linking resolves calls to symbol `{}` to the verified definition `{}`, and `{}` \
                 does not interpose any compiler-builtin, Rust runtime, libc, or other symbol \
                 referenced by the linked program.",
                export.symbol, export.rust_identity, export.symbol
            ),
            discharge: CallerClauseDischarge::Residual,
            evidence_hash: None,
        });
        clauses.push(CallerClause {
            id: "ambient.caller_memory_model".to_owned(),
            source: CallerClauseSource::Ambient,
            statement: "Each foreign object passed across the boundary is a single allocation \
                holding the bytes written by the caller, read-only iff the object is `const`, \
                and pointers carry the provenance of their object."
                .to_owned(),
            discharge: CallerClauseDischarge::Residual,
            evidence_hash: None,
        });
        clauses.push(CallerClause {
            id: "ambient.call_isolation".to_owned(),
            source: CallerClauseSource::Ambient,
            statement: "No concurrent thread access to passed memory and no signal-handler \
                re-entry occur during the call."
                .to_owned(),
            discharge: CallerClauseDischarge::Residual,
            evidence_hash: None,
        });
        clauses.push(CallerClause {
            id: "ambient.psabi_entry_state".to_owned(),
            source: CallerClauseSource::Ambient,
            statement: "Caller establishes the target psABI entry state (stack alignment, \
                cleared direction flag, and default floating-point control environment)."
                .to_owned(),
            discharge: CallerClauseDischarge::Residual,
            evidence_hash: None,
        });
        clauses.push(CallerClause {
            id: "ambient.panic_link_consistency".to_owned(),
            source: CallerClauseSource::Ambient,
            statement: format!(
                "The linked binary uses the same panic strategy (`panic={panic_strategy}`) as \
                 this verified capture."
            ),
            discharge: CallerClauseDischarge::Residual,
            evidence_hash: None,
        });

        contracts.push(ForeignEntryContract {
            symbol: export.symbol.clone(),
            abi: ForeignEntryAbi { kind: export.abi.kind.clone(), unwind: export.abi.unwind },
            rust_identity: export.rust_identity.clone(),
            signature_hash: export.signature_sha256.clone(),
            manifest_hash: manifest_sha256.to_owned(),
            theorem: theorem_label.clone(),
            clauses,
            warnings,
        });
    }

    if seen_ids.len() != expected_by_id.len() {
        let missing: Vec<&str> =
            expected_by_id.keys().copied().filter(|id| !seen_ids.contains(id)).collect();
        return Err(format!(
            "ffi_exports.json is missing foreign-ABI body/bodies present in capture.json: {}",
            missing.join(", ")
        ));
    }

    contracts.sort_by(|a, b| a.rust_identity.cmp(&b.rust_identity));
    Ok(contracts)
}

fn resolve_canonical_root_contract(canonical_root: &str) -> Result<(String, &'static str), String> {
    match canonical_root {
        "Trusted.MirSemantics.CrateTheorem" | "Trusted.MirSemantics.UnitTheorem" => {
            Ok((format!("BodyVerified ({canonical_root})"), "Specs.safety"))
        }
        "Trusted.MirSemantics.CrateTheoremV2" | "Trusted.MirSemantics.UnitTheoremV2" => {
            Ok((format!("BodyVerifiedV2 ({canonical_root})"), "SpecsV2.safety"))
        }
        "Trusted.Framework.CrateMirEnvelopeTheorem"
        | "Trusted.Framework.UnitMirEnvelopeTheorem" => Err(format!(
            "foreign-ABI exports are not yet supported under MirEnvelope audit root \
             `{canonical_root}` (anneal-spec lowers Rust-ABI signatures only)"
        )),
        other => Err(format!(
            "unsupported canonical audit root `{other}` for foreign-ABI entry contract"
        )),
    }
}

/// Strictly parse and cross-check `foreign_entry_contracts` inside a Receipt v3
/// envelope, collecting any unrecognized RFC 6901 JSON pointers and invariant
/// violations.
pub(crate) fn parse_foreign_entry_contracts_strict(
    arr: &[Value],
    expected_manifest_sha: Option<&str>,
    expected_canonical_root: &str,
    expected_spec_manifest_sha: &str,
    target: &str,
    unknown: &mut Vec<String>,
    violations: &mut Vec<String>,
) -> Result<Vec<ForeignEntryContract>, String> {
    if arr.is_empty() {
        violations.push("`foreign_entry_contracts` must be omitted rather than empty".into());
    }
    let expected_theorem = match resolve_canonical_root_contract(expected_canonical_root) {
        Ok((label, _)) => Some(label),
        Err(msg) => {
            violations.push(msg);
            None
        }
    };
    let mut out = Vec::with_capacity(arr.len());
    let mut seen_identities = BTreeSet::new();
    let mut seen_symbols = BTreeSet::new();
    for (idx, item) in arr.iter().enumerate() {
        let ptr = format!("/foreign_entry_contracts/{idx}");
        let obj = item.as_object().ok_or_else(|| format!("field `{ptr}` must be a JSON object"))?;
        let mut c = ObjectCursor::nested(&ptr, obj);
        let symbol = c.req_str("symbol")?.to_owned();
        if symbol.trim().is_empty() {
            violations.push(format!("`{ptr}/symbol` must be non-empty"));
        } else if !seen_symbols.insert(symbol.clone()) {
            violations
                .push(format!("`{ptr}/symbol` duplicates earlier contract symbol `{symbol}`"));
        }
        let abi_obj = c.req_obj("abi")?;
        let mut abi_c = ObjectCursor::nested(format!("{ptr}/abi"), abi_obj);
        let abi_kind = abi_c.req_str("kind")?.to_owned();
        let abi_unwind = abi_c.req_bool("unwind")?;
        abi_c.collect_unrecognized(unknown);
        if !matches!(abi_kind.as_str(), "c" | "system") {
            violations.push(format!("`{ptr}/abi/kind` has unsupported ABI `{abi_kind}`"));
        } else if abi_kind == "system" && !is_linux_target_triple(target) {
            violations.push(format!(
                "`{ptr}/abi/kind` uses `extern \"system\"` on non-Linux target `{target}`"
            ));
        }
        if abi_unwind {
            violations.push(format!(
                "`{ptr}/abi/unwind` must be `false` (unwinding foreign exports are unsupported)"
            ));
        }
        let rust_identity = c.req_str("rust_identity")?.to_owned();
        if rust_identity.trim().is_empty() {
            violations.push(format!("`{ptr}/rust_identity` must be non-empty"));
        } else if !seen_identities.insert(rust_identity.clone()) {
            violations.push(format!(
                "`{ptr}/rust_identity` duplicates earlier contract `{rust_identity}`"
            ));
        }
        let signature_hash = c.req_str("signature_hash")?.to_owned();
        if !is_sha256_hex(&signature_hash) {
            violations
                .push(format!("`{ptr}/signature_hash` must be a 64-character SHA-256 hex digest"));
        }
        let manifest_hash = c.req_str("manifest_hash")?.to_owned();
        if !is_sha256_hex(&manifest_hash) {
            violations
                .push(format!("`{ptr}/manifest_hash` must be a 64-character SHA-256 hex digest"));
        } else if let Some(expected) = expected_manifest_sha
            && !manifest_hash.eq_ignore_ascii_case(expected)
        {
            violations.push(format!(
                "`{ptr}/manifest_hash` (`{manifest_hash}`) disagrees with \
                 `ffi_exports_manifest_sha256` (`{expected}`)"
            ));
        }
        let theorem = c.req_str("theorem")?.to_owned();
        if theorem.trim().is_empty() {
            violations.push(format!("`{ptr}/theorem` must be non-empty"));
        } else if let Some(ref exp_thm) = expected_theorem
            && theorem != *exp_thm
        {
            violations.push(format!(
                "`{ptr}/theorem` (`{theorem}`) disagrees with `audit.canonicalRoot` expectation \
                 (`{exp_thm}`)"
            ));
        }

        let clauses_arr = c.req_array("clauses")?;
        let mut clauses = Vec::with_capacity(clauses_arr.len());
        let mut has_baseline_entry_validity = false;
        let mut entry_validity_param_names = BTreeSet::new();
        let mut seen_ambient = BTreeSet::new();
        let mut seen_clause_ids = BTreeSet::new();
        for (c_idx, cl_dom) in clauses_arr.iter().enumerate() {
            let cl_ptr = format!("{ptr}/clauses/{c_idx}");
            let cl_obj = cl_dom
                .as_object()
                .ok_or_else(|| format!("field `{cl_ptr}` must be a JSON object"))?;
            let mut cl_c = ObjectCursor::nested(&cl_ptr, cl_obj);
            let id = cl_c.req_str("id")?.to_owned();
            if id.trim().is_empty() {
                violations.push(format!("`{cl_ptr}/id` must be non-empty"));
            } else if !seen_clause_ids.insert(id.clone()) {
                violations.push(format!("`{cl_ptr}/id` duplicates earlier clause `{id}`"));
            }
            let src_raw = cl_c.req_str("source")?;
            let source = match src_raw {
                "entry_validity" => {
                    if id == "entry_validity.baseline_byte_initialization" {
                        has_baseline_entry_validity = true;
                    } else if let Some(rest) = id.strip_prefix("entry_validity.param.")
                        && let Some((idx_str, pname)) = rest.split_once('.')
                        && !idx_str.is_empty()
                        && idx_str.bytes().all(|b| b.is_ascii_digit())
                        && idx_str.parse::<usize>().is_ok()
                        && !pname.is_empty()
                        && pname == pname.trim()
                    {
                        entry_validity_param_names.insert(pname.to_owned());
                    } else {
                        violations.push(format!(
                            "`{cl_ptr}` has `source = entry_validity` with invalid clause id \
                             `{id}` (expected `entry_validity.baseline_byte_initialization` or \
                             `entry_validity.param.<index>.<name>`)"
                        ));
                    }
                    CallerClauseSource::EntryValidity
                }
                "safety_pre" => {
                    if id != "safety_pre" {
                        violations.push(format!(
                            "`{cl_ptr}` has `source = safety_pre` with invalid clause id `{id}` \
                             (expected `safety_pre`)"
                        ));
                    }
                    CallerClauseSource::SafetyPre
                }
                "ambient" => {
                    if REQUIRED_AMBIENT_CLAUSE_IDS.contains(&id.as_str()) {
                        seen_ambient.insert(id.clone());
                    } else {
                        violations.push(format!(
                            "`{cl_ptr}` has `source = ambient` with unrecognized ambient clause \
                             id `{id}`"
                        ));
                    }
                    CallerClauseSource::Ambient
                }
                "protocol" => {
                    violations.push(format!(
                        "`{cl_ptr}/source` claims `protocol`, which is unmodeled in Phase 1"
                    ));
                    CallerClauseSource::Protocol
                }
                other => {
                    violations.push(format!("`{cl_ptr}/source` has unrecognized value `{other}`"));
                    CallerClauseSource::Ambient
                }
            };
            let statement = cl_c.req_str("statement")?.to_owned();
            if statement.trim().is_empty() {
                violations.push(format!("`{cl_ptr}/statement` must be non-empty"));
            }
            let discharge = parse_discharge_strict(
                cl_c.req("discharge")?,
                &format!("{cl_ptr}/discharge"),
                unknown,
                violations,
            )?;
            let evidence_hash = match cl_c.opt_str("evidence_hash")? {
                Some(h) => {
                    if !is_sha256_hex(h) {
                        violations.push(format!(
                            "`{cl_ptr}/evidence_hash` must be a 64-character SHA-256 hex digest"
                        ));
                    }
                    Some(h.to_owned())
                }
                None => None,
            };
            if source == CallerClauseSource::SafetyPre {
                match evidence_hash.as_deref() {
                    Some(h) if h.eq_ignore_ascii_case(expected_spec_manifest_sha) => {}
                    Some(h) => violations.push(format!(
                        "`{cl_ptr}/evidence_hash` (`{h}`) disagrees with \
                         `specification_manifest_sha256` (`{expected_spec_manifest_sha}`)"
                    )),
                    None => violations.push(format!(
                        "`{cl_ptr}` (`safety_pre`) is missing required `evidence_hash` matching \
                         `specification_manifest_sha256`"
                    )),
                }
            }
            if source == CallerClauseSource::Ambient
                && id == "ambient.prototype_match"
                && let Some(expected_msha) = expected_manifest_sha
            {
                match evidence_hash.as_deref() {
                    Some(h) if h.eq_ignore_ascii_case(expected_msha) => {}
                    Some(h) => violations.push(format!(
                        "`{cl_ptr}/evidence_hash` (`{h}`) disagrees with \
                         `ffi_exports_manifest_sha256` (`{expected_msha}`)"
                    )),
                    None => violations.push(format!(
                        "`{cl_ptr}` (`ambient.prototype_match`) is missing required \
                         `evidence_hash` matching `ffi_exports_manifest_sha256`"
                    )),
                }
            }
            cl_c.collect_unrecognized(unknown);
            clauses.push(CallerClause { id, source, statement, discharge, evidence_hash });
        }
        if !has_baseline_entry_validity {
            violations.push(format!(
                "`{ptr}/clauses` is missing required `entry_validity.baseline_byte_initialization` \
                 clause"
            ));
        }
        for &req_ambient in REQUIRED_AMBIENT_CLAUSE_IDS {
            if !seen_ambient.contains(req_ambient) {
                violations.push(format!(
                    "`{ptr}/clauses` is missing required ambient clause `{req_ambient}`"
                ));
            }
        }

        let warnings = match c.opt_array("warnings")? {
            Some(w_arr) => {
                let mut ws = Vec::with_capacity(w_arr.len());
                let mut seen_warnings = BTreeSet::new();
                for (w_idx, w_dom) in w_arr.iter().enumerate() {
                    let w_ptr = format!("{ptr}/warnings/{w_idx}");
                    let w_obj = w_dom
                        .as_object()
                        .ok_or_else(|| format!("field `{w_ptr}` must be a JSON object"))?;
                    let mut w_c = ObjectCursor::nested(&w_ptr, w_obj);
                    let code = w_c.req_str("code")?.to_owned();
                    let parameter = w_c.req_str("parameter")?.to_owned();
                    let message = w_c.req_str("message")?.to_owned();
                    if code.trim().is_empty() {
                        violations.push(format!("`{w_ptr}/code` must be non-empty"));
                    }
                    if parameter.trim().is_empty() {
                        violations.push(format!("`{w_ptr}/parameter` must be non-empty"));
                    } else if !entry_validity_param_names.contains(&parameter) {
                        violations.push(format!(
                            "`{w_ptr}/parameter` (`{parameter}`) has no matching \
                             `entry_validity.param.*` clause"
                        ));
                    }
                    if message.trim().is_empty() {
                        violations.push(format!("`{w_ptr}/message` must be non-empty"));
                    }
                    if !seen_warnings.insert((code.clone(), parameter.clone())) {
                        violations.push(format!(
                            "`{w_ptr}` duplicates warning (`{code}`, `{parameter}`)"
                        ));
                    }
                    w_c.collect_unrecognized(unknown);
                    ws.push(ForeignEntryWarning { code, parameter, message });
                }
                ws
            }
            None => Vec::new(),
        };

        c.collect_unrecognized(unknown);
        out.push(ForeignEntryContract {
            symbol,
            abi: ForeignEntryAbi { kind: abi_kind, unwind: abi_unwind },
            rust_identity,
            signature_hash,
            manifest_hash,
            theorem,
            clauses,
            warnings,
        });
    }
    Ok(out)
}

fn parse_discharge_strict(
    dom: &Value,
    ptr: &str,
    unknown: &mut Vec<String>,
    violations: &mut Vec<String>,
) -> Result<CallerClauseDischarge, String> {
    if let Some(s) = dom.as_str() {
        return match s {
            "residual" => Ok(CallerClauseDischarge::Residual),
            "by_c_typing" => {
                violations.push(format!(
                    "`{ptr}` claims unverified discharge `by_c_typing`; only `residual` is \
                     emitted in Phase 1"
                ));
                Ok(CallerClauseDischarge::ByCTyping)
            }
            "by_build_assert" => {
                violations.push(format!(
                    "`{ptr}` claims unverified discharge `by_build_assert`; only `residual` is \
                     emitted in Phase 1"
                ));
                Ok(CallerClauseDischarge::ByBuildAssert)
            }
            "by_ffi_check" => {
                violations.push(format!(
                    "`{ptr}` claims unverified discharge `by_ffi_check`; only `residual` is \
                     emitted in Phase 1"
                ));
                Ok(CallerClauseDischarge::ByFfiCheck)
            }
            other => {
                violations.push(format!("`{ptr}` has unrecognized discharge `{other}`"));
                Ok(CallerClauseDischarge::Residual)
            }
        };
    }
    if let Some(obj) = dom.as_object() {
        let mut c = ObjectCursor::nested(ptr, obj);
        if let Some(inner) = c.opt_obj("by_wrapper_proof")? {
            let mut ic = ObjectCursor::nested(format!("{ptr}/by_wrapper_proof"), inner);
            let theorem = ic.req_str("theorem")?.to_owned();
            ic.collect_unrecognized(unknown);
            c.collect_unrecognized(unknown);
            violations.push(format!(
                "`{ptr}` claims unverified discharge `by_wrapper_proof`; only `residual` is \
                 emitted in Phase 1"
            ));
            return Ok(CallerClauseDischarge::ByWrapperProof { theorem });
        }
        if let Some(inner) = c.opt_obj("by_linked_theorem")? {
            let mut ic = ObjectCursor::nested(format!("{ptr}/by_linked_theorem"), inner);
            let theorem = ic.req_str("theorem")?.to_owned();
            ic.collect_unrecognized(unknown);
            c.collect_unrecognized(unknown);
            violations.push(format!(
                "`{ptr}` claims unverified discharge `by_linked_theorem`; only `residual` is \
                 emitted in Phase 1"
            ));
            return Ok(CallerClauseDischarge::ByLinkedTheorem { theorem });
        }
        c.collect_unrecognized(unknown);
        violations.push(format!("`{ptr}` has unrecognized discharge object"));
        return Ok(CallerClauseDischarge::Residual);
    }
    Err(format!("field `{ptr}` must be a string or discharge object"))
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::*;

    pub(crate) fn default_ambient_obligations() -> Vec<FfiAmbientObligation> {
        vec![FfiAmbientObligation {
            id: "ambient.symbol_binding".into(),
            status: "residual".into(),
            statement: "Exported symbols must bind uniquely and not interpose runtime symbols."
                .into(),
        }]
    }

    pub(crate) fn u32_ty() -> FfiType {
        FfiType::Int { bits: 32, signed: false, c_alias: None, source_alias: None }
    }

    pub(crate) fn sign_manifest(mut manifest: FfiExportsManifestFile) -> FfiExportsManifestFile {
        let recs: BTreeMap<&str, &FfiRecordLayout> =
            manifest.records.iter().map(|r| (r.rust_name.as_str(), r)).collect();
        let ens: BTreeMap<&str, &FfiEnumLayout> =
            manifest.enums.iter().map(|e| (e.rust_name.as_str(), e)).collect();
        let mut sigs = Vec::with_capacity(manifest.exports.len());
        for export in &manifest.exports {
            let mut er = BTreeMap::new();
            let mut ee = BTreeMap::new();
            for p in &export.params {
                let _ = collect_referenced_layouts(
                    &p.ty,
                    &recs,
                    &ens,
                    &mut er,
                    &mut ee,
                    &export.rust_identity,
                    0,
                );
            }
            let _ = collect_referenced_layouts(
                &export.ret.ty,
                &recs,
                &ens,
                &mut er,
                &mut ee,
                &export.rust_identity,
                0,
            );
            let sig = compute_export_signature_sha256(
                &manifest.target,
                manifest.pointer_bits,
                manifest.c_char_signed,
                export,
                &er,
                &ee,
            )
            .unwrap();
            sigs.push(sig);
        }
        for (export, sig) in manifest.exports.iter_mut().zip(sigs) {
            export.signature_sha256 = sig;
        }
        manifest
    }
}

#[cfg(test)]
mod tests {
    use super::{
        test_support::{default_ambient_obligations, sign_manifest, u32_ty},
        *,
    };

    fn sample_hash(c: char) -> String {
        c.to_string().repeat(64)
    }

    fn simple_ret() -> FfiExportManifestReturn {
        FfiExportManifestReturn { ty: u32_ty(), pass_mode: FfiPassMode::Direct { ext: None } }
    }

    #[test]
    fn safe_scalar_export_has_baseline_validity_and_no_safety_pre() {
        let manifest = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![FfiExportManifestEntry {
                rust_identity: "rust-path-v1::color_to_pix_fmt".into(),
                symbol: "color_to_pix_fmt".into(),
                symbol_binding: SymbolBindingKind::NoMangle,
                requires_safety_pre: false,
                abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
                params: vec![FfiExportManifestParam {
                    index: 0,
                    name: "bit_depth".into(),
                    ty: u32_ty(),
                    pass_mode: FfiPassMode::Direct { ext: None },
                    validity_class: ParamValidityClass::BaselineInitialized,
                    extra_validity_reasons: vec![],
                }],
                ret: simple_ret(),
                signature_sha256: String::new(),
            }],
            records: vec![],
            enums: vec![],
        });
        let captured = vec![CapturedForeignBody {
            rust_identity: "rust-path-v1::color_to_pix_fmt".into(),
            arg_count: 1,
            requires_safety_pre: false,
            abi: ForeignEntryAbi { kind: "c".into(), unwind: false },
        }];
        let contracts = build_foreign_entry_contracts(
            &manifest,
            &sample_hash('b'),
            &captured,
            "Trusted.MirSemantics.CrateTheoremV2",
            "unwind",
            &sample_hash('c'),
        )
        .unwrap();
        assert_eq!(contracts.len(), 1);
        let c = &contracts[0];
        assert!(c.warnings.is_empty());
        assert!(!c.clauses.iter().any(|cl| cl.source == CallerClauseSource::SafetyPre));
        let baseline = c
            .clauses
            .iter()
            .find(|cl| cl.id == "entry_validity.baseline_byte_initialization")
            .unwrap();
        assert!(baseline.statement.contains("MaybeUninit<T>"));
        assert!(baseline.statement.contains("initialized"));
        assert!(baseline.statement.contains("never implies a parameter is validity-free"));
        for &req in REQUIRED_AMBIENT_CLAUSE_IDS {
            assert!(c.clauses.iter().any(|cl| cl.id == req), "missing {req}");
        }
    }

    #[test]
    fn unsafe_export_with_extra_validity_emits_warning_caveat_and_safety_pre() {
        let manifest = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![FfiExportManifestEntry {
                rust_identity: "rust-path-v1::export_flag".into(),
                symbol: "export_flag".into(),
                symbol_binding: SymbolBindingKind::NoMangle,
                requires_safety_pre: true,
                abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
                params: vec![
                    FfiExportManifestParam {
                        index: 0,
                        name: "flag".into(),
                        ty: FfiType::Bool { source_alias: None },
                        pass_mode: FfiPassMode::Direct { ext: Some("zext".into()) },
                        validity_class: ParamValidityClass::ExtraValidity,
                        extra_validity_reasons: vec![
                            "`bool` requires bit pattern in {0, 1} (absent type punning)".into(),
                        ],
                    },
                    FfiExportManifestParam {
                        index: 1,
                        name: "count".into(),
                        ty: u32_ty(),
                        pass_mode: FfiPassMode::Direct { ext: None },
                        validity_class: ParamValidityClass::BaselineInitialized,
                        extra_validity_reasons: vec![],
                    },
                ],
                ret: simple_ret(),
                signature_sha256: String::new(),
            }],
            records: vec![],
            enums: vec![],
        });
        let captured = vec![CapturedForeignBody {
            rust_identity: "rust-path-v1::export_flag".into(),
            arg_count: 2,
            requires_safety_pre: true,
            abi: ForeignEntryAbi { kind: "c".into(), unwind: false },
        }];
        let contracts = build_foreign_entry_contracts(
            &manifest,
            &sample_hash('2'),
            &captured,
            "Trusted.MirSemantics.UnitTheoremV2",
            "unwind",
            &sample_hash('3'),
        )
        .unwrap();
        let c = &contracts[0];
        assert_eq!(c.warnings.len(), 1);
        assert_eq!(c.warnings[0].parameter, "flag");
        assert!(c.warnings[0].message.contains("MaybeUninit<T>"));
        assert!(c.warnings[0].message.contains("never validity-free"));
        let safety_cl =
            c.clauses.iter().find(|cl| cl.source == CallerClauseSource::SafetyPre).unwrap();
        assert!(safety_cl.statement.contains("SpecsV2.safety"), "{}", safety_cl.statement);
    }

    #[test]
    fn parse_manifest_accepts_vec_fnptr_c_variadic_and_payload_enum_with_uninhabited_variant() {
        let repr_c = FfiReprFlags {
            c: true,
            transparent: false,
            packed: false,
            align_bytes: None,
            pack_bytes: None,
            int_repr: Some("u8".into()),
        };
        let manifest = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![FfiExportManifestEntry {
                rust_identity: "rust-path-v1::complex_sig".into(),
                symbol: "complex_sig".into(),
                symbol_binding: SymbolBindingKind::ExportName,
                requires_safety_pre: true,
                abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
                params: vec![
                    FfiExportManifestParam {
                        index: 0,
                        name: "items".into(),
                        ty: FfiType::Vec { elem: Box::new(u32_ty()), source_alias: None },
                        pass_mode: FfiPassMode::Indirect { on_stack: false },
                        validity_class: ParamValidityClass::ExtraValidity,
                        extra_validity_reasons: vec![
                            "`Vec<T>` requires allocator ownership".into(),
                        ],
                    },
                    FfiExportManifestParam {
                        index: 1,
                        name: "cb".into(),
                        ty: FfiType::FnPtr {
                            abi: "C".into(),
                            is_unsafe: true,
                            optional: true,
                            c_variadic: true,
                            params: vec![u32_ty()],
                            ret: Box::new(FfiType::Void { source_alias: None }),
                            source_alias: None,
                        },
                        pass_mode: FfiPassMode::Direct { ext: None },
                        validity_class: ParamValidityClass::BaselineInitialized,
                        extra_validity_reasons: vec![],
                    },
                    FfiExportManifestParam {
                        index: 2,
                        name: "ev".into(),
                        ty: FfiType::Enum {
                            rust_name: "demo::Tagged".into(),
                            is_fieldless: false,
                            source_alias: None,
                        },
                        pass_mode: FfiPassMode::Indirect { on_stack: false },
                        validity_class: ParamValidityClass::ExtraValidity,
                        extra_validity_reasons: vec![
                            "enum `demo::Tagged` requires valid tag and active variant payload"
                                .into(),
                        ],
                    },
                ],
                ret: simple_ret(),
                signature_sha256: String::new(),
            }],
            records: vec![],
            enums: vec![FfiEnumLayout {
                rust_name: "demo::Tagged".into(),
                is_fieldless: false,
                repr: repr_c,
                size_bytes: 8,
                align_bytes: 4,
                discr_bits: 8,
                discr_signed: false,
                tag_encoding: FfiEnumTagEncoding::Direct {
                    tag_offset_bytes: 0,
                    tag_bits: 8,
                    tag_signed: false,
                },
                discriminants: vec![
                    FfiEnumVariant {
                        name: "Live".into(),
                        value_str: "0".into(),
                        raw_bits_hex: "0x0".into(),
                        fields: vec![FfiFieldLayout {
                            name: "0".into(),
                            offset_bytes: 4,
                            size_bytes: 4,
                            align_bytes: 4,
                            ty: u32_ty(),
                        }],
                    },
                    FfiEnumVariant {
                        name: "Dead".into(),
                        value_str: "1".into(),
                        raw_bits_hex: "uninhabited".into(),
                        fields: vec![],
                    },
                ],
            }],
        });

        let bytes = serde_json::to_vec(&manifest).unwrap();
        let parsed = parse_ffi_exports_manifest(&bytes, "x86_64-unknown-linux-gnu").unwrap();
        assert_eq!(parsed, manifest);

        // Unknown field fails closed (`deny_unknown_fields`).
        let mut with_unknown: Value = serde_json::from_slice(&bytes).unwrap();
        with_unknown["unexpected_top"] = serde_json::json!(true);
        assert!(
            parse_ffi_exports_manifest(
                &serde_json::to_vec(&with_unknown).unwrap(),
                "x86_64-unknown-linux-gnu",
            )
            .unwrap_err()
            .contains("unknown field")
        );

        // Tampered `signature_sha256` fails closed.
        let mut bad_sig: Value = serde_json::from_slice(&bytes).unwrap();
        bad_sig["exports"][0]["signature_sha256"] = serde_json::json!(sample_hash('9'));
        assert!(
            parse_ffi_exports_manifest(
                &serde_json::to_vec(&bad_sig).unwrap(),
                "x86_64-unknown-linux-gnu",
            )
            .unwrap_err()
            .contains("signature_sha256 mismatch")
        );

        // Downgrading `Vec<u32>` to `baseline_initialized` fails closed even
        // if re-signed.
        let mut downgraded = manifest.clone();
        downgraded.exports[0].params[0].validity_class = ParamValidityClass::BaselineInitialized;
        downgraded.exports[0].params[0].extra_validity_reasons.clear();
        let downgraded = sign_manifest(downgraded);
        assert!(
            validate_ffi_exports_manifest(&downgraded)
                .unwrap_err()
                .contains("has extra-validity type")
        );

        // Missing `ambient.symbol_binding` fails closed.
        let mut no_ambient = manifest.clone();
        no_ambient.ambient_obligations.clear();
        assert!(
            validate_ffi_exports_manifest(&no_ambient)
                .unwrap_err()
                .contains("ambient.symbol_binding")
        );

        // Unrecognized ambient_obligations ID fails closed rather than being
        // silently dropped from Receipt v3 contracts.
        let mut unknown_ambient = manifest.clone();
        unknown_ambient.ambient_obligations.push(FfiAmbientObligation {
            id: "ambient.unmodeled_linker_check".into(),
            status: "residual".into(),
            statement: "Unmodeled ambient obligation.".into(),
        });
        assert!(
            validate_ffi_exports_manifest(&unknown_ambient)
                .unwrap_err()
                .contains("unrecognized ambient_obligations id")
        );

        // Non-`residual` ambient_obligations status fails closed.
        let mut discharged_ambient = manifest;
        discharged_ambient.ambient_obligations[0].status = "discharged".into();
        assert!(
            validate_ffi_exports_manifest(&discharged_ambient)
                .unwrap_err()
                .contains("must have status `residual`")
        );
    }

    #[test]
    fn parse_ffi_exports_manifest_rejects_invalid_headers() {
        let manifest = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![FfiExportManifestEntry {
                rust_identity: "rust-path-v1::f".into(),
                symbol: "f".into(),
                symbol_binding: SymbolBindingKind::NoMangle,
                requires_safety_pre: false,
                abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
                params: vec![],
                ret: simple_ret(),
                signature_sha256: String::new(),
            }],
            records: vec![],
            enums: vec![],
        });
        let base: Value = serde_json::to_value(&manifest).unwrap();

        let mut bad_ver = base.clone();
        bad_ver["schema_version"] = serde_json::json!(2);
        assert!(
            parse_ffi_exports_manifest(
                &serde_json::to_vec(&bad_ver).unwrap(),
                "x86_64-unknown-linux-gnu",
            )
            .unwrap_err()
            .contains("schema_version")
        );

        assert!(
            parse_ffi_exports_manifest(
                &serde_json::to_vec(&base).unwrap(),
                "aarch64-unknown-linux-gnu",
            )
            .unwrap_err()
            .contains("target")
        );

        let mut bad_bits = base.clone();
        bad_bits["pointer_bits"] = serde_json::json!(32);
        assert!(
            parse_ffi_exports_manifest(
                &serde_json::to_vec(&bad_bits).unwrap(),
                "x86_64-unknown-linux-gnu",
            )
            .unwrap_err()
            .contains("pointer_bits")
        );

        let mut empty_exports = base;
        empty_exports["exports"] = serde_json::json!([]);
        assert!(
            parse_ffi_exports_manifest(
                &serde_json::to_vec(&empty_exports).unwrap(),
                "x86_64-unknown-linux-gnu",
            )
            .unwrap_err()
            .contains("at least one export")
        );
    }

    #[test]
    fn build_contracts_fails_closed_on_capture_disagreement_and_invalid_entries() {
        let make_manifest =
            |kind: &str, unwind: bool, c_variadic: bool, safety: bool| -> FfiExportsManifestFile {
                sign_manifest(FfiExportsManifestFile {
                    schema_version: 1,
                    target: "x86_64-unknown-linux-gnu".into(),
                    pointer_bits: 64,
                    c_char_signed: true,
                    ambient_obligations: default_ambient_obligations(),
                    exports: vec![FfiExportManifestEntry {
                        rust_identity: "rust-path-v1::f".into(),
                        symbol: "f".into(),
                        symbol_binding: SymbolBindingKind::NoMangle,
                        requires_safety_pre: safety,
                        abi: FfiExportManifestAbi { kind: kind.into(), unwind, c_variadic },
                        params: vec![],
                        ret: simple_ret(),
                        signature_sha256: String::new(),
                    }],
                    records: vec![],
                    enums: vec![],
                })
            };
        let captured = vec![CapturedForeignBody {
            rust_identity: "rust-path-v1::f".into(),
            arg_count: 0,
            requires_safety_pre: false,
            abi: ForeignEntryAbi { kind: "c".into(), unwind: false },
        }];

        // Unwinding ABI rejected.
        assert!(
            build_foreign_entry_contracts(
                &make_manifest("c", true, false, false),
                &sample_hash('b'),
                &captured,
                "Trusted.MirSemantics.UnitTheoremV2",
                "unwind",
                &sample_hash('c'),
            )
            .unwrap_err()
            .contains("unwind")
        );

        // C-variadic rejected.
        assert!(
            build_foreign_entry_contracts(
                &make_manifest("c", false, true, false),
                &sample_hash('b'),
                &captured,
                "Trusted.MirSemantics.UnitTheoremV2",
                "unwind",
                &sample_hash('c'),
            )
            .unwrap_err()
            .contains("c_variadic")
        );

        // Safety disagreement vs capture.json rejected.
        assert!(
            build_foreign_entry_contracts(
                &make_manifest("c", false, false, true),
                &sample_hash('b'),
                &captured,
                "Trusted.MirSemantics.UnitTheoremV2",
                "unwind",
                &sample_hash('c'),
            )
            .unwrap_err()
            .contains("disagrees with capture.json")
        );

        // Parameter arity disagreement vs capture.json arg_count rejected.
        let one_arg_captured = vec![CapturedForeignBody {
            rust_identity: "rust-path-v1::f".into(),
            arg_count: 1,
            requires_safety_pre: false,
            abi: ForeignEntryAbi { kind: "c".into(), unwind: false },
        }];
        assert!(
            build_foreign_entry_contracts(
                &make_manifest("c", false, false, false),
                &sample_hash('b'),
                &one_arg_captured,
                "Trusted.MirSemantics.UnitTheoremV2",
                "unwind",
                &sample_hash('c'),
            )
            .unwrap_err()
            .contains("arg_count")
        );

        // Non-contiguous parameter indices rejected.
        let mut bad_idx = make_manifest("c", false, false, false);
        bad_idx.exports[0].params.push(FfiExportManifestParam {
            index: 1,
            name: "x".into(),
            ty: u32_ty(),
            pass_mode: FfiPassMode::Direct { ext: None },
            validity_class: ParamValidityClass::BaselineInitialized,
            extra_validity_reasons: vec![],
        });
        let bad_idx = sign_manifest(bad_idx);
        assert!(
            build_foreign_entry_contracts(
                &bad_idx,
                &sample_hash('b'),
                &one_arg_captured,
                "Trusted.MirSemantics.UnitTheoremV2",
                "unwind",
                &sample_hash('c'),
            )
            .unwrap_err()
            .contains("contiguous index")
        );

        // Duplicate parameter names rejected.
        let mut dup_names = make_manifest("c", false, false, false);
        dup_names.exports[0].params = vec![
            FfiExportManifestParam {
                index: 0,
                name: "x".into(),
                ty: u32_ty(),
                pass_mode: FfiPassMode::Direct { ext: None },
                validity_class: ParamValidityClass::BaselineInitialized,
                extra_validity_reasons: vec![],
            },
            FfiExportManifestParam {
                index: 1,
                name: "x".into(),
                ty: u32_ty(),
                pass_mode: FfiPassMode::Direct { ext: None },
                validity_class: ParamValidityClass::BaselineInitialized,
                extra_validity_reasons: vec![],
            },
        ];
        let dup_names = sign_manifest(dup_names);
        let two_arg_captured = vec![CapturedForeignBody {
            rust_identity: "rust-path-v1::f".into(),
            arg_count: 2,
            requires_safety_pre: false,
            abi: ForeignEntryAbi { kind: "c".into(), unwind: false },
        }];
        assert!(
            build_foreign_entry_contracts(
                &dup_names,
                &sample_hash('b'),
                &two_arg_captured,
                "Trusted.MirSemantics.UnitTheoremV2",
                "unwind",
                &sample_hash('c'),
            )
            .unwrap_err()
            .contains("duplicate parameter name")
        );

        // Missing captured body in manifest rejected.
        let mut two_captured = captured.clone();
        two_captured.push(CapturedForeignBody {
            rust_identity: "rust-path-v1::g".into(),
            arg_count: 0,
            requires_safety_pre: false,
            abi: ForeignEntryAbi { kind: "c".into(), unwind: false },
        });
        assert!(
            build_foreign_entry_contracts(
                &make_manifest("c", false, false, false),
                &sample_hash('b'),
                &two_captured,
                "Trusted.MirSemantics.UnitTheoremV2",
                "unwind",
                &sample_hash('c'),
            )
            .unwrap_err()
            .contains("missing foreign-ABI")
        );

        // Duplicate symbol across two distinct exports rejected.
        let mut dup_sym = make_manifest("c", false, false, false);
        dup_sym.exports.push(FfiExportManifestEntry {
            rust_identity: "rust-path-v1::g".into(),
            symbol: "f".into(),
            symbol_binding: SymbolBindingKind::NoMangle,
            requires_safety_pre: false,
            abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
            params: vec![],
            ret: simple_ret(),
            signature_sha256: String::new(),
        });
        let dup_sym = sign_manifest(dup_sym);
        assert!(
            build_foreign_entry_contracts(
                &dup_sym,
                &sample_hash('b'),
                &two_captured,
                "Trusted.MirSemantics.UnitTheoremV2",
                "unwind",
                &sample_hash('c'),
            )
            .unwrap_err()
            .contains("duplicate export symbol")
        );

        // Extra export not in capture.json rejected.
        assert!(
            build_foreign_entry_contracts(
                &make_manifest("c", false, false, false),
                &sample_hash('b'),
                &[],
                "Trusted.MirSemantics.UnitTheoremV2",
                "unwind",
                &sample_hash('c'),
            )
            .unwrap_err()
            .contains("not a foreign-ABI body")
        );
    }

    #[test]
    fn parse_contracts_strict_reports_violations_and_unknown_fields() {
        let manifest_sha = sample_hash('b');
        let manifest = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![FfiExportManifestEntry {
                rust_identity: "rust-path-v1::f".into(),
                symbol: "f".into(),
                symbol_binding: SymbolBindingKind::NoMangle,
                requires_safety_pre: false,
                abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
                params: vec![FfiExportManifestParam {
                    index: 0,
                    name: "x".into(),
                    ty: u32_ty(),
                    pass_mode: FfiPassMode::Direct { ext: None },
                    validity_class: ParamValidityClass::BaselineInitialized,
                    extra_validity_reasons: vec![],
                }],
                ret: simple_ret(),
                signature_sha256: String::new(),
            }],
            records: vec![],
            enums: vec![],
        });
        let captured = vec![CapturedForeignBody {
            rust_identity: "rust-path-v1::f".into(),
            arg_count: 1,
            requires_safety_pre: false,
            abi: ForeignEntryAbi { kind: "c".into(), unwind: false },
        }];
        let contracts = build_foreign_entry_contracts(
            &manifest,
            &manifest_sha,
            &captured,
            "Trusted.MirSemantics.UnitTheoremV2",
            "unwind",
            &sample_hash('c'),
        )
        .unwrap();
        let valid_arr = serde_json::to_value(&contracts).unwrap().as_array().unwrap().clone();

        // Valid round-trip yields zero violations and zero unknown fields.
        let spec_sha = sample_hash('c');
        let mut unknown = Vec::new();
        let mut violations = Vec::new();
        let parsed = parse_foreign_entry_contracts_strict(
            &valid_arr,
            Some(&manifest_sha),
            "Trusted.MirSemantics.UnitTheoremV2",
            &spec_sha,
            "x86_64-unknown-linux-gnu",
            &mut unknown,
            &mut violations,
        )
        .unwrap();
        assert_eq!(parsed, contracts);
        assert!(unknown.is_empty());
        assert!(violations.is_empty());

        // Tampered unwind=true, wrong manifest_hash, mismatched theorem label,
        // wrong safety_pre evidence_hash, missing baseline clause, missing
        // ambient clause, non-residual discharge, orphan warning, and unknown
        // key.
        let mut tampered = valid_arr[0].clone();
        tampered["abi"]["unwind"] = serde_json::json!(true);
        tampered["manifest_hash"] = serde_json::json!(sample_hash('f'));
        tampered["theorem"] = serde_json::json!("BodyVerified (Trusted.MirSemantics.CrateTheorem)");
        tampered["extra_field"] = serde_json::json!(123);
        let clauses = tampered["clauses"].as_array_mut().unwrap();
        clauses.retain(|cl| cl["id"] != "entry_validity.baseline_byte_initialization");
        clauses[0]["discharge"] = serde_json::json!("by_c_typing");
        clauses[1]["discharge"] = serde_json::json!("by_build_assert");
        clauses[2]["discharge"] = serde_json::json!("by_ffi_check");
        clauses.pop();
        clauses.push(serde_json::json!({
            "id": "safety_pre",
            "source": "safety_pre",
            "statement": "forged safety_pre",
            "discharge": "residual",
            "evidence_hash": sample_hash('e'),
        }));
        clauses.push(serde_json::json!({
            "id": "protocol.check",
            "source": "protocol",
            "statement": "unmodeled Phase 2 protocol clause",
            "discharge": "residual",
        }));
        tampered["warnings"] = serde_json::json!([{
            "code": "extra_validity_parameter",
            "parameter": "nonexistent_param",
            "message": "orphan warning"
        }]);
        let mut unknown = Vec::new();
        let mut violations = Vec::new();
        let tampered_parsed = parse_foreign_entry_contracts_strict(
            &[tampered.clone(), tampered],
            Some(&manifest_sha),
            "Trusted.MirSemantics.UnitTheoremV2",
            &spec_sha,
            "x86_64-unknown-linux-gnu",
            &mut unknown,
            &mut violations,
        )
        .unwrap();
        // Forbidden Phase-1 string discharges are preserved faithfully rather
        // than silently rewritten to `Residual`.
        assert_eq!(tampered_parsed[0].clauses[0].discharge, CallerClauseDischarge::ByCTyping);
        assert_eq!(tampered_parsed[0].clauses[1].discharge, CallerClauseDischarge::ByBuildAssert);
        assert_eq!(tampered_parsed[0].clauses[2].discharge, CallerClauseDischarge::ByFfiCheck);
        assert!(unknown.iter().any(|p| p == "/foreign_entry_contracts/0/extra_field"));
        assert!(violations.iter().any(|v| v.contains("abi/unwind")));
        assert!(violations.iter().any(|v| v.contains("ffi_exports_manifest_sha256")));
        assert!(violations.iter().any(|v| v.contains("audit.canonicalRoot")));
        assert!(violations.iter().any(|v| v.contains("specification_manifest_sha256")));
        assert!(violations.iter().any(|v| v.contains("baseline_byte_initialization")));
        assert!(violations.iter().any(|v| v.contains("unverified discharge")));
        assert!(violations.iter().any(|v| v.contains("claims `protocol`")));
        assert!(violations.iter().any(|v| v.contains("no matching `entry_validity.param.*`")));
        assert!(violations.iter().any(|v| v.contains("missing required ambient clause")));
        assert!(violations.iter().any(|v| v.contains("duplicates earlier contract")));
        assert!(violations.iter().any(|v| v.contains("duplicates earlier contract symbol")));

        // Clause `id` <-> `source` mismatches fail strict validation.
        for (bad_id, bad_src, expected_substr) in [
            ("safety_pre", "ambient", "unrecognized ambient clause id `safety_pre`"),
            ("ambient.unknown", "ambient", "unrecognized ambient clause id `ambient.unknown`"),
            ("safety_pre.extra", "safety_pre", "invalid clause id `safety_pre.extra`"),
            ("entry_validity.bogus", "entry_validity", "invalid clause id `entry_validity.bogus`"),
            (
                "entry_validity.param.abc.x",
                "entry_validity",
                "invalid clause id `entry_validity.param.abc.x`",
            ),
        ] {
            let mut bad_clause_contract = valid_arr[0].clone();
            bad_clause_contract["clauses"].as_array_mut().unwrap().push(serde_json::json!({
                "id": bad_id,
                "source": bad_src,
                "statement": "mismatched clause",
                "discharge": "residual",
                "evidence_hash": spec_sha,
            }));
            let mut unk = Vec::new();
            let mut viols = Vec::new();
            let _ = parse_foreign_entry_contracts_strict(
                &[bad_clause_contract],
                Some(&manifest_sha),
                "Trusted.MirSemantics.UnitTheoremV2",
                &spec_sha,
                "x86_64-unknown-linux-gnu",
                &mut unk,
                &mut viols,
            )
            .unwrap();
            assert!(
                viols.iter().any(|v| v.contains(expected_substr)),
                "expected `{expected_substr}` for ({bad_id}, {bad_src}), got {viols:?}"
            );
        }
    }

    #[test]
    fn validate_ffi_exports_manifest_memoizes_diamond_record_dag() {
        let repr_c = FfiReprFlags {
            c: true,
            transparent: false,
            packed: false,
            align_bytes: None,
            pack_bytes: None,
            int_repr: None,
        };
        let build_diamond = |leaf_ty: FfiType| -> FfiExportsManifestFile {
            let mut records = Vec::with_capacity(41);
            records.push(FfiRecordLayout {
                rust_name: "demo::S0".into(),
                is_union: false,
                repr: repr_c.clone(),
                size_bytes: 0,
                align_bytes: 1,
                fields: vec![FfiFieldLayout {
                    name: "leaf".into(),
                    offset_bytes: 0,
                    size_bytes: 0,
                    align_bytes: 1,
                    ty: FfiType::Array { elem: Box::new(leaf_ty), len: 0, source_alias: None },
                }],
            });
            for k in 1..=40usize {
                let prev = format!("demo::S{}", k - 1);
                records.push(FfiRecordLayout {
                    rust_name: format!("demo::S{k}"),
                    is_union: false,
                    repr: repr_c.clone(),
                    size_bytes: 0,
                    align_bytes: 1,
                    fields: vec![
                        FfiFieldLayout {
                            name: "a".into(),
                            offset_bytes: 0,
                            size_bytes: 0,
                            align_bytes: 1,
                            ty: FfiType::Record { rust_name: prev.clone(), source_alias: None },
                        },
                        FfiFieldLayout {
                            name: "b".into(),
                            offset_bytes: 0,
                            size_bytes: 0,
                            align_bytes: 1,
                            ty: FfiType::Record { rust_name: prev, source_alias: None },
                        },
                    ],
                });
            }
            sign_manifest(FfiExportsManifestFile {
                schema_version: 1,
                target: "x86_64-unknown-linux-gnu".into(),
                pointer_bits: 64,
                c_char_signed: true,
                ambient_obligations: default_ambient_obligations(),
                exports: vec![FfiExportManifestEntry {
                    rust_identity: "rust-path-v1::diamond".into(),
                    symbol: "diamond".into(),
                    symbol_binding: SymbolBindingKind::NoMangle,
                    requires_safety_pre: false,
                    abi: FfiExportManifestAbi {
                        kind: "c".into(),
                        unwind: false,
                        c_variadic: false,
                    },
                    params: vec![FfiExportManifestParam {
                        index: 0,
                        name: "d".into(),
                        ty: FfiType::Record { rust_name: "demo::S40".into(), source_alias: None },
                        pass_mode: FfiPassMode::Ignore,
                        validity_class: ParamValidityClass::BaselineInitialized,
                        extra_validity_reasons: vec![],
                    }],
                    ret: simple_ret(),
                    signature_sha256: String::new(),
                }],
                records,
                enums: vec![],
            })
        };

        // 40-level baseline diamond DAG validates cleanly in linear time.
        let baseline_diamond = build_diamond(u32_ty());
        validate_ffi_exports_manifest(&baseline_diamond).unwrap();

        // 40-level diamond DAG with a `bool` leaf still fails closed when
        // downgraded to `BaselineInitialized`.
        let bool_diamond = build_diamond(FfiType::Bool { source_alias: None });
        let err = validate_ffi_exports_manifest(&bool_diamond).unwrap_err();
        assert!(err.contains("extra-validity type"), "unexpected error: {err}");
    }

    #[test]
    fn validate_ffi_exports_manifest_rejects_by_value_layout_cycles_in_linear_time() {
        let repr_c = FfiReprFlags {
            c: true,
            transparent: false,
            packed: false,
            align_bytes: None,
            pack_bytes: None,
            int_repr: None,
        };
        let make_export = |param_ty: FfiType| FfiExportManifestEntry {
            rust_identity: "rust-path-v1::cycle_probe".into(),
            symbol: "cycle_probe".into(),
            symbol_binding: SymbolBindingKind::NoMangle,
            requires_safety_pre: false,
            abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
            params: vec![FfiExportManifestParam {
                index: 0,
                name: "x".into(),
                ty: param_ty,
                pass_mode: FfiPassMode::Ignore,
                validity_class: ParamValidityClass::BaselineInitialized,
                extra_validity_reasons: vec![],
            }],
            ret: simple_ret(),
            // Deliberately unsigned/bogus: cycle rejection must fire before
            // signature verification and never blow up exponentially.
            signature_sha256: sample_hash('0'),
        };
        let make_record =
            |rust_name: &str, is_union: bool, fields: Vec<FfiFieldLayout>| FfiRecordLayout {
                rust_name: rust_name.into(),
                is_union,
                repr: repr_c.clone(),
                size_bytes: 0,
                align_bytes: 1,
                fields,
            };
        let field = |name: &str, ty: FfiType| FfiFieldLayout {
            name: name.into(),
            offset_bytes: 0,
            size_bytes: 0,
            align_bytes: 1,
            ty,
        };

        // (a) Simple direct self-cycle (`struct SelfCycle([SelfCycle; 0])`).
        let self_cycle = FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![make_export(FfiType::Record {
                rust_name: "demo::SelfCycle".into(),
                source_alias: None,
            })],
            records: vec![make_record(
                "demo::SelfCycle",
                false,
                vec![field(
                    "self_arr",
                    FfiType::Array {
                        elem: Box::new(FfiType::Record {
                            rust_name: "demo::SelfCycle".into(),
                            source_alias: None,
                        }),
                        len: 0,
                        source_alias: None,
                    },
                )],
            )],
            enums: vec![],
        };
        let err = validate_ffi_exports_manifest(&self_cycle).unwrap_err();
        assert!(err.contains("cyclic by-value record layout"), "unexpected error: {err}");

        // (a) Mutual record cycle through a tuple (`A -> (u32, B)`, `B -> A`).
        let mutual_records = FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![make_export(FfiType::Record {
                rust_name: "demo::A".into(),
                source_alias: None,
            })],
            records: vec![
                make_record(
                    "demo::A",
                    false,
                    vec![field(
                        "b",
                        FfiType::Tuple {
                            elems: vec![
                                u32_ty(),
                                FfiType::Record { rust_name: "demo::B".into(), source_alias: None },
                            ],
                            source_alias: None,
                        },
                    )],
                ),
                make_record(
                    "demo::B",
                    false,
                    vec![field(
                        "a",
                        FfiType::Record { rust_name: "demo::A".into(), source_alias: None },
                    )],
                ),
            ],
            enums: vec![],
        };
        let err = validate_ffi_exports_manifest(&mutual_records).unwrap_err();
        assert!(err.contains("cyclic by-value record layout"), "unexpected error: {err}");

        // (a) Union by-value cycle and `Option<Self>` by-value cycle.
        let union_cycle = FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![make_export(FfiType::Record {
                rust_name: "demo::CyclicUnion".into(),
                source_alias: None,
            })],
            records: vec![make_record(
                "demo::CyclicUnion",
                true,
                vec![field(
                    "u",
                    FfiType::Record { rust_name: "demo::CyclicUnion".into(), source_alias: None },
                )],
            )],
            enums: vec![],
        };
        let err = validate_ffi_exports_manifest(&union_cycle).unwrap_err();
        assert!(err.contains("cyclic by-value record layout"), "unexpected error: {err}");

        let option_cycle = FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![make_export(FfiType::Record {
                rust_name: "demo::OptCycle".into(),
                source_alias: None,
            })],
            records: vec![make_record(
                "demo::OptCycle",
                false,
                vec![field(
                    "opt",
                    FfiType::Option {
                        inner: Box::new(FfiType::Record {
                            rust_name: "demo::OptCycle".into(),
                            source_alias: None,
                        }),
                        source_alias: None,
                    },
                )],
            )],
            enums: vec![],
        };
        let err = validate_ffi_exports_manifest(&option_cycle).unwrap_err();
        assert!(err.contains("cyclic by-value record layout"), "unexpected error: {err}");

        // (a) Mutual `Record <-> Enum` by-value cycle.
        let record_enum_cycle = FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![make_export(FfiType::Record {
                rust_name: "demo::RecE".into(),
                source_alias: None,
            })],
            records: vec![make_record(
                "demo::RecE",
                false,
                vec![field(
                    "e",
                    FfiType::Enum {
                        rust_name: "demo::EnumR".into(),
                        is_fieldless: false,
                        source_alias: None,
                    },
                )],
            )],
            enums: vec![FfiEnumLayout {
                rust_name: "demo::EnumR".into(),
                is_fieldless: false,
                repr: repr_c.clone(),
                size_bytes: 8,
                align_bytes: 4,
                discr_bits: 8,
                discr_signed: false,
                tag_encoding: FfiEnumTagEncoding::Single { inhabited_variant: 0 },
                discriminants: vec![FfiEnumVariant {
                    name: "Wrap".into(),
                    value_str: "0".into(),
                    raw_bits_hex: "none".into(),
                    fields: vec![field(
                        "0",
                        FfiType::Record { rust_name: "demo::RecE".into(), source_alias: None },
                    )],
                }],
            }],
        };
        let err = validate_ffi_exports_manifest(&record_enum_cycle).unwrap_err();
        assert!(err.contains("cyclic by-value"), "unexpected error: {err}");

        // (b) N=32 cyclic diamond DAGs (root back-edge, interior back-edge, and
        // leaf self-cycle) fail closed in bounded linear time (2^32 visits
        // would stall if memoization were bypassed) both via manifest
        // validation and via direct `ty_requires_structural_extra_validity`.
        for back_edge_target in ["demo::S32", "demo::S16", "demo::S0"] {
            let mut records = Vec::with_capacity(33);
            records.push(make_record(
                "demo::S0",
                false,
                vec![field(
                    "back",
                    FfiType::Array {
                        elem: Box::new(FfiType::Record {
                            rust_name: back_edge_target.into(),
                            source_alias: None,
                        }),
                        len: 0,
                        source_alias: None,
                    },
                )],
            ));
            for k in 1..=32usize {
                let prev = format!("demo::S{}", k - 1);
                records.push(make_record(
                    &format!("demo::S{k}"),
                    false,
                    vec![
                        field("a", FfiType::Record { rust_name: prev.clone(), source_alias: None }),
                        field("b", FfiType::Record { rust_name: prev, source_alias: None }),
                    ],
                ));
            }
            let cyclic_diamond = FfiExportsManifestFile {
                schema_version: 1,
                target: "x86_64-unknown-linux-gnu".into(),
                pointer_bits: 64,
                c_char_signed: true,
                ambient_obligations: default_ambient_obligations(),
                exports: vec![make_export(FfiType::Record {
                    rust_name: "demo::S32".into(),
                    source_alias: None,
                })],
                records,
                enums: vec![],
            };
            let err = validate_ffi_exports_manifest(&cyclic_diamond).unwrap_err();
            assert!(
                err.contains("cyclic by-value record layout"),
                "expected cycle error for back-edge `{back_edge_target}`, got: {err}"
            );

            // Direct defense-in-depth check on
            // `ty_requires_structural_extra_validity`.
            let records_by_name: BTreeMap<&str, &FfiRecordLayout> =
                cyclic_diamond.records.iter().map(|r| (r.rust_name.as_str(), r)).collect();
            let mut memo = BTreeMap::new();
            let root_ty = FfiType::Record { rust_name: "demo::S32".into(), source_alias: None };
            let direct_err =
                ty_requires_structural_extra_validity(&root_ty, &records_by_name, &mut memo)
                    .unwrap_err();
            assert!(
                direct_err.contains("cyclic by-value record layout"),
                "expected direct cycle error for back-edge `{back_edge_target}`, got: {direct_err}"
            );
        }

        // (c) Valid indirection-mediated self-referential struct (linked list
        // `struct Node { next: *mut Node, opt_next: Option<NonNull<Node>>, val: u32 }`)
        // remains accepted.
        let linked_list = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![FfiExportManifestEntry {
                rust_identity: "rust-path-v1::node_walk".into(),
                symbol: "node_walk".into(),
                symbol_binding: SymbolBindingKind::NoMangle,
                requires_safety_pre: false,
                abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
                params: vec![FfiExportManifestParam {
                    index: 0,
                    name: "head".into(),
                    ty: FfiType::Record { rust_name: "demo::Node".into(), source_alias: None },
                    pass_mode: FfiPassMode::Indirect { on_stack: false },
                    validity_class: ParamValidityClass::BaselineInitialized,
                    extra_validity_reasons: vec![],
                }],
                ret: simple_ret(),
                signature_sha256: String::new(),
            }],
            records: vec![make_record(
                "demo::Node",
                false,
                vec![
                    field(
                        "next",
                        FfiType::Ptr {
                            pointee: Box::new(FfiType::Record {
                                rust_name: "demo::Node".into(),
                                source_alias: None,
                            }),
                            is_const: false,
                            source_alias: None,
                        },
                    ),
                    field(
                        "opt_next",
                        FfiType::Option {
                            inner: Box::new(FfiType::NonNull {
                                pointee: Box::new(FfiType::Record {
                                    rust_name: "demo::Node".into(),
                                    source_alias: None,
                                }),
                                source_alias: None,
                            }),
                            source_alias: None,
                        },
                    ),
                    field("val", u32_ty()),
                ],
            )],
            enums: vec![],
        });
        validate_ffi_exports_manifest(&linked_list).unwrap();
    }

    #[test]
    fn ty_requires_structural_extra_validity_avoids_depth_truncation_memo_poisoning() {
        let repr_c = FfiReprFlags {
            c: true,
            transparent: false,
            packed: false,
            align_bytes: None,
            pack_bytes: None,
            int_repr: None,
        };
        let field = |name: &str, ty: FfiType| FfiFieldLayout {
            name: name.into(),
            offset_bytes: 0,
            size_bytes: 4,
            align_bytes: 4,
            ty,
        };
        let make_record = |rust_name: &str, fields: Vec<FfiFieldLayout>| FfiRecordLayout {
            rust_name: rust_name.into(),
            is_union: false,
            repr: repr_c.clone(),
            size_bytes: 8,
            align_bytes: 4,
            fields,
        };
        let build_chain = |leaf_ty: FfiType| -> Vec<FfiRecordLayout> {
            let mut records = Vec::with_capacity(35);
            records.push(make_record("demo::S0", vec![field("x", leaf_ty)]));
            for k in 1..=34usize {
                records.push(make_record(
                    &format!("demo::S{k}"),
                    vec![field(
                        "f",
                        FfiType::Record {
                            rust_name: format!("demo::S{}", k - 1),
                            source_alias: None,
                        },
                    )],
                ));
            }
            records
        };
        let wrap_in_31_arrays = |mut inner: FfiType| -> FfiType {
            for _ in 0..31 {
                inner = FfiType::Array { elem: Box::new(inner), len: 1, source_alias: None };
            }
            inner
        };

        let s34_ty = || FfiType::Record { rust_name: "demo::S34".into(), source_alias: None };

        // 1. Exact Gate-2 R6 trigger: 35-level `#[repr(C)]` struct chain
        //    `S0..S34` plus `Wrap` (31 nested arrays of `S34`, and `b: bool`)
        //    with `p0: *const S34`, `p1: Wrap` (`ExtraValidity`), `p2: S34`
        //    (`BaselineInitialized`), plus a subsequent export `g(x: S34)`
        //    (`BaselineInitialized`). Combined depth through `Wrap`, 31
        //    arrays, and `S34..S0` exceeds 64, yet `S0..S34` must evaluate to
        //    `false` without poisoning `extra_validity_memo`.
        let mut records_with_wrap = build_chain(u32_ty());
        records_with_wrap.push(make_record(
            "demo::Wrap",
            vec![
                field("a", wrap_in_31_arrays(s34_ty())),
                field("b", FfiType::Bool { source_alias: None }),
            ],
        ));
        let wrap_manifest = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![
                FfiExportManifestEntry {
                    rust_identity: "rust-path-v1::f".into(),
                    symbol: "f".into(),
                    symbol_binding: SymbolBindingKind::NoMangle,
                    requires_safety_pre: false,
                    abi: FfiExportManifestAbi {
                        kind: "c".into(),
                        unwind: false,
                        c_variadic: false,
                    },
                    params: vec![
                        FfiExportManifestParam {
                            index: 0,
                            name: "p0".into(),
                            ty: FfiType::Ptr {
                                pointee: Box::new(s34_ty()),
                                is_const: true,
                                source_alias: None,
                            },
                            pass_mode: FfiPassMode::Direct { ext: None },
                            validity_class: ParamValidityClass::BaselineInitialized,
                            extra_validity_reasons: vec![],
                        },
                        FfiExportManifestParam {
                            index: 1,
                            name: "p1".into(),
                            ty: FfiType::Record {
                                rust_name: "demo::Wrap".into(),
                                source_alias: None,
                            },
                            pass_mode: FfiPassMode::Indirect { on_stack: false },
                            validity_class: ParamValidityClass::ExtraValidity,
                            extra_validity_reasons: vec![
                                "`bool` requires bit pattern in {0, 1} (absent type punning)"
                                    .into(),
                            ],
                        },
                        FfiExportManifestParam {
                            index: 2,
                            name: "p2".into(),
                            ty: s34_ty(),
                            pass_mode: FfiPassMode::Direct { ext: None },
                            validity_class: ParamValidityClass::BaselineInitialized,
                            extra_validity_reasons: vec![],
                        },
                    ],
                    ret: simple_ret(),
                    signature_sha256: String::new(),
                },
                FfiExportManifestEntry {
                    rust_identity: "rust-path-v1::g".into(),
                    symbol: "g".into(),
                    symbol_binding: SymbolBindingKind::NoMangle,
                    requires_safety_pre: false,
                    abi: FfiExportManifestAbi {
                        kind: "c".into(),
                        unwind: false,
                        c_variadic: false,
                    },
                    params: vec![FfiExportManifestParam {
                        index: 0,
                        name: "x".into(),
                        ty: s34_ty(),
                        pass_mode: FfiPassMode::Direct { ext: None },
                        validity_class: ParamValidityClass::BaselineInitialized,
                        extra_validity_reasons: vec![],
                    }],
                    ret: simple_ret(),
                    signature_sha256: String::new(),
                },
            ],
            records: records_with_wrap,
            enums: vec![],
        });
        validate_ffi_exports_manifest(&wrap_manifest).unwrap();

        // 2. Direct deep nested array parameter `p1: [[...[S34; 1]...; 1]; 1]`
        //    (31 arrays around 35-level baseline struct chain, combined walk
        //    depth 66 > 64) marked `BaselineInitialized` validates cleanly.
        let deep_array_manifest = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![FfiExportManifestEntry {
                rust_identity: "rust-path-v1::deep_array".into(),
                symbol: "deep_array".into(),
                symbol_binding: SymbolBindingKind::NoMangle,
                requires_safety_pre: false,
                abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
                params: vec![
                    FfiExportManifestParam {
                        index: 0,
                        name: "p0".into(),
                        ty: FfiType::Ptr {
                            pointee: Box::new(s34_ty()),
                            is_const: true,
                            source_alias: None,
                        },
                        pass_mode: FfiPassMode::Direct { ext: None },
                        validity_class: ParamValidityClass::BaselineInitialized,
                        extra_validity_reasons: vec![],
                    },
                    FfiExportManifestParam {
                        index: 1,
                        name: "p1".into(),
                        ty: wrap_in_31_arrays(s34_ty()),
                        pass_mode: FfiPassMode::Indirect { on_stack: false },
                        validity_class: ParamValidityClass::BaselineInitialized,
                        extra_validity_reasons: vec![],
                    },
                ],
                ret: simple_ret(),
                signature_sha256: String::new(),
            }],
            records: build_chain(u32_ty()),
            enums: vec![],
        });
        validate_ffi_exports_manifest(&deep_array_manifest).unwrap();

        // 3. Negative control: when the leaf `S0` carries a `bool` at combined
        //    walk depth > 64, downgrading `p1` to `BaselineInitialized` still
        //    fails closed.
        let deep_bool_manifest = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: deep_array_manifest.exports.clone(),
            records: build_chain(FfiType::Bool { source_alias: None }),
            enums: vec![],
        });
        let err = validate_ffi_exports_manifest(&deep_bool_manifest).unwrap_err();
        assert!(err.contains("extra-validity type"), "unexpected error: {err}");
    }

    #[test]
    fn system_abi_is_restricted_to_linux_targets() {
        assert!(is_linux_target_triple("x86_64-unknown-linux-gnu"));
        assert!(is_linux_target_triple("aarch64-unknown-linux-musl"));
        assert!(!is_linux_target_triple("x86_64-pc-windows-msvc"));
        assert!(!is_linux_target_triple("aarch64-apple-darwin"));
        assert!(!is_linux_target_triple("x86_64-linux-android"));
        assert!(!is_linux_target_triple("x86_64-unknown-linux-android"));

        let make_sys_manifest = |target: &str| {
            sign_manifest(FfiExportsManifestFile {
                schema_version: 1,
                target: target.into(),
                pointer_bits: 64,
                c_char_signed: true,
                ambient_obligations: default_ambient_obligations(),
                exports: vec![FfiExportManifestEntry {
                    rust_identity: "rust-path-v1::sys_fn".into(),
                    symbol: "sys_fn".into(),
                    symbol_binding: SymbolBindingKind::NoMangle,
                    requires_safety_pre: false,
                    abi: FfiExportManifestAbi {
                        kind: "system".into(),
                        unwind: false,
                        c_variadic: false,
                    },
                    params: vec![],
                    ret: simple_ret(),
                    signature_sha256: String::new(),
                }],
                records: vec![],
                enums: vec![],
            })
        };
        let captured = vec![CapturedForeignBody {
            rust_identity: "rust-path-v1::sys_fn".into(),
            arg_count: 0,
            requires_safety_pre: false,
            abi: ForeignEntryAbi { kind: "system".into(), unwind: false },
        }];

        // Linux target admits `extern "system"`.
        let linux_m = make_sys_manifest("x86_64-unknown-linux-gnu");
        let contracts = build_foreign_entry_contracts(
            &linux_m,
            &sample_hash('b'),
            &captured,
            "Trusted.MirSemantics.UnitTheoremV2",
            "unwind",
            &sample_hash('c'),
        )
        .unwrap();
        let arr = serde_json::to_value(&contracts).unwrap().as_array().unwrap().clone();

        // Non-Linux targets fail closed in manifest validation, contract
        // building, and strict receipt parsing.
        for bad_target in ["x86_64-pc-windows-msvc", "aarch64-apple-darwin"] {
            let bad_m = make_sys_manifest(bad_target);
            assert!(
                validate_ffi_exports_manifest(&bad_m).unwrap_err().contains("non-Linux target")
            );
            assert!(
                build_foreign_entry_contracts(
                    &bad_m,
                    &sample_hash('b'),
                    &captured,
                    "Trusted.MirSemantics.UnitTheoremV2",
                    "unwind",
                    &sample_hash('c'),
                )
                .unwrap_err()
                .contains("non-Linux target")
            );
            let mut unk = Vec::new();
            let mut viols = Vec::new();
            let _ = parse_foreign_entry_contracts_strict(
                &arr,
                Some(&sample_hash('b')),
                "Trusted.MirSemantics.UnitTheoremV2",
                &sample_hash('c'),
                bad_target,
                &mut unk,
                &mut viols,
            )
            .unwrap();
            assert!(
                viols.iter().any(|v| v.contains("non-Linux target")),
                "expected non-Linux target violation for `{bad_target}`, got {viols:?}"
            );
        }
    }

    #[test]
    fn canonical_root_contract_maps_explicitly_and_fails_closed_on_unknown() {
        let manifest = sign_manifest(FfiExportsManifestFile {
            schema_version: 1,
            target: "x86_64-unknown-linux-gnu".into(),
            pointer_bits: 64,
            c_char_signed: true,
            ambient_obligations: default_ambient_obligations(),
            exports: vec![FfiExportManifestEntry {
                rust_identity: "rust-path-v1::f".into(),
                symbol: "f".into(),
                symbol_binding: SymbolBindingKind::NoMangle,
                requires_safety_pre: true,
                abi: FfiExportManifestAbi { kind: "c".into(), unwind: false, c_variadic: false },
                params: vec![],
                ret: simple_ret(),
                signature_sha256: String::new(),
            }],
            records: vec![],
            enums: vec![],
        });
        let captured = vec![CapturedForeignBody {
            rust_identity: "rust-path-v1::f".into(),
            arg_count: 0,
            requires_safety_pre: true,
            abi: ForeignEntryAbi { kind: "c".into(), unwind: false },
        }];

        let v1 = build_foreign_entry_contracts(
            &manifest,
            &sample_hash('b'),
            &captured,
            "Trusted.MirSemantics.CrateTheorem",
            "unwind",
            &sample_hash('c'),
        )
        .unwrap();
        assert_eq!(v1[0].theorem, "BodyVerified (Trusted.MirSemantics.CrateTheorem)");
        assert!(
            v1[0]
                .clauses
                .iter()
                .find(|cl| cl.id == "safety_pre")
                .unwrap()
                .statement
                .contains("Specs.safety")
        );

        let v2 = build_foreign_entry_contracts(
            &manifest,
            &sample_hash('b'),
            &captured,
            "Trusted.MirSemantics.UnitTheoremV2",
            "unwind",
            &sample_hash('c'),
        )
        .unwrap();
        assert_eq!(v2[0].theorem, "BodyVerifiedV2 (Trusted.MirSemantics.UnitTheoremV2)");
        assert!(
            v2[0]
                .clauses
                .iter()
                .find(|cl| cl.id == "safety_pre")
                .unwrap()
                .statement
                .contains("SpecsV2.safety")
        );

        // MirEnvelope roots fail closed explicitly until anneal-spec lowers
        // foreign-ABI signatures.
        for env_root in [
            "Trusted.Framework.CrateMirEnvelopeTheorem",
            "Trusted.Framework.UnitMirEnvelopeTheorem",
        ] {
            assert!(
                build_foreign_entry_contracts(
                    &manifest,
                    &sample_hash('b'),
                    &captured,
                    env_root,
                    "unwind",
                    &sample_hash('c'),
                )
                .unwrap_err()
                .contains("MirEnvelope"),
                "expected MirEnvelope refusal for `{env_root}`"
            );
        }

        for bad_root in ["", "Trusted.Unknown.Root"] {
            assert!(
                build_foreign_entry_contracts(
                    &manifest,
                    &sample_hash('b'),
                    &captured,
                    bad_root,
                    "unwind",
                    &sample_hash('c'),
                )
                .unwrap_err()
                .contains("unsupported canonical audit root"),
                "expected failure for root `{bad_root}`"
            );
        }
    }

    #[test]
    fn extract_captured_foreign_info_authenticates_config_and_body_fields() {
        let base = serde_json::json!({
            "configuration": {
                "allow_foreign_exports": true
            },
            "program": {
                "bodies": [{
                    "arg_count": 1,
                    "identity": "rust-path-v1::ext_fn",
                    "is_unsafe": true,
                    "abi": { "kind": "c", "unwind": false }
                }]
            }
        });
        let extracted = extract_captured_foreign_info_from_capture_json(
            &serde_json::to_vec(&base).unwrap(),
            true,
        )
        .unwrap();
        assert_eq!(extracted.allow_foreign_exports, Some(true));
        assert_eq!(extracted.foreign_bodies.len(), 1);
        assert!(extracted.foreign_bodies[0].requires_safety_pre);

        // Explicit `allow_foreign_exports: false` fails closed.
        let mut bad_false = base.clone();
        bad_false["configuration"]["allow_foreign_exports"] = serde_json::json!(false);
        assert!(
            extract_captured_foreign_info_from_capture_json(
                &serde_json::to_vec(&bad_false).unwrap(),
                true,
            )
            .unwrap_err()
            .contains("omitted rather than false")
        );

        for missing in ["arg_count", "identity", "is_unsafe"] {
            let mut tampered = base.clone();
            tampered["program"]["bodies"][0].as_object_mut().unwrap().remove(missing);
            let err = extract_captured_foreign_info_from_capture_json(
                &serde_json::to_vec(&tampered).unwrap(),
                true,
            )
            .unwrap_err();
            assert!(err.contains(missing), "expected missing field `{missing}` error, got `{err}`");
        }

        // Non-unwinding external `extern "C"` and Linux `extern "system"` stubs
        // are admitted as outgoing `--assume-stub` declarations and excluded
        // from exported `foreign_bodies` (with or without
        // `allow_foreign_exports`).
        let mut ext_c = base.clone();
        ext_c["configuration"].as_object_mut().unwrap().remove("allow_foreign_exports");
        ext_c["program"]["bodies"][0]["is_external"] = serde_json::json!(true);
        for require_meta in [false, true] {
            let extracted = extract_captured_foreign_info_from_capture_json(
                &serde_json::to_vec(&ext_c).unwrap(),
                require_meta,
            )
            .unwrap();
            assert_eq!(extracted.allow_foreign_exports, Some(false));
            assert!(extracted.foreign_bodies.is_empty());
        }

        let mut ext_sys_linux = ext_c.clone();
        ext_sys_linux["configuration"]["target"] = serde_json::json!("x86_64-unknown-linux-gnu");
        ext_sys_linux["program"]["bodies"][0]["abi"] =
            serde_json::json!({ "kind": "system", "unwind": false });
        let extracted_sys = extract_captured_foreign_info_from_capture_json(
            &serde_json::to_vec(&ext_sys_linux).unwrap(),
            false,
        )
        .unwrap();
        assert_eq!(extracted_sys.target.as_deref(), Some("x86_64-unknown-linux-gnu"));
        assert!(extracted_sys.foreign_bodies.is_empty());

        // Pairing a Linux `capture.json` carrying an external `extern "system"`
        // stub with a non-Linux expected receipt target must fail closed.
        for non_linux_target in ["x86_64-pc-windows-msvc", "x86_64-apple-darwin"] {
            let err = extract_captured_foreign_info_from_capture_json_with_max_bytes(
                &serde_json::to_vec(&ext_sys_linux).unwrap(),
                false,
                Some(non_linux_target),
                MAX_FOREIGN_ARTIFACT_JSON_BYTES,
            )
            .unwrap_err();
            assert!(
                err.contains("non-Linux target") && err.contains(non_linux_target),
                "expected non-Linux receipt target rejection for {non_linux_target}, got `{err}`"
            );
        }

        // External unwinding foreign-ABI stubs (`C-unwind` / `system-unwind`)
        // fail closed regardless of `require_foreign_metadata`.
        for kind in ["c", "system"] {
            let mut ext_unwind = ext_sys_linux.clone();
            ext_unwind["program"]["bodies"][0]["abi"] =
                serde_json::json!({ "kind": kind, "unwind": true });
            for require_meta in [false, true] {
                let err = extract_captured_foreign_info_from_capture_json(
                    &serde_json::to_vec(&ext_unwind).unwrap(),
                    require_meta,
                )
                .unwrap_err();
                assert!(
                    err.contains("external unwinding foreign-ABI body"),
                    "expected unwinding external stub error for `{kind}`, got `{err}`"
                );
            }
        }

        // External `system`-ABI stubs on non-Linux or missing target fail
        // closed.
        let mut ext_sys_darwin = ext_sys_linux.clone();
        ext_sys_darwin["configuration"]["target"] = serde_json::json!("x86_64-apple-darwin");
        let err_darwin = extract_captured_foreign_info_from_capture_json(
            &serde_json::to_vec(&ext_sys_darwin).unwrap(),
            false,
        )
        .unwrap_err();
        assert!(err_darwin.contains("non-Linux target"), "{err_darwin}");

        let mut ext_sys_no_target = ext_sys_linux;
        ext_sys_no_target["configuration"].as_object_mut().unwrap().remove("target");
        let err_no_target = extract_captured_foreign_info_from_capture_json(
            &serde_json::to_vec(&ext_sys_no_target).unwrap(),
            false,
        )
        .unwrap_err();
        assert!(err_no_target.contains("without `configuration.target`"), "{err_no_target}");

        // External Rust-ABI bodies remain ignored.
        let mut ext_rust = base;
        ext_rust["program"]["bodies"][0]["is_external"] = serde_json::json!(true);
        ext_rust["program"]["bodies"][0]["abi"] = serde_json::json!({ "kind": "rust" });
        let extracted_rust = extract_captured_foreign_info_from_capture_json(
            &serde_json::to_vec(&ext_rust).unwrap(),
            false,
        )
        .unwrap();
        assert!(extracted_rust.foreign_bodies.is_empty());

        // Duplicate keys in retained `capture.json` `configuration` fail closed
        // via `StrictJsonDom`.
        let dup_capture = br#"{
            "configuration": {
                "allow_foreign_exports": false,
                "allow_foreign_exports": true
            },
            "program": { "bodies": [] }
        }"#;
        let dup_err =
            extract_captured_foreign_info_from_capture_json(dup_capture, true).unwrap_err();
        assert!(dup_err.contains("duplicate"), "expected duplicate-key error, got `{dup_err}`");

        // Duplicate keys in `ffi_exports.json` also fail closed via
        // `StrictJsonDom`.
        let dup_ffi =
            br#"{"schema_version": 1, "schema_version": 1, "target": "x86_64-unknown-linux-gnu"}"#;
        let ffi_err = parse_ffi_exports_manifest(dup_ffi, "x86_64-unknown-linux-gnu").unwrap_err();
        assert!(ffi_err.contains("duplicate"), "expected duplicate-key error, got `{ffi_err}`");
    }

    #[test]
    fn strict_artifact_parsers_accept_deep_capture_and_ffi_type_nesting() {
        // 1. Valid `ffi_exports.json` with 63 nested 1-tuples (within
        //    `MAX_FFI_TYPE_DEPTH = 64`, JSON container depth 132 > 128) and
        //    63 nested arrays (JSON container depth 69 > 64) both parse
        //    cleanly.
        let mut nested_tuple = u32_ty();
        for _ in 0..63 {
            nested_tuple = FfiType::Tuple { elems: vec![nested_tuple], source_alias: None };
        }
        let mut nested_array = u32_ty();
        for _ in 0..63 {
            nested_array =
                FfiType::Array { elem: Box::new(nested_array), len: 1, source_alias: None };
        }
        for (name, ty) in [("deep_tuple", nested_tuple), ("deep_array", nested_array)] {
            let manifest = sign_manifest(FfiExportsManifestFile {
                schema_version: 1,
                target: "x86_64-unknown-linux-gnu".into(),
                pointer_bits: 64,
                c_char_signed: true,
                ambient_obligations: default_ambient_obligations(),
                exports: vec![FfiExportManifestEntry {
                    rust_identity: format!("rust-path-v1::{name}"),
                    symbol: name.into(),
                    symbol_binding: SymbolBindingKind::NoMangle,
                    requires_safety_pre: false,
                    abi: FfiExportManifestAbi {
                        kind: "c".into(),
                        unwind: false,
                        c_variadic: false,
                    },
                    params: vec![FfiExportManifestParam {
                        index: 0,
                        name: "x".into(),
                        ty,
                        pass_mode: FfiPassMode::Direct { ext: None },
                        validity_class: ParamValidityClass::BaselineInitialized,
                        extra_validity_reasons: vec![],
                    }],
                    ret: simple_ret(),
                    signature_sha256: String::new(),
                }],
                records: vec![],
                enums: vec![],
            });
            let bytes = serde_json::to_vec(&manifest).unwrap();
            let parsed = parse_ffi_exports_manifest(&bytes, "x86_64-unknown-linux-gnu").unwrap();
            assert_eq!(parsed, manifest);
        }

        // 2. Pure-Rust `capture.json` with a 120-level nested `local_tys`
        //    payload (exceeding `MAX_JSON_DEPTH = 64` and within
        //    `parse_capture_receipt`'s 128-level limit) parses cleanly.
        let mut deep_local = String::new();
        for _ in 0..115 {
            deep_local.push_str(r#"{"inner":"#);
        }
        deep_local.push_str("0");
        for _ in 0..115 {
            deep_local.push('}');
        }
        let deep_capture = format!(
            r#"{{"configuration":{{}},"program":{{"bodies":[{{"arg_count":0,"identity":"demo::f","is_unsafe":false,"local_tys":[{deep_local}]}}]}}}}"#
        );
        let extracted =
            extract_captured_foreign_info_from_capture_json(deep_capture.as_bytes(), false)
                .unwrap();
        assert_eq!(extracted.allow_foreign_exports, Some(false));
        assert!(extracted.foreign_bodies.is_empty());
    }
}
