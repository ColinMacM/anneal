// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Non-TCB CLI boundary for `cargo anneal report-upstream`.
//!
//! This module implements offline policy evaluation (`status`), deterministic
//! obfuscation and leak auditing (`check`), private non-git draft staging
//! (`stage`), and anti-TOCTOU browser handoff URL construction (`handoff`) for
//! the `report-upstream` skill.
//!
//! # Trust-boundary isolation
//!
//! This module lives strictly in `cargo-anneal`'s non-verification CLI layer
//! and is never imported by `verify`, `stage`, `target`, `toolchain`,
//! `ndjson_comparator`, Receipt Schema v3, or any verification TCB crate. It
//! performs zero network I/O and adds zero external Cargo dependencies.

#[cfg(unix)]
use std::os::unix::fs::{OpenOptionsExt as _, PermissionsExt as _};
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    ffi::OsStr,
    fmt::Write as _,
    fs,
    io::{self, Read as _, Write as _},
    path::{Component, Path, PathBuf},
    process::ExitCode,
    time::{SystemTime, UNIX_EPOCH},
};

use clap::{Args, Subcommand, ValueEnum};
use serde::{
    Deserialize, Deserializer, Serialize,
    de::{self, MapAccess, SeqAccess, Visitor},
};
use walkdir::WalkDir;

use crate::{
    core::{
        digest::sha256_bytes,
        sanitize::{is_dangerous_unicode, sanitize_inline_string},
    },
    sys_util::SafeFs,
};

/// Environment variable governing upstream reporting behavior.
pub const ENV_REPORT_ISSUES_UPSTREAM: &str = "ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM";

/// Default target GitHub repository (`<owner>/<repo>`).
pub const DEFAULT_REPO: &str = "google/anneal";

/// Conservative maximum ASCII length for Tier-1b pre-filled GitHub issue URLs
/// (stays comfortably under GitHub/CDN HTTP 414 URI limits).
pub const MAX_TIER1B_URL_BYTES: usize = 7_500;

/// Maximum report input size read from disk or stdin (1 MiB).
const MAX_REPORT_INPUT_BYTES: u64 = 1024 * 1024;

/// Maximum per-file size scanned when extracting workspace identifiers
/// (256 KiB).
const MAX_WORKSPACE_FILE_BYTES: u64 = 256 * 1024;

/// Maximum number of source files scanned in a workspace to keep `check` fast.
const MAX_WORKSPACE_FILES_SCANNED: usize = 2_000;

/// Maximum JSON nesting depth accepted in `closed-vocab` mode.
const MAX_CLOSED_VOCAB_DEPTH: usize = 4;

/// Maximum total keys accepted across a `closed-vocab` JSON document.
const MAX_CLOSED_VOCAB_KEYS: usize = 64;

/// Maximum byte length of any closed-vocabulary string scalar.
const MAX_CLOSED_VOCAB_STRING_LEN: usize = 64;

/// Default exact-match allowlist of URL hosts permitted in upstream drafts.
const ALLOWED_URL_HOSTS: &[&str] =
    &["github.com", "anneal.rs", "doc.rust-lang.org", "lean-lang.org"];

/// Base62 alphabet used by classic GitHub PAT IEEE CRC-32 checksums.
const BASE62_ALPHABET: &[u8; 62] =
    b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

/// HTML elements whose `src`/`href`/`data` attributes can trigger zero-click
/// network fetches when rendered.
const HTML_AUTOFETCH_TAGS: &[&str] =
    &["img", "iframe", "audio", "video", "source", "script", "link", "object", "embed"];

/// Keys forbidden in `closed-vocab` JSON payloads because they commonly carry
/// unstructured free text, paths, or secrets.
const DISALLOWED_CLOSED_VOCAB_KEYS: &[&str] = &[
    "backtrace",
    "body",
    "code",
    "comment",
    "comments",
    "description",
    "detail",
    "details",
    "email",
    "file",
    "free_text",
    "free_text_note",
    "hostname",
    "log",
    "logs",
    "message",
    "note",
    "notes",
    "path",
    "raw",
    "secret",
    "snippet",
    "stderr",
    "stdout",
    "summary",
    "text",
    "title",
    "token",
    "trace",
    "user",
    "username",
];

/// Workspace directory names skipped during identifier extraction.
const WORKSPACE_SKIP_DIRS: &[&str] =
    &[".git", "target", ".lake", "node_modules", ".cargo", "vendor", ".direnv", "__pycache__"];

/// Common Rust/Lean/stdlib keywords, primitives, and generic synthetic MRE
/// placeholder names excluded from workspace-private identifier matching.
const STDLIB_AND_SYNTHETIC_STOPWORDS: &[&str] = &[
    "align",
    "alloc",
    "anneal",
    "Anneal",
    "args",
    "Array",
    "AsMut",
    "AsRef",
    "assert",
    "assert_eq",
    "assert_ne",
    "async",
    "await",
    "BitVec",
    "body",
    "bool",
    "Bool",
    "Box",
    "break",
    "ByteArray",
    "bytes",
    "Captured",
    "cargo",
    "char",
    "Char",
    "check",
    "claim",
    "Clone",
    "clone",
    "const",
    "continue",
    "Copy",
    "core",
    "count",
    "crate",
    "Crate",
    "CrateTheorem",
    "CrateTheoremV2",
    "CrateV2",
    "data",
    "Debug",
    "Default",
    "default",
    "deref",
    "Deref",
    "DerefMut",
    "Display",
    "Drop",
    "drop",
    "elem",
    "else",
    "enum",
    "error",
    "Error",
    "example",
    "Example",
    "exists",
    "expect",
    "Expected",
    "expose",
    "extern",
    "false",
    "False",
    "first",
    "forall",
    "from",
    "From",
    "helper",
    "i128",
    "i16",
    "i32",
    "i64",
    "impl",
    "import",
    "index",
    "init",
    "Init",
    "input",
    "into",
    "Into",
    "isize",
    "item",
    "iter",
    "json",
    "last",
    "lean",
    "Lean",
    "lemma",
    "length",
    "List",
    "loop",
    "main",
    "match",
    "MaybeUninit",
    "MirAst",
    "miri",
    "MirSemantics",
    "MirWp",
    "module",
    "move",
    "namespace",
    "None",
    "NonNull",
    "offset",
    "open",
    "Option",
    "output",
    "panic",
    "PartialEq",
    "PartialOrd",
    "PhantomData",
    "prelude",
    "proof",
    "Proof",
    "property",
    "public",
    "read",
    "repro",
    "Repro",
    "Result",
    "return",
    "rust",
    "rustc",
    "safety",
    "sample",
    "Sample",
    "section",
    "self",
    "Self",
    "Send",
    "size",
    "Sized",
    "slice",
    "Some",
    "spec",
    "Spec",
    "specs",
    "Specs",
    "SpecsV2",
    "static",
    "status",
    "String",
    "struct",
    "structure",
    "super",
    "Sync",
    "target",
    "test",
    "tests",
    "theorem",
    "todo",
    "toml",
    "trait",
    "true",
    "True",
    "Trusted",
    "type",
    "u128",
    "UInt16",
    "UInt32",
    "UInt64",
    "UInt8",
    "UnitTheorem",
    "UnitTheoremV2",
    "unsafe",
    "unwrap",
    "usize",
    "USize",
    "value",
    "verify",
    "version",
    "where",
    "while",
    "wrapper",
    "Wrapper",
    "write",
    "zero",
];

/// CLI arguments for `cargo anneal report-upstream`.
#[derive(Args)]
pub struct ReportUpstreamArgs {
    #[command(subcommand)]
    pub command: ReportUpstreamCommand,
}

/// Subcommands under `cargo anneal report-upstream`.
#[derive(Subcommand)]
pub enum ReportUpstreamCommand {
    /// Evaluate `ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM` policy (offline, zero
    /// writes).
    Status(StatusArgs),
    /// Audit a report draft offline for obfuscation, beacons, and private
    /// leaks.
    Check(CheckArgs),
    /// Audit and atomically stage a `0600` draft strictly outside any git repo.
    Stage(StageArgs),
    /// Re-verify a staged draft and emit a Tier-1b (`<= 7,500` B) or Tier-1a
    /// URL.
    Handoff(HandoffArgs),
}

/// Arguments for `cargo anneal report-upstream status`.
#[derive(Args)]
pub struct StatusArgs {
    /// Emit machine-readable JSON on stdout.
    #[arg(long)]
    pub json: bool,
}

/// Audit mode for `check`, `stage`, and `handoff`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CheckMode {
    /// Strictly structured JSON containing only closed-vocabulary scalars.
    ClosedVocab,
    /// Clean-room synthetic Markdown/code draft scanned for private leaks.
    Synthetic,
}

/// Arguments for `cargo anneal report-upstream check`.
#[derive(Args)]
pub struct CheckArgs {
    /// Payload mode enforced by the deterministic gate.
    #[arg(long, value_enum)]
    pub mode: CheckMode,
    /// Optional closed-vocabulary schema identifier.
    #[arg(long, value_name = "SCHEMA_ID")]
    pub schema: Option<String>,
    /// Workspace root directory (or Cargo.toml path) for symbol extraction.
    #[arg(long, value_name = "DIR")]
    pub workspace: PathBuf,
    /// Draft file path, or `-` to read UTF-8 input from stdin.
    #[arg(long, value_name = "PATH_OR_STDIN")]
    pub input: PathBuf,
    /// Emit machine-readable JSON on stdout.
    #[arg(long)]
    pub json: bool,
}

/// Arguments for `cargo anneal report-upstream stage`.
#[derive(Args)]
pub struct StageArgs {
    /// Draft file path, or `-` to read UTF-8 input from stdin.
    #[arg(long, value_name = "PATH_OR_STDIN")]
    pub input: PathBuf,
    /// Payload mode enforced before staging.
    #[arg(long, value_enum)]
    pub mode: CheckMode,
    /// Optional closed-vocabulary schema identifier.
    #[arg(long, value_name = "SCHEMA_ID")]
    pub schema: Option<String>,
    /// Workspace root directory (or Cargo.toml path) for symbol extraction.
    #[arg(long, value_name = "DIR")]
    pub workspace: PathBuf,
    /// Optional closed `<SIGNAL_TYPE>` slug used in the staged filename.
    #[arg(long, value_name = "SIGNAL_TYPE")]
    pub signal: Option<String>,
    /// Optional closed fingerprint for cross-session deduplication (defaults
    /// to canonical SHA-256).
    #[arg(long, value_name = "FINGERPRINT")]
    pub fingerprint: Option<String>,
    /// Bypass cross-session fingerprint deduplication and re-stage the draft.
    #[arg(long)]
    pub force: bool,
    /// Override state root directory (defaults to
    /// `$XDG_STATE_HOME/anneal/reports` or
    /// `$HOME/.local/state/anneal/reports`). Must lie outside any git repo.
    #[arg(long, value_name = "DIR")]
    pub state_dir: Option<PathBuf>,
    /// Emit machine-readable JSON on stdout.
    #[arg(long)]
    pub json: bool,
}

/// Target GitHub intake surface for `handoff`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum HandoffKind {
    /// GitHub Issues (`/issues/new?template=...`).
    #[default]
    Issue,
    /// GitHub Discussions (`/discussions/new?category=...`).
    Discussion,
}

/// Browser handoff tier selection.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, ValueEnum)]
pub enum HandoffTierArg {
    /// Emit Tier-1b pre-filled URL if `<= 7,500` bytes; fail closed to Tier 1a.
    #[default]
    Auto,
    /// Request Tier-1b pre-filled URL (`<= 7,500` bytes; fails closed to
    /// Tier 1a on overflow).
    #[value(name = "1b")]
    Tier1b,
    /// Force Tier-1a zero-body template URL + local draft path.
    #[value(name = "1a")]
    Tier1a,
}

/// Arguments for `cargo anneal report-upstream handoff`.
#[derive(Args)]
pub struct HandoffArgs {
    /// Target GitHub surface (`issue` or `discussion`).
    #[arg(long, value_enum, default_value_t = HandoffKind::Issue)]
    pub kind: HandoffKind,
    /// Path to the staged draft file.
    #[arg(long, value_name = "PATH")]
    pub draft: PathBuf,
    /// GitHub issue template filename (required for `--kind issue`).
    #[arg(long, value_name = "TEMPLATE_ID")]
    pub template: Option<String>,
    /// GitHub Discussion category slug (required for `--kind discussion`,
    /// e.g. `agent-reports`).
    #[arg(long, value_name = "CATEGORY_SLUG")]
    pub category: Option<String>,
    /// Optional closed-vocabulary GitHub labels (comma-separated or repeated).
    #[arg(long, value_delimiter = ',', value_name = "LABEL")]
    pub labels: Vec<String>,
    /// Issue or discussion title for Tier-1b pre-fill (audited alongside the
    /// draft body).
    #[arg(long, value_name = "TITLE")]
    pub title: String,
    /// Payload mode re-checked against `--draft`.
    #[arg(long, value_enum)]
    pub mode: CheckMode,
    /// Optional closed-vocabulary schema identifier.
    #[arg(long, value_name = "SCHEMA_ID")]
    pub schema: Option<String>,
    /// Workspace root directory (or Cargo.toml path) for symbol extraction.
    #[arg(long, value_name = "DIR")]
    pub workspace: PathBuf,
    /// Target GitHub repository (`<owner>/<repo>`).
    #[arg(long, default_value = DEFAULT_REPO, value_name = "OWNER/REPO")]
    pub repo: String,
    /// Expected lowercase hex SHA-256 digest of `--draft` (anti-TOCTOU).
    #[arg(long, value_name = "HEX")]
    pub expected_sha256: Option<String>,
    /// Handoff tier preference (`auto`, `1b`, or `1a`).
    #[arg(long, value_enum, default_value_t = HandoffTierArg::Auto)]
    pub tier: HandoffTierArg,
    /// Emit machine-readable JSON on stdout.
    #[arg(long)]
    pub json: bool,
}

/// Effective reporting mode derived from
/// `ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ReportMode {
    Never,
    Ask,
    Always,
}

/// Provenance of the evaluated [`ReportMode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ModeSource {
    Env,
    Unset,
    InvalidFailClosed,
}

/// Output payload for `cargo anneal report-upstream status`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StatusOutput {
    pub env_var: &'static str,
    pub mode: ReportMode,
    pub source: ModeSource,
    pub suggest_setting_env: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub warning: Option<String>,
}

/// Individual deterministic check finding.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CheckFinding {
    pub kind: &'static str,
    pub detail: String,
}

/// Output payload for `cargo anneal report-upstream check`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CheckOutput {
    pub ok: bool,
    pub mode: CheckMode,
    pub findings: Vec<CheckFinding>,
    pub canonical_sha256: String,
    pub byte_len: usize,
}

/// Output payload for `cargo anneal report-upstream stage`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StageOutput {
    pub ok: bool,
    pub staged: bool,
    pub duplicate: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub draft_path: Option<String>,
    pub canonical_sha256: String,
    pub byte_len: usize,
    pub signal_type: String,
    pub fingerprint: String,
    pub cargo_anneal_version: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub first_seen_at: Option<u64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub findings: Vec<CheckFinding>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Emitted handoff tier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum EmittedTier {
    #[serde(rename = "1b")]
    Tier1b,
    #[serde(rename = "1a")]
    Tier1a,
}

/// Output payload for `cargo anneal report-upstream handoff`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HandoffOutput {
    pub ok: bool,
    pub kind: HandoffKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tier: Option<EmittedTier>,
    pub repo: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub template: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub category: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub labels: Vec<String>,
    pub title: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub url: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub url_bytes: Option<usize>,
    pub max_tier1b_url_bytes: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tier1b_url_bytes: Option<usize>,
    pub draft_path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub canonical_sha256: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fallback_reason: Option<&'static str>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub findings: Vec<CheckFinding>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Injectable environment snapshot used so unit tests stay pure and race-free
/// under `#[forbid(unsafe_code)]`.
#[derive(Clone, Debug, Default)]
struct EnvInputs {
    user: Option<String>,
    logname: Option<String>,
    home: Option<String>,
    hostname: Option<String>,
    xdg_state_home: Option<String>,
}

impl EnvInputs {
    fn from_process() -> Self {
        let read_var = |k: &str| env::var(k).ok().filter(|v| !v.is_empty());
        let hostname = read_var("HOSTNAME").or_else(|| {
            fs::read_to_string("/etc/hostname")
                .ok()
                .map(|s| s.trim().to_owned())
                .filter(|s| !s.is_empty())
        });
        Self {
            user: read_var("USER"),
            logname: read_var("LOGNAME"),
            home: read_var("HOME"),
            hostname,
            xdg_state_home: read_var("XDG_STATE_HOME"),
        }
    }
}

/// Strict JSON value parser that rejects duplicate object keys.
#[derive(Debug)]
enum StrictJsonValue {
    Null,
    Bool(bool),
    Number(serde_json::Number),
    String(String),
    Array(Vec<StrictJsonValue>),
    Object(BTreeMap<String, StrictJsonValue>),
}

impl StrictJsonValue {
    fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Number(n) => n.as_u64(),
            _ => None,
        }
    }

    fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Number(n) => n.as_i64(),
            _ => None,
        }
    }

    fn as_object(&self) -> Option<&BTreeMap<String, StrictJsonValue>> {
        match self {
            Self::Object(map) => Some(map),
            _ => None,
        }
    }

    fn as_array(&self) -> Option<&[StrictJsonValue]> {
        match self {
            Self::Array(items) => Some(items.as_slice()),
            _ => None,
        }
    }
}

impl<'de> Deserialize<'de> for StrictJsonValue {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct StrictVisitor;

        impl<'de> Visitor<'de> for StrictVisitor {
            type Value = StrictJsonValue;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("any valid JSON value without duplicate object keys")
            }

            fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> {
                Ok(StrictJsonValue::Bool(v))
            }

            fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
                Ok(StrictJsonValue::Number(v.into()))
            }

            fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
                Ok(StrictJsonValue::Number(v.into()))
            }

            fn visit_f64<E: de::Error>(self, v: f64) -> Result<Self::Value, E> {
                serde_json::Number::from_f64(v)
                    .map(StrictJsonValue::Number)
                    .ok_or_else(|| de::Error::custom("non-finite JSON number"))
            }

            fn visit_str<E: de::Error>(self, v: &str) -> Result<Self::Value, E> {
                Ok(StrictJsonValue::String(v.to_owned()))
            }

            fn visit_string<E>(self, v: String) -> Result<Self::Value, E> {
                Ok(StrictJsonValue::String(v))
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(StrictJsonValue::Null)
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut items = Vec::new();
                while let Some(elem) = seq.next_element()? {
                    items.push(elem);
                }
                Ok(StrictJsonValue::Array(items))
            }

            fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut out = BTreeMap::new();
                while let Some((k, v)) = map.next_entry::<String, StrictJsonValue>()? {
                    if out.insert(k.clone(), v).is_some() {
                        return Err(de::Error::custom(format!("duplicate JSON key `{k}`")));
                    }
                }
                Ok(StrictJsonValue::Object(out))
            }
        }

        deserializer.deserialize_any(StrictVisitor)
    }
}

/// Entrypoint invoked from `crate::cli::main`.
pub fn main(args: ReportUpstreamArgs) -> ExitCode {
    let env_inputs = EnvInputs::from_process();
    match args.command {
        ReportUpstreamCommand::Status(status_args) => {
            let raw = env::var_os(ENV_REPORT_ISSUES_UPSTREAM);
            let out = evaluate_status_os(raw.as_deref());
            print_status(&out, status_args.json);
            ExitCode::SUCCESS
        }
        ReportUpstreamCommand::Check(check_args) => {
            let input = match read_input_source(&check_args.input) {
                Ok(text) => text,
                Err(err) => {
                    emit_check_io_error(check_args.mode, &err, check_args.json);
                    return ExitCode::from(1);
                }
            };
            let out = run_check(
                &input,
                check_args.mode,
                check_args.schema.as_deref(),
                &check_args.workspace,
                &env_inputs,
            );
            print_check(&out, check_args.json);
            if out.ok { ExitCode::SUCCESS } else { ExitCode::from(1) }
        }
        ReportUpstreamCommand::Stage(stage_args) => {
            let input = match read_input_source(&stage_args.input) {
                Ok(text) => text,
                Err(err) => {
                    let signal = stage_args.signal.unwrap_or_else(|| "draft".to_owned());
                    let fp = stage_args.fingerprint.unwrap_or_default();
                    let out = StageOutput {
                        ok: false,
                        staged: false,
                        duplicate: false,
                        draft_path: None,
                        canonical_sha256: String::new(),
                        byte_len: 0,
                        signal_type: signal,
                        fingerprint: fp,
                        cargo_anneal_version: env!("CARGO_PKG_VERSION").to_owned(),
                        first_seen_at: None,
                        findings: Vec::new(),
                        error: Some(err),
                    };
                    print_stage(&out, stage_args.json);
                    return ExitCode::from(1);
                }
            };
            let out = run_stage(
                &input,
                stage_args.mode,
                stage_args.schema.as_deref(),
                &stage_args.workspace,
                stage_args.signal.as_deref(),
                stage_args.fingerprint.as_deref(),
                stage_args.force,
                stage_args.state_dir.as_deref(),
                &env_inputs,
            );
            print_stage(&out, stage_args.json);
            if out.ok { ExitCode::SUCCESS } else { ExitCode::from(1) }
        }
        ReportUpstreamCommand::Handoff(handoff_args) => {
            let out = run_handoff(&handoff_args, &env_inputs);
            print_handoff(&out, handoff_args.json);
            if out.ok { ExitCode::SUCCESS } else { ExitCode::from(1) }
        }
    }
}

/// Evaluate `ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM` without network or disk I/O.
pub fn evaluate_status_os(raw: Option<&OsStr>) -> StatusOutput {
    match raw {
        None => StatusOutput {
            env_var: ENV_REPORT_ISSUES_UPSTREAM,
            mode: ReportMode::Ask,
            source: ModeSource::Unset,
            suggest_setting_env: true,
            warning: None,
        },
        Some(os) => match os.to_str() {
            Some(s) => evaluate_status_str(Some(s)),
            None => StatusOutput {
                env_var: ENV_REPORT_ISSUES_UPSTREAM,
                mode: ReportMode::Never,
                source: ModeSource::InvalidFailClosed,
                suggest_setting_env: false,
                warning: Some(format!(
                    "{ENV_REPORT_ISSUES_UPSTREAM} contains non-UTF-8 bytes; failing closed to \
                     \"never\" (expected one of: never, ask, always)"
                )),
            },
        },
    }
}

/// Evaluate a UTF-8 `ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM` value.
pub fn evaluate_status_str(raw: Option<&str>) -> StatusOutput {
    let Some(val) = raw else {
        return StatusOutput {
            env_var: ENV_REPORT_ISSUES_UPSTREAM,
            mode: ReportMode::Ask,
            source: ModeSource::Unset,
            suggest_setting_env: true,
            warning: None,
        };
    };
    let normalized = val.trim().to_ascii_lowercase();
    match normalized.as_str() {
        "never" => StatusOutput {
            env_var: ENV_REPORT_ISSUES_UPSTREAM,
            mode: ReportMode::Never,
            source: ModeSource::Env,
            suggest_setting_env: false,
            warning: None,
        },
        "ask" => StatusOutput {
            env_var: ENV_REPORT_ISSUES_UPSTREAM,
            mode: ReportMode::Ask,
            source: ModeSource::Env,
            suggest_setting_env: false,
            warning: None,
        },
        "always" => StatusOutput {
            env_var: ENV_REPORT_ISSUES_UPSTREAM,
            mode: ReportMode::Always,
            source: ModeSource::Env,
            suggest_setting_env: false,
            warning: None,
        },
        _ => StatusOutput {
            env_var: ENV_REPORT_ISSUES_UPSTREAM,
            mode: ReportMode::Never,
            source: ModeSource::InvalidFailClosed,
            suggest_setting_env: false,
            warning: Some(format!(
                "unrecognized {ENV_REPORT_ISSUES_UPSTREAM} value \"{}\"; failing closed to \
                 \"never\" (expected one of: never, ask, always)",
                sanitize_inline_string(val)
            )),
        },
    }
}

fn read_input_source(path: &Path) -> Result<String, String> {
    if path == Path::new("-") {
        let mut buf = Vec::new();
        let limit = MAX_REPORT_INPUT_BYTES.saturating_add(1);
        io::stdin()
            .take(limit)
            .read_to_end(&mut buf)
            .map_err(|e| format!("failed to read stdin: {e}"))?;
        if (buf.len() as u64) > MAX_REPORT_INPUT_BYTES {
            return Err(format!("stdin exceeds {MAX_REPORT_INPUT_BYTES}-byte limit"));
        }
        String::from_utf8(buf).map_err(|e| format!("stdin is not valid UTF-8: {e}"))
    } else {
        SafeFs::read_regular_string_capped(path, MAX_REPORT_INPUT_BYTES, "report-upstream")
            .map_err(|e| e.message)
    }
}

fn run_check(
    input: &str,
    mode: CheckMode,
    schema: Option<&str>,
    workspace: &Path,
    env_inputs: &EnvInputs,
) -> CheckOutput {
    let mut findings = Vec::new();
    let canonical_sha256 = sha256_bytes(input.as_bytes());
    let byte_len = input.len();

    scan_litl_obfuscation(input, "body", &mut findings);
    scan_markdown_beacons_and_urls(input, "body", &mut findings);

    match mode {
        CheckMode::ClosedVocab => {
            validate_closed_vocab_json(input, schema, &mut findings);
        }
        CheckMode::Synthetic => {
            let ws_root = match resolve_workspace_dir(workspace) {
                Ok(dir) => Some(dir),
                Err(msg) => {
                    findings.push(CheckFinding { kind: "workspace_invalid", detail: msg });
                    None
                }
            };
            let ws_syms = ws_root
                .as_deref()
                .map(|dir| extract_workspace_identifiers(dir, env_inputs))
                .unwrap_or_else(|| extract_env_identifiers(env_inputs));
            scan_synthetic_leaks(input, "body", &ws_syms, env_inputs, &mut findings);
        }
    }

    CheckOutput { ok: findings.is_empty(), mode, findings, canonical_sha256, byte_len }
}

fn resolve_workspace_dir(workspace: &Path) -> Result<PathBuf, String> {
    let meta = fs::metadata(workspace)
        .map_err(|e| format!("cannot access workspace {}: {e}", workspace.display()))?;
    if meta.is_dir() {
        Ok(workspace.to_path_buf())
    } else if meta.is_file() {
        workspace
            .parent()
            .map(Path::to_path_buf)
            .ok_or_else(|| format!("workspace file has no parent dir: {}", workspace.display()))
    } else {
        Err(format!("workspace must be a directory or manifest file: {}", workspace.display()))
    }
}

fn scan_litl_obfuscation(text: &str, field: &str, findings: &mut Vec<CheckFinding>) {
    if text.as_bytes().contains(&0x1B) {
        findings.push(CheckFinding {
            kind: "litl_ansi_escape",
            detail: format!("{field} contains ESC (0x1B) / ANSI escape sequence"),
        });
    }
    if text.contains('\r') {
        findings.push(CheckFinding {
            kind: "litl_carriage_return",
            detail: format!("{field} contains carriage return (\\r)"),
        });
    }

    let mut dangerous_cps = BTreeSet::new();
    for ch in text.chars() {
        if matches!(ch, '\n' | '\t' | '\r' | '\x1b') {
            continue;
        }
        if is_dangerous_unicode(ch) {
            dangerous_cps.insert(ch as u32);
        }
    }
    for cp in dangerous_cps.into_iter().take(8) {
        findings.push(CheckFinding {
            kind: "litl_dangerous_unicode",
            detail: format!("{field} contains dangerous Unicode/control code point U+{cp:04X}"),
        });
    }

    let mut max_consecutive_newlines = 0usize;
    let mut cur_newlines = 0usize;
    for b in text.bytes() {
        if b == b'\n' {
            cur_newlines += 1;
            max_consecutive_newlines = max_consecutive_newlines.max(cur_newlines);
        } else {
            cur_newlines = 0;
        }
    }
    let mut max_blank_lines = 0usize;
    let mut cur_blank_lines = 0usize;
    for line in text.split('\n') {
        if line.bytes().all(|b| matches!(b, b' ' | b'\t')) {
            cur_blank_lines += 1;
            max_blank_lines = max_blank_lines.max(cur_blank_lines);
        } else {
            cur_blank_lines = 0;
        }
    }
    if max_consecutive_newlines >= 8 || max_blank_lines >= 8 {
        findings.push(CheckFinding {
            kind: "litl_excessive_blank_lines",
            detail: format!(
                "{field} contains excessive blank-line padding (>= 8 consecutive blank lines)"
            ),
        });
    }
}

/// Normalize a Markdown link reference label (trim, collapse ASCII whitespace,
/// lowercase).
fn normalize_md_label(label: &str) -> String {
    let mut out = String::new();
    let mut in_ws = false;
    for ch in label.trim().chars() {
        if ch.is_ascii_whitespace() {
            if !in_ws && !out.is_empty() {
                out.push(' ');
                in_ws = true;
            }
        } else {
            out.push(ch.to_ascii_lowercase());
            in_ws = false;
        }
    }
    out
}

/// Collect `[label]: target` reference-link definitions (lowercased normalized
/// labels) so shortcut reference images (`![label]`) can also be detected.
fn collect_md_ref_defs(text: &str) -> BTreeSet<String> {
    let mut defs = BTreeSet::new();
    for line in text.lines() {
        let trimmed = line.trim_start_matches(' ');
        if line.len().saturating_sub(trimmed.len()) > 3 {
            continue;
        }
        let Some(rest) = trimmed.strip_prefix('[') else {
            continue;
        };
        if rest.starts_with('^') {
            continue;
        }
        if let Some(close) = rest.find("]:") {
            let label = &rest[..close];
            let after = rest[close + 2..].trim_start();
            if !label.is_empty() && !after.is_empty() {
                defs.insert(normalize_md_label(label));
            }
        }
    }
    defs
}

fn scan_markdown_beacons_and_urls(text: &str, field: &str, findings: &mut Vec<CheckFinding>) {
    let ref_defs = collect_md_ref_defs(text);
    let bytes = text.as_bytes();
    let mut inline_img_seen = false;
    let mut ref_img_seen = false;

    let mut i = 0;
    while i + 1 < bytes.len() {
        if bytes[i] == b'!' && bytes[i + 1] == b'[' {
            // Find closing `]` respecting simple backslash escapes.
            let mut j = i + 2;
            let mut close_bracket = None;
            while j < bytes.len() {
                if bytes[j] == b'\\' && j + 1 < bytes.len() {
                    j += 2;
                    continue;
                }
                if bytes[j] == b']' {
                    close_bracket = Some(j);
                    break;
                }
                if bytes[j] == b'\n' {
                    break;
                }
                j += 1;
            }
            if let Some(cb) = close_bracket {
                let alt = &text[i + 2..cb];
                let next = bytes.get(cb + 1).copied();
                if next == Some(b'(') {
                    if !inline_img_seen {
                        findings.push(CheckFinding {
                            kind: "markdown_inline_image",
                            detail: format!(
                                "{field} contains Markdown inline image syntax `![...](...)`"
                            ),
                        });
                        inline_img_seen = true;
                    }
                    i = cb + 2;
                    continue;
                } else if next == Some(b'[') {
                    // Verify there is a closing `]` on the same line.
                    if let Some(rel_end) = text[cb + 2..].find(']')
                        && !text[cb + 2..cb + 2 + rel_end].contains('\n')
                    {
                        if !ref_img_seen {
                            findings.push(CheckFinding {
                                kind: "markdown_ref_image",
                                detail: format!(
                                    "{field} contains Markdown reference-style image syntax \
                                     `![...][...]`"
                                ),
                            });
                            ref_img_seen = true;
                        }
                        i = cb + 2 + rel_end + 1;
                        continue;
                    }
                } else if !alt.is_empty() && ref_defs.contains(&normalize_md_label(alt)) {
                    if !ref_img_seen {
                        findings.push(CheckFinding {
                            kind: "markdown_ref_image",
                            detail: format!(
                                "{field} contains shortcut reference-style Markdown image \
                                 `![...]` matching a link definition"
                            ),
                        });
                        ref_img_seen = true;
                    }
                    i = cb + 1;
                    continue;
                }
            }
        }
        i += 1;
    }

    // HTML auto-fetch tags (`<img`, `<iframe`, `<script`, ...).
    let mut html_seen = BTreeSet::new();
    let mut pos = 0;
    while pos < bytes.len() {
        if bytes[pos] == b'<' {
            let mut k = pos + 1;
            while k < bytes.len() && bytes[k].is_ascii_whitespace() {
                k += 1;
            }
            let tag_start = k;
            while k < bytes.len() && bytes[k].is_ascii_alphabetic() {
                k += 1;
            }
            if k > tag_start {
                let tag = text[tag_start..k].to_ascii_lowercase();
                let boundary_ok = bytes
                    .get(k)
                    .is_some_and(|b| b.is_ascii_whitespace() || matches!(b, b'/' | b'>'));
                if boundary_ok
                    && HTML_AUTOFETCH_TAGS.contains(&tag.as_str())
                    && html_seen.insert(tag.clone())
                {
                    findings.push(CheckFinding {
                        kind: "html_autofetch_tag",
                        detail: format!("{field} contains disallowed HTML `<{tag}` tag"),
                    });
                }
            }
        }
        pos += 1;
    }

    // Scan all `http://` and `https://` URLs and enforce exact host allowlist.
    // Match on raw UTF-8 bytes so multi-byte characters never cause
    // mid-codepoint slicing.
    let mut disallowed_hosts = BTreeSet::new();
    let mut p = 0;
    while p < bytes.len() {
        let rem = &bytes[p..];
        let scheme_len = if rem.len() >= 8 && rem[..8].eq_ignore_ascii_case(b"https://") {
            Some(8)
        } else if rem.len() >= 7 && rem[..7].eq_ignore_ascii_case(b"http://") {
            Some(7)
        } else {
            None
        };
        if let Some(slen) = scheme_len {
            let auth_start = p + slen;
            let mut end = auth_start;
            while end < bytes.len()
                && !bytes[end].is_ascii_whitespace()
                && !matches!(bytes[end], b')' | b'>' | b'"' | b'\'' | b'`' | b']' | b'{' | b'}')
            {
                end += 1;
            }
            let raw_url_tail = text[auth_start..end].trim_end_matches(['.', ',', ';', ':']);
            let authority = raw_url_tail.split(['/', '?', '#']).next().unwrap_or("");
            let host_err = validate_url_authority(authority);
            if let Err(reason) = host_err
                && disallowed_hosts.insert(reason.clone())
            {
                findings.push(CheckFinding {
                    kind: "url_disallowed_host",
                    detail: format!("{field} contains URL with disallowed host ({reason})"),
                });
            }
            p = end;
            continue;
        }
        p += 1;
    }
}

fn validate_url_authority(authority: &str) -> Result<(), String> {
    if authority.is_empty() {
        return Err("empty host".to_owned());
    }
    if authority.contains('@') {
        return Err("userinfo in URL authority is forbidden".to_owned());
    }
    let host_raw = if authority.starts_with('[') {
        authority
    } else {
        authority.split(':').next().unwrap_or("")
    };
    let host = host_raw.to_ascii_lowercase();
    if ALLOWED_URL_HOSTS.contains(&host.as_str()) {
        Ok(())
    } else {
        Err(sanitize_inline_string(&host))
    }
}

fn validate_closed_vocab_json(input: &str, schema: Option<&str>, findings: &mut Vec<CheckFinding>) {
    if let Some(schema_id) = schema
        && !is_closed_slug(schema_id)
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_schema",
            detail: format!(
                "--schema must be a closed identifier (`[a-z][a-z0-9_.-]{{1,63}}`), got \"{}\"",
                sanitize_inline_string(schema_id)
            ),
        });
    }

    let parsed: StrictJsonValue = match serde_json::from_str(input) {
        Ok(v) => v,
        Err(err) => {
            findings.push(CheckFinding {
                kind: "closed_vocab_invalid_json",
                detail: format!("closed-vocab payload must be strict JSON: {err}"),
            });
            return;
        }
    };

    let StrictJsonValue::Object(root) = &parsed else {
        findings.push(CheckFinding {
            kind: "closed_vocab_non_object_root",
            detail: "closed-vocab JSON root must be a non-empty object".to_owned(),
        });
        return;
    };
    if root.is_empty() {
        findings.push(CheckFinding {
            kind: "closed_vocab_empty_object",
            detail: "closed-vocab JSON root object must not be empty".to_owned(),
        });
        return;
    }

    if let Some(expected_schema) = schema {
        for key in ["schema", "schema_id"] {
            if let Some(val) = root.get(key) {
                match val {
                    StrictJsonValue::String(actual) if actual == expected_schema => {}
                    _ => findings.push(CheckFinding {
                        kind: "closed_vocab_schema_mismatch",
                        detail: format!(
                            "JSON field `{key}` does not match --schema `{expected_schema}`"
                        ),
                    }),
                }
            }
        }
    }

    match schema {
        Some("anneal-perf-sidecar-v1") => {
            validate_schema_perf_sidecar_v1(root, findings);
        }
        Some("anneal-discoverability-v1") => {
            validate_schema_discoverability_v1(root, findings);
        }
        Some("anneal-mir-refusal-v1") => {
            validate_schema_mir_refusal_v1(root, findings);
        }
        _ => {
            let mut total_keys = 0usize;
            validate_closed_vocab_value(&parsed, "$", 0, &mut total_keys, findings);
        }
    }
}

fn is_valid_anneal_module_path(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("Anneal.") else {
        return false;
    };
    !rest.is_empty()
        && s.len() <= 128
        && rest.split('.').all(|seg| {
            let bytes = seg.as_bytes();
            !bytes.is_empty()
                && bytes[0].is_ascii_alphabetic()
                && bytes.iter().all(|b| b.is_ascii_alphanumeric() || *b == b'_')
        })
}

fn check_allowed_schema_keys(
    obj: &BTreeMap<String, StrictJsonValue>,
    path: &str,
    allowed: &[&str],
    findings: &mut Vec<CheckFinding>,
) {
    for key in obj.keys() {
        if !allowed.contains(&key.as_str()) {
            findings.push(CheckFinding {
                kind: "closed_vocab_unknown_schema_key",
                detail: format!(
                    "unknown key `{}` at {path} for registered closed-vocab schema",
                    sanitize_inline_string(key)
                ),
            });
        }
    }
}

fn check_common_schema_envelope(
    root: &BTreeMap<String, StrictJsonValue>,
    expected_schema: &str,
    findings: &mut Vec<CheckFinding>,
) {
    if root.get("schema").and_then(StrictJsonValue::as_str) != Some(expected_schema) {
        findings.push(CheckFinding {
            kind: "closed_vocab_schema_mismatch",
            detail: format!("`$.schema` must equal `{expected_schema}`"),
        });
    }
    if !root.get("cargo_anneal_version").and_then(StrictJsonValue::as_str).is_some_and(is_semver) {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.cargo_anneal_version` must be a valid SemVer string".to_owned(),
        });
    }
    if !root.get("target_triple").and_then(StrictJsonValue::as_str).is_some_and(is_closed_slug) {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.target_triple` must be a closed target slug".to_owned(),
        });
    }
    if !matches!(root.get("mir_profile_version").and_then(StrictJsonValue::as_u64), Some(1 | 2)) {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.mir_profile_version` must be integer 1 or 2".to_owned(),
        });
    }
}

fn validate_schema_perf_sidecar_v1(
    root: &BTreeMap<String, StrictJsonValue>,
    findings: &mut Vec<CheckFinding>,
) {
    const ALLOWED_ROOT: &[&str] = &[
        "schema",
        "cargo_anneal_version",
        "target_triple",
        "mir_profile_version",
        "signal_type",
        "status",
        "phase",
        "reason",
        "taint_reasons",
        "elaboration_sandbox",
        "hint_present",
        "timing",
        "workload_shape",
    ];
    const ALLOWED_SIGNALS: &[&str] =
        &["cli_unmapped_diagnostic", "pipeline_cache_or_capture_perf", "lean_proof_perf_cliff"];
    const ALLOWED_STATUS: &[&str] = &[
        "selected_unit_verified",
        "crate_verified",
        "tainted_selected_unit_verified",
        "tainted_crate_verified",
        "proof_failed",
        "unsupported",
        "compiler_failed",
        "tool_failed",
    ];
    const ALLOWED_REASONS: &[&str] = &["heartbeat_limit_exceeded", "recursion_depth_exceeded"];
    const ALLOWED_SANDBOXES: &[&str] = &["linux_bwrap", "linux_landlock_seccomp", "none"];
    const ALLOWED_TIMING_KEYS: &[&str] = &[
        "capture_ms",
        "proof_and_audit_ms",
        "total_ms",
        "subprocess_count",
        "phases_ms",
        "cache_hits",
    ];
    const ALLOWED_PHASE_MS_KEYS: &[&str] = &[
        "capture",
        "headers",
        "spec_preflight",
        "elaborate",
        "export",
        "audit",
        "sysroot_consts",
        "init_primitives",
        "target_consts",
        "export_proof",
        "export_expected",
        "sysroot_pins",
        "rust_compare",
        "nanoda",
        "con_ron",
        "paranoid_quorum",
        "ndjson_total",
    ];
    const ALLOWED_WORKLOAD_KEYS: &[&str] =
        &["bb_count", "stmt_count", "shard_count", "proof_loc", "rust_loc", "exit_code"];

    check_allowed_schema_keys(root, "$", ALLOWED_ROOT, findings);
    check_common_schema_envelope(root, "anneal-perf-sidecar-v1", findings);

    if !root
        .get("signal_type")
        .and_then(StrictJsonValue::as_str)
        .is_some_and(|s| ALLOWED_SIGNALS.contains(&s))
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.signal_type` is not an allowed anneal-perf-sidecar-v1 signal".to_owned(),
        });
    }
    if !root
        .get("status")
        .and_then(StrictJsonValue::as_str)
        .is_some_and(|s| ALLOWED_STATUS.contains(&s))
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.status` is not an allowed Receipt v3 status enum".to_owned(),
        });
    }
    if let Some(phase) = root.get("phase")
        && !phase.as_str().is_some_and(is_closed_slug)
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.phase` must be a closed lowercase slug".to_owned(),
        });
    }
    if let Some(reason) = root.get("reason")
        && !matches!(reason, StrictJsonValue::Null)
        && !reason.as_str().is_some_and(|r| ALLOWED_REASONS.contains(&r))
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.reason` must be null or an allowed resource-limit enum".to_owned(),
        });
    }
    if let Some(hp) = root.get("hint_present")
        && hp.as_bool().is_none()
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.hint_present` must be a boolean".to_owned(),
        });
    }
    if let Some(sb) = root.get("elaboration_sandbox")
        && !sb.as_str().is_some_and(|s| ALLOWED_SANDBOXES.contains(&s))
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.elaboration_sandbox` must be an allowed sandbox enum".to_owned(),
        });
    }
    if let Some(tr) = root.get("taint_reasons") {
        let valid = tr.as_array().is_some_and(|arr| {
            arr.len() <= 16 && arr.iter().all(|v| v.as_str().is_some_and(is_closed_slug))
        });
        if !valid {
            findings.push(CheckFinding {
                kind: "closed_vocab_invalid_field",
                detail: "`$.taint_reasons` must be an array of closed taint slugs".to_owned(),
            });
        }
    }
    if let Some(timing) = root.get("timing") {
        let Some(tmap) = timing.as_object() else {
            findings.push(CheckFinding {
                kind: "closed_vocab_invalid_field",
                detail: "`$.timing` must be a JSON object".to_owned(),
            });
            return;
        };
        check_allowed_schema_keys(tmap, "$.timing", ALLOWED_TIMING_KEYS, findings);
        for ukey in ["capture_ms", "proof_and_audit_ms", "total_ms", "subprocess_count"] {
            if let Some(v) = tmap.get(ukey)
                && v.as_u64().is_none()
            {
                findings.push(CheckFinding {
                    kind: "closed_vocab_invalid_field",
                    detail: format!("`$.timing.{ukey}` must be a non-negative integer"),
                });
            }
        }
        if let Some(phases) = tmap.get("phases_ms") {
            if let Some(pmap) = phases.as_object() {
                check_allowed_schema_keys(
                    pmap,
                    "$.timing.phases_ms",
                    ALLOWED_PHASE_MS_KEYS,
                    findings,
                );
                for (pk, pv) in pmap {
                    if pv.as_u64().is_none() {
                        findings.push(CheckFinding {
                            kind: "closed_vocab_invalid_field",
                            detail: format!(
                                "`$.timing.phases_ms.{pk}` must be a non-negative integer"
                            ),
                        });
                    }
                }
            } else {
                findings.push(CheckFinding {
                    kind: "closed_vocab_invalid_field",
                    detail: "`$.timing.phases_ms` must be a JSON object".to_owned(),
                });
            }
        }
        if let Some(ch) = tmap.get("cache_hits") {
            if let Some(cmap) = ch.as_object() {
                check_allowed_schema_keys(
                    cmap,
                    "$.timing.cache_hits",
                    &["sysroot_consts", "init_primitives"],
                    findings,
                );
                for (ck, cv) in cmap {
                    if cv.as_bool().is_none() {
                        findings.push(CheckFinding {
                            kind: "closed_vocab_invalid_field",
                            detail: format!("`$.timing.cache_hits.{ck}` must be a boolean"),
                        });
                    }
                }
            } else {
                findings.push(CheckFinding {
                    kind: "closed_vocab_invalid_field",
                    detail: "`$.timing.cache_hits` must be a JSON object".to_owned(),
                });
            }
        }
    }
    if let Some(ws) = root.get("workload_shape") {
        if let Some(wmap) = ws.as_object() {
            check_allowed_schema_keys(wmap, "$.workload_shape", ALLOWED_WORKLOAD_KEYS, findings);
            for (wk, wv) in wmap {
                let ok_num =
                    if wk == "exit_code" { wv.as_i64().is_some() } else { wv.as_u64().is_some() };
                if !ok_num {
                    findings.push(CheckFinding {
                        kind: "closed_vocab_invalid_field",
                        detail: format!("`$.workload_shape.{wk}` must be an integer"),
                    });
                }
            }
        } else {
            findings.push(CheckFinding {
                kind: "closed_vocab_invalid_field",
                detail: "`$.workload_shape` must be a JSON object".to_owned(),
            });
        }
    }
}

fn validate_schema_discoverability_v1(
    root: &BTreeMap<String, StrictJsonValue>,
    findings: &mut Vec<CheckFinding>,
) {
    const ALLOWED_ROOT: &[&str] = &[
        "schema",
        "cargo_anneal_version",
        "target_triple",
        "mir_profile_version",
        "signal_type",
        "gap_kind",
        "anneal_module",
        "skill_consulted",
        "wasted_turns_bucket",
        "manual_loc_bucket",
    ];
    check_allowed_schema_keys(root, "$", ALLOWED_ROOT, findings);
    check_common_schema_envelope(root, "anneal-discoverability-v1", findings);

    if root.get("signal_type").and_then(StrictJsonValue::as_str)
        != Some("theory_discoverability_or_bundle_gap")
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.signal_type` must be `theory_discoverability_or_bundle_gap`".to_owned(),
        });
    }
    if !matches!(
        root.get("gap_kind").and_then(StrictJsonValue::as_str),
        Some("bundled_hard_to_discover" | "repo_unbundled")
    ) {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.gap_kind` must be `bundled_hard_to_discover` or `repo_unbundled`"
                .to_owned(),
        });
    }
    if !root
        .get("anneal_module")
        .and_then(StrictJsonValue::as_str)
        .is_some_and(is_valid_anneal_module_path)
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.anneal_module` must match `^Anneal(\\.[A-Za-z0-9_]+)+$`".to_owned(),
        });
    }
    if !matches!(
        root.get("skill_consulted").and_then(StrictJsonValue::as_str),
        Some("cargo-anneal" | "proof-scaling" | "spec-authoring")
    ) {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.skill_consulted` must be an allowed user skill slug".to_owned(),
        });
    }
    if !matches!(
        root.get("wasted_turns_bucket").and_then(StrictJsonValue::as_str),
        Some("3-5" | "6-10" | "11+")
    ) {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.wasted_turns_bucket` must be `3-5`, `6-10`, or `11+`".to_owned(),
        });
    }
    if let Some(loc) = root.get("manual_loc_bucket")
        && !matches!(loc.as_str(), Some("10-29" | "30-99" | "100+"))
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.manual_loc_bucket` must be `10-29`, `30-99`, or `100+`".to_owned(),
        });
    }
}

fn validate_schema_mir_refusal_v1(
    root: &BTreeMap<String, StrictJsonValue>,
    findings: &mut Vec<CheckFinding>,
) {
    const ALLOWED_ROOT: &[&str] = &[
        "schema",
        "cargo_anneal_version",
        "target_triple",
        "mir_profile_version",
        "signal_type",
        "status",
        "phase",
        "refusal_category",
        "hint_present",
        "occurrence_count",
        "workaround_available",
        "workaround_cost_turns",
    ];
    check_allowed_schema_keys(root, "$", ALLOWED_ROOT, findings);
    check_common_schema_envelope(root, "anneal-mir-refusal-v1", findings);

    if root.get("signal_type").and_then(StrictJsonValue::as_str) != Some("mir_coverage_refusal") {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.signal_type` must be `mir_coverage_refusal`".to_owned(),
        });
    }
    if root.get("status").and_then(StrictJsonValue::as_str) != Some("unsupported") {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.status` must be `unsupported`".to_owned(),
        });
    }
    if !root.get("phase").and_then(StrictJsonValue::as_str).is_some_and(is_closed_slug) {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.phase` must be a closed lowercase slug".to_owned(),
        });
    }
    if !root
        .get("refusal_category")
        .and_then(StrictJsonValue::as_str)
        .is_some_and(|s| is_closed_slug(s) || is_taxonomy_code(s))
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.refusal_category` must be a closed slug or taxonomy code".to_owned(),
        });
    }
    if root.get("hint_present").and_then(StrictJsonValue::as_bool).is_none() {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.hint_present` must be a boolean".to_owned(),
        });
    }
    if let Some(cnt) = root.get("occurrence_count")
        && !cnt.as_u64().is_some_and(|n| (1..=100_000).contains(&n))
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.occurrence_count` must be an integer in 1..=100000".to_owned(),
        });
    }
    if let Some(wa) = root.get("workaround_available")
        && wa.as_bool().is_none()
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.workaround_available` must be a boolean".to_owned(),
        });
    }
    if let Some(wt) = root.get("workaround_cost_turns")
        && !matches!(wt.as_str(), Some("none" | "1-2" | "3-5" | "6+"))
    {
        findings.push(CheckFinding {
            kind: "closed_vocab_invalid_field",
            detail: "`$.workaround_cost_turns` must be `none`, `1-2`, `3-5`, or `6+`".to_owned(),
        });
    }
}

fn validate_closed_vocab_value(
    val: &StrictJsonValue,
    path: &str,
    depth: usize,
    total_keys: &mut usize,
    findings: &mut Vec<CheckFinding>,
) {
    if depth > MAX_CLOSED_VOCAB_DEPTH {
        findings.push(CheckFinding {
            kind: "closed_vocab_max_depth",
            detail: format!("{path} exceeds maximum nesting depth ({MAX_CLOSED_VOCAB_DEPTH})"),
        });
        return;
    }
    match val {
        StrictJsonValue::Null | StrictJsonValue::Bool(_) | StrictJsonValue::Number(_) => {}
        StrictJsonValue::String(s) => {
            if !is_allowed_closed_vocab_scalar(s) {
                findings.push(CheckFinding {
                    kind: "closed_vocab_free_text_value",
                    detail: format!(
                        "{path} violates closed-vocabulary scalar grammar (free text is \
                         forbidden)"
                    ),
                });
            }
        }
        StrictJsonValue::Array(items) => {
            if items.len() > MAX_CLOSED_VOCAB_KEYS {
                findings.push(CheckFinding {
                    kind: "closed_vocab_array_too_large",
                    detail: format!(
                        "{path} exceeds maximum array length ({MAX_CLOSED_VOCAB_KEYS})"
                    ),
                });
                return;
            }
            for (idx, item) in items.iter().enumerate() {
                let child_path = format!("{path}[{idx}]");
                validate_closed_vocab_value(item, &child_path, depth + 1, total_keys, findings);
            }
        }
        StrictJsonValue::Object(map) => {
            for (key, child) in map {
                *total_keys += 1;
                if *total_keys > MAX_CLOSED_VOCAB_KEYS {
                    findings.push(CheckFinding {
                        kind: "closed_vocab_too_many_keys",
                        detail: format!(
                            "JSON object exceeds maximum total key count ({MAX_CLOSED_VOCAB_KEYS})"
                        ),
                    });
                    return;
                }
                if !is_allowed_closed_vocab_key(key) {
                    findings.push(CheckFinding {
                        kind: "closed_vocab_invalid_key",
                        detail: format!(
                            "key `{}` at {path} is not a closed lowercase identifier",
                            sanitize_inline_string(key)
                        ),
                    });
                } else if DISALLOWED_CLOSED_VOCAB_KEYS.contains(&key.as_str()) {
                    findings.push(CheckFinding {
                        kind: "closed_vocab_disallowed_key",
                        detail: format!("key `{key}` at {path} is disallowed in closed-vocab mode"),
                    });
                }
                let child_path = format!("{path}.{key}");
                validate_closed_vocab_value(child, &child_path, depth + 1, total_keys, findings);
            }
        }
    }
}

fn is_allowed_closed_vocab_key(key: &str) -> bool {
    let bytes = key.as_bytes();
    !bytes.is_empty()
        && bytes.len() <= 48
        && bytes[0].is_ascii_lowercase()
        && bytes
            .iter()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'_' | b'-'))
}

fn is_closed_slug(s: &str) -> bool {
    let bytes = s.as_bytes();
    bytes.len() >= 2
        && bytes.len() <= MAX_CLOSED_VOCAB_STRING_LEN
        && bytes[0].is_ascii_lowercase()
        && bytes.iter().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'_' | b'-' | b'.')
        })
}

fn is_taxonomy_code(s: &str) -> bool {
    let bytes = s.as_bytes();
    bytes.len() >= 2
        && bytes.len() <= 32
        && bytes[0].is_ascii_uppercase()
        && bytes
            .iter()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || matches!(b, b'_' | b'-'))
}

fn is_semver(s: &str) -> bool {
    if s.is_empty() || s.len() > MAX_CLOSED_VOCAB_STRING_LEN {
        return false;
    }
    let body = s.strip_prefix('v').unwrap_or(s);
    let (core_and_pre, build) = match body.split_once('+') {
        Some((l, r)) => (l, Some(r)),
        None => (body, None),
    };
    let (core, pre) = match core_and_pre.split_once('-') {
        Some((l, r)) => (l, Some(r)),
        None => (core_and_pre, None),
    };
    let parts: Vec<&str> = core.split('.').collect();
    if parts.len() != 3
        || !parts.iter().all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
    {
        return false;
    }
    let valid_ext = |ext: &str| {
        !ext.is_empty()
            && ext.split('.').all(|seg| {
                !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
            })
    };
    pre.is_none_or(valid_ext) && build.is_none_or(valid_ext)
}

fn is_allowed_closed_vocab_scalar(s: &str) -> bool {
    if s.is_empty() || s.len() > MAX_CLOSED_VOCAB_STRING_LEN || !s.is_ascii() {
        return false;
    }
    // Single-letter enum (e.g. "a") or closed slug, taxonomy code, or SemVer.
    (s.len() == 1 && s.as_bytes()[0].is_ascii_lowercase())
        || is_closed_slug(s)
        || is_taxonomy_code(s)
        || is_semver(s)
}

/// Extracted workspace-specific sensitive identifiers.
#[derive(Default)]
struct WorkspaceIdentifiers {
    /// Exact-case code identifiers (`len >= 4`) from `Cargo.toml`,
    /// `src/**/*.rs`, and `**/*.lean`.
    code_symbols: BTreeSet<String>,
    /// Case-insensitive identity/remote tokens (`USER`, `LOGNAME`, hostname,
    /// and git remote tokens).
    identity_tokens_lower: BTreeSet<String>,
}

fn is_stopword(ident: &str) -> bool {
    STDLIB_AND_SYNTHETIC_STOPWORDS.contains(&ident)
}

fn extract_env_identifiers(env_inputs: &EnvInputs) -> WorkspaceIdentifiers {
    let mut out = WorkspaceIdentifiers::default();
    let mut add_identity = |raw: &str| {
        let lower = raw.trim().to_ascii_lowercase();
        if lower.len() >= 4
            && !matches!(
                lower.as_str(),
                "root"
                    | "user"
                    | "home"
                    | "users"
                    | "localhost"
                    | "runner"
                    | "github"
                    | "google"
                    | "anneal"
            )
            && !is_stopword(&lower)
        {
            out.identity_tokens_lower.insert(lower);
        }
    };
    if let Some(u) = &env_inputs.user {
        add_identity(u);
    }
    if let Some(u) = &env_inputs.logname {
        add_identity(u);
    }
    if let Some(home) = &env_inputs.home
        && let Some(base) = Path::new(home).file_name().and_then(|s| s.to_str())
    {
        add_identity(base);
    }
    if let Some(host) = &env_inputs.hostname {
        add_identity(host);
        if let Some(first) = host.split('.').next() {
            add_identity(first);
        }
    }
    out
}

fn extract_workspace_identifiers(
    workspace_dir: &Path,
    env_inputs: &EnvInputs,
) -> WorkspaceIdentifiers {
    let mut out = extract_env_identifiers(env_inputs);

    // 1. Git remote URLs (read directly from `.git/config`, zero subprocesses).
    extract_git_remote_tokens(workspace_dir, &mut out.identity_tokens_lower);

    // 2. Walk `Cargo.toml`, `src/**/*.rs`, and `**/*.lean`.
    let mut scanned_files = 0usize;
    let walker = WalkDir::new(workspace_dir).follow_links(false).into_iter().filter_entry(|e| {
        if e.depth() == 0 {
            return true;
        }
        if e.file_type().is_dir() {
            let name = e.file_name().to_string_lossy();
            return !WORKSPACE_SKIP_DIRS.contains(&name.as_ref());
        }
        true
    });

    for entry in walker.flatten() {
        if scanned_files >= MAX_WORKSPACE_FILES_SCANNED {
            break;
        }
        if !entry.file_type().is_file() {
            continue;
        }
        let path = entry.path();
        let file_name = entry.file_name().to_string_lossy();
        let is_cargo_toml = file_name == "Cargo.toml";
        let is_lean = path.extension().is_some_and(|ext| ext == "lean");
        let is_src_rs = path.extension().is_some_and(|ext| ext == "rs")
            && path.strip_prefix(workspace_dir).ok().is_some_and(|rel| {
                rel.components().any(|c| c == Component::Normal(OsStr::new("src")))
            });

        if !(is_cargo_toml || is_lean || is_src_rs) {
            continue;
        }
        scanned_files += 1;
        let Ok(contents) =
            SafeFs::read_regular_string_capped(path, MAX_WORKSPACE_FILE_BYTES, "report-upstream")
        else {
            continue;
        };

        if is_cargo_toml {
            extract_cargo_toml_identifiers(&contents, &mut out.code_symbols);
        } else {
            extract_source_identifiers(&contents, &mut out.code_symbols);
        }
    }

    out
}

fn extract_git_remote_tokens(workspace_dir: &Path, tokens: &mut BTreeSet<String>) {
    let dot_git = workspace_dir.join(".git");
    let config_path = if dot_git.is_dir() {
        Some(dot_git.join("config"))
    } else if dot_git.is_file() {
        // Worktree `.git` file contains `gitdir: <path>`.
        SafeFs::read_regular_string_capped(&dot_git, 4096, "report-upstream").ok().and_then(|s| {
            let raw = s.trim().strip_prefix("gitdir:")?.trim();
            let gitdir = if Path::new(raw).is_absolute() {
                PathBuf::from(raw)
            } else {
                workspace_dir.join(raw)
            };
            let direct = gitdir.join("config");
            if direct.is_file() {
                return Some(direct);
            }
            // Linked worktrees point `commondir` to the main `.git` dir.
            let common = fs::read_to_string(gitdir.join("commondir")).ok()?;
            let cdir = common.trim();
            let cpath =
                if Path::new(cdir).is_absolute() { PathBuf::from(cdir) } else { gitdir.join(cdir) };
            Some(cpath.join("config"))
        })
    } else {
        None
    };

    let Some(cfg_path) = config_path else {
        return;
    };
    let Ok(cfg) = SafeFs::read_regular_string_capped(&cfg_path, 65_536, "report-upstream") else {
        return;
    };

    let mut in_remote = false;
    for raw_line in cfg.lines() {
        let line = raw_line.trim();
        if line.starts_with('[') && line.ends_with(']') {
            in_remote = line.to_ascii_lowercase().starts_with("[remote ");
            continue;
        }
        if !in_remote {
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        if !k.trim().eq_ignore_ascii_case("url") {
            continue;
        }
        let url = v.trim().trim_end_matches(".git");
        for part in url.split(['/', ':', '@', '?', '#']) {
            let lower = part.trim().to_ascii_lowercase();
            if lower.len() < 4
                || matches!(
                    lower.as_str(),
                    "http"
                        | "https"
                        | "ssh"
                        | "git"
                        | "github.com"
                        | "github"
                        | "google"
                        | "anneal"
                        | "origin"
                        | "upstream"
                        | "main"
                        | "master"
                        | "refs"
                        | "heads"
                )
            {
                continue;
            }
            tokens.insert(lower.clone());
            if lower.contains('-') {
                tokens.insert(lower.replace('-', "_"));
            }
        }
    }
}

fn extract_cargo_toml_identifiers(contents: &str, out: &mut BTreeSet<String>) {
    let mut section = String::new();
    for raw_line in contents.lines() {
        let line = raw_line.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line.trim_matches(['[', ']']).trim().to_ascii_lowercase();
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let key = k.trim();
        if key == "name"
            && matches!(section.as_str(), "package" | "lib" | "bin")
            && let Some(val) = extract_quoted_toml_str(v.trim())
        {
            insert_crate_name(val, out);
        } else if section.ends_with("dependencies") {
            insert_crate_name(key.trim_matches('"'), out);
        }
    }
}

fn extract_quoted_toml_str(v: &str) -> Option<&str> {
    if let Some(rest) = v.strip_prefix('"') {
        rest.split('"').next()
    } else if let Some(rest) = v.strip_prefix('\'') {
        rest.split('\'').next()
    } else {
        None
    }
}

fn insert_crate_name(name: &str, out: &mut BTreeSet<String>) {
    let trimmed = name.trim();
    if trimmed.len() >= 4 && !is_stopword(trimmed) {
        out.insert(trimmed.to_owned());
        if trimmed.contains('-') {
            let underscored = trimmed.replace('-', "_");
            if !is_stopword(&underscored) {
                out.insert(underscored);
            }
        }
    }
}

fn extract_source_identifiers(contents: &str, out: &mut BTreeSet<String>) {
    let bytes = contents.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let ident = &contents[start..i];
            if ident.len() >= 4 && !is_stopword(ident) {
                out.insert(ident.to_owned());
            }
        } else {
            i += 1;
        }
    }
}

fn scan_synthetic_leaks(
    text: &str,
    field: &str,
    ws: &WorkspaceIdentifiers,
    env_inputs: &EnvInputs,
    findings: &mut Vec<CheckFinding>,
) {
    // 1. Workspace & identity symbol overlap.
    let mut matched_symbols = BTreeSet::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'-'))
            {
                i += 1;
            }
            let tok = &text[start..i];
            if tok.len() >= 4 {
                if ws.code_symbols.contains(tok) {
                    matched_symbols.insert(tok.to_owned());
                } else {
                    let lower = tok.to_ascii_lowercase();
                    if ws.identity_tokens_lower.contains(&lower) {
                        matched_symbols.insert(tok.to_owned());
                    }
                }
            }
            // Also check sub-tokens split on `-` so `acme_pkg` inside
            // `foo-acme_pkg` matches.
            if tok.contains('-') {
                for sub in tok.split('-') {
                    if sub.len() >= 4
                        && (ws.code_symbols.contains(sub)
                            || ws.identity_tokens_lower.contains(&sub.to_ascii_lowercase()))
                    {
                        matched_symbols.insert(sub.to_owned());
                    }
                }
            }
        } else {
            i += 1;
        }
    }
    for sym in matched_symbols.into_iter().take(12) {
        findings.push(CheckFinding {
            kind: "leak_workspace_identifier",
            detail: format!("{field} contains workspace/environment identifier `{sym}`"),
        });
    }

    // 2. Absolute filesystem paths (`/home/`, `/Users/`, `/root/`, `C:\`,
    //    `$HOME`).
    scan_absolute_paths(text, field, env_inputs, findings);

    // 3. Email addresses.
    scan_emails(text, field, findings);

    // 4. Internal / corporate hosts (`.corp`, `.internal`, `.local`, `.lan`).
    scan_internal_hosts(text, field, findings);

    // 5. IEEE CRC-32-validated GitHub classic PATs
    //    (`ghp_`/`gho_`/`ghu_`/`ghs_`/`ghr_`).
    scan_github_pats(text, field, findings);
}

fn has_root_path_prefix(text: &str, prefix: &str) -> bool {
    let bytes = text.as_bytes();
    let mut start = 0;
    while let Some(rel) = text[start..].find(prefix) {
        let pos = start + rel;
        start = pos + prefix.len();
        // Reject matches embedded inside URL/path segments while catching
        // standalone paths (`/home/...`, `"/home/..."`, `=/home/...`,
        // `file:///home/...`).
        let boundary_ok = pos == 0
            || !(bytes[pos - 1].is_ascii_alphanumeric()
                || matches!(bytes[pos - 1], b'.' | b'_' | b'-'));
        if boundary_ok {
            return true;
        }
    }
    false
}

fn scan_absolute_paths(
    text: &str,
    field: &str,
    env_inputs: &EnvInputs,
    findings: &mut Vec<CheckFinding>,
) {
    let mut seen = BTreeSet::new();
    for prefix in ["/home/", "/Users/", "/root/"] {
        if has_root_path_prefix(text, prefix) && seen.insert(prefix.to_owned()) {
            findings.push(CheckFinding {
                kind: "leak_absolute_path",
                detail: format!("{field} contains absolute filesystem path prefix `{prefix}`"),
            });
        }
    }
    if let Some(home) = &env_inputs.home
        && home.len() >= 4
        && text.contains(home.as_str())
        && seen.insert("$HOME".to_owned())
    {
        findings.push(CheckFinding {
            kind: "leak_absolute_path",
            detail: format!("{field} contains local $HOME path"),
        });
    }
    let bytes = text.as_bytes();
    for i in 0..bytes.len().saturating_sub(2) {
        if bytes[i].is_ascii_alphabetic()
            && bytes[i + 1] == b':'
            && bytes[i + 2] == b'\\'
            && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric())
            && seen.insert("windows_drive".to_owned())
        {
            findings.push(CheckFinding {
                kind: "leak_absolute_path",
                detail: format!("{field} contains Windows drive path (`{}:\\`)", bytes[i] as char),
            });
        }
    }
}

fn is_email_local_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'%' | b'+' | b'-')
}

fn is_domain_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-')
}

fn scan_emails(text: &str, field: &str, findings: &mut Vec<CheckFinding>) {
    let bytes = text.as_bytes();
    let mut found = false;
    for (idx, &b) in bytes.iter().enumerate() {
        if b != b'@' || idx == 0 || idx + 3 >= bytes.len() {
            continue;
        }
        let mut l = idx;
        while l > 0 && is_email_local_byte(bytes[l - 1]) {
            l -= 1;
        }
        if l == idx {
            continue;
        }
        let mut r = idx + 1;
        while r < bytes.len() && is_domain_byte(bytes[r]) {
            r += 1;
        }
        let domain = text[idx + 1..r].trim_end_matches('.');
        let labels: Vec<&str> = domain.split('.').collect();
        if labels.len() >= 2
            && labels.iter().all(|lbl| {
                !lbl.is_empty()
                    && !lbl.starts_with('-')
                    && !lbl.ends_with('-')
                    && lbl.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'-')
            })
            && labels
                .last()
                .is_some_and(|tld| tld.len() >= 2 && tld.bytes().all(|c| c.is_ascii_alphabetic()))
        {
            found = true;
            break;
        }
    }
    if found {
        findings.push(CheckFinding {
            kind: "leak_email_address",
            detail: format!("{field} contains an email address"),
        });
    }
}

fn scan_internal_hosts(text: &str, field: &str, findings: &mut Vec<CheckFinding>) {
    let bytes = text.as_bytes();
    let mut matched = BTreeSet::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphanumeric() {
            let start = i;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'-' | b'.'))
            {
                i += 1;
            }
            let cand = text[start..i].trim_matches('.');
            // Require trailing word boundary (don't match `foo.local_var`).
            let trailing_word = i < bytes.len() && bytes[i] == b'_';
            let leading_word = start > 0 && bytes[start - 1] == b'_';
            if !trailing_word && !leading_word && cand.contains('.') {
                let labels: Vec<String> = cand.split('.').map(|s| s.to_ascii_lowercase()).collect();
                if labels.len() >= 2
                    && labels
                        .iter()
                        .all(|l| !l.is_empty() && !l.starts_with('-') && !l.ends_with('-'))
                {
                    let last = labels.last().map(String::as_str).unwrap_or("");
                    let has_internal_tld = matches!(last, "corp" | "internal" | "local" | "lan");
                    let has_corp_label = labels[1..].iter().any(|l| l == "corp" || l == "internal");
                    if (has_internal_tld || has_corp_label)
                        && matched.insert(cand.to_ascii_lowercase())
                    {
                        findings.push(CheckFinding {
                            kind: "leak_internal_host",
                            detail: format!(
                                "{field} contains internal/corporate hostname `{}`",
                                sanitize_inline_string(cand)
                            ),
                        });
                    }
                }
            }
        } else {
            i += 1;
        }
    }
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Compute IEEE 802.3 CRC-32 (`0xEDB88320` reflected polynomial, matching
/// Python `zlib.crc32`).
pub fn ieee_crc32(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &byte in data {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

/// Encode a 32-bit CRC into a 6-character zero-padded Base62 string matching
/// GitHub classic PAT checksums.
pub fn base62_encode_crc32(payload: &[u8]) -> String {
    let mut val = ieee_crc32(payload);
    let mut chars = [0u8; 6];
    for slot in chars.iter_mut().rev() {
        let rem = (val % 62) as usize;
        val /= 62;
        *slot = BASE62_ALPHABET[rem];
    }
    // SAFETY: `BASE62_ALPHABET` contains only ASCII bytes.
    String::from_utf8(chars.to_vec()).expect("BASE62_ALPHABET is ASCII")
}

fn scan_github_pats(text: &str, field: &str, findings: &mut Vec<CheckFinding>) {
    const PREFIXES: &[&str] = &["ghp_", "gho_", "ghu_", "ghs_", "ghr_"];
    let bytes = text.as_bytes();
    let mut reported_prefixes = BTreeSet::new();

    for &pfx in PREFIXES {
        let mut start = 0;
        while let Some(rel) = text[start..].find(pfx) {
            let pos = start + rel;
            start = pos + pfx.len();
            if pos > 0 && is_word_byte(bytes[pos - 1]) {
                continue;
            }
            let body_start = pos + 4;
            let end = body_start + 36;
            if end > bytes.len() {
                continue;
            }
            if end < bytes.len() && is_word_byte(bytes[end]) {
                continue;
            }
            let body30 = &bytes[body_start..body_start + 30];
            let cksum6 = &bytes[body_start + 30..end];
            if body30.iter().all(u8::is_ascii_alphanumeric)
                && cksum6.iter().all(u8::is_ascii_alphanumeric)
                && base62_encode_crc32(body30).as_bytes() == cksum6
                && reported_prefixes.insert(pfx)
            {
                findings.push(CheckFinding {
                    kind: "leak_github_pat",
                    detail: format!(
                        "{field} contains CRC-32-verified GitHub token ({pfx}***CRC_OK***)"
                    ),
                });
            }
        }
    }
}

fn resolve_state_dir(
    override_dir: Option<&Path>,
    env_inputs: &EnvInputs,
) -> Result<PathBuf, String> {
    if let Some(dir) = override_dir {
        if dir.as_os_str().is_empty() {
            return Err("--state-dir must not be empty".to_owned());
        }
        return Ok(dir.to_path_buf());
    }
    if let Some(xdg) = &env_inputs.xdg_state_home {
        return Ok(PathBuf::from(xdg).join("anneal").join("reports"));
    }
    if let Some(home) = &env_inputs.home {
        return Ok(PathBuf::from(home).join(".local").join("state").join("anneal").join("reports"));
    }
    Err("cannot determine state directory: set --state-dir, XDG_STATE_HOME, or HOME".to_owned())
}

fn validate_signal_slug(signal: &str) -> Result<(), String> {
    let bytes = signal.as_bytes();
    if bytes.is_empty()
        || bytes.len() > 48
        || !bytes[0].is_ascii_lowercase() && !bytes[0].is_ascii_digit()
        || !bytes
            .iter()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'_' | b'-'))
    {
        return Err(format!(
            "invalid --signal slug \"{}\": expected `[a-z0-9][a-z0-9_-]{{0,47}}`",
            sanitize_inline_string(signal)
        ));
    }
    Ok(())
}

/// Fail-closed containment check for staging directories:
/// 1. Rejects `..` components in caller-supplied paths.
/// 2. Rejects any symlink along existing components from root down to `dir`.
/// 3. Rejects any directory inside a git working tree (any ancestor containing
///    `.git`).
fn ensure_safe_non_git_dir(dir: &Path) -> Result<PathBuf, String> {
    for comp in dir.components() {
        if matches!(comp, Component::ParentDir) {
            return Err(format!(
                "refusing path containing parent traversal (`..`): {}",
                dir.display()
            ));
        }
    }
    let abs = if dir.is_absolute() {
        dir.to_path_buf()
    } else {
        env::current_dir()
            .map_err(|e| format!("cannot determine current directory: {e}"))?
            .join(dir)
    };

    // Walk every component top-down and fail closed if any existing component
    // is a symlink.
    let mut cur = PathBuf::new();
    let mut deepest_existing = PathBuf::new();
    for comp in abs.components() {
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(format!("refusing symlinked path component: {}", cur.display()));
                }
                if !meta.file_type().is_dir() {
                    return Err(format!(
                        "expected directory along staging path, found non-directory: {}",
                        cur.display()
                    ));
                }
                deepest_existing = cur.clone();
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => break,
            Err(e) => {
                return Err(format!("cannot inspect {}: {e}", cur.display()));
            }
        }
    }

    // Walk ancestors upward from deepest existing directory to `/` checking
    // for `.git`.
    let mut check_dir = Some(deepest_existing.as_path());
    while let Some(anc) = check_dir {
        if !anc.as_os_str().is_empty() && fs::symlink_metadata(anc.join(".git")).is_ok() {
            return Err(format!(
                "refusing to stage draft inside git working tree (found `.git` in {})",
                anc.display()
            ));
        }
        check_dir = anc.parent();
    }

    Ok(abs)
}

const SEEN_FINGERPRINTS_FILE: &str = "seen_fingerprints.json";
const SEEN_FINGERPRINTS_LOCK_FILE: &str = ".seen_fingerprints.lock";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct SeenFingerprintEntry {
    signal_type: String,
    fingerprint: String,
    cargo_anneal_version: String,
    first_seen_at: u64,
    draft_path: String,
    canonical_sha256: String,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
struct SeenFingerprintsStore {
    schema_version: u32,
    entries: Vec<SeenFingerprintEntry>,
}

fn validate_fingerprint_slug(fp: &str) -> Result<(), String> {
    let bytes = fp.as_bytes();
    if bytes.len() < 4
        || bytes.len() > 128
        || !bytes
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b':'))
    {
        return Err(format!(
            "invalid --fingerprint \"{}\": expected `[A-Za-z0-9_.:-]{{4,128}}`",
            sanitize_inline_string(fp)
        ));
    }
    Ok(())
}

fn current_unix_secs() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

fn atomic_write_private_file(dir: &Path, filename: &str, bytes: &[u8]) -> Result<PathBuf, String> {
    let dst = dir.join(filename);
    if let Ok(meta) = fs::symlink_metadata(&dst)
        && (meta.file_type().is_symlink() || !meta.file_type().is_file())
    {
        return Err(format!("refusing non-regular or symlinked target: {}", dst.display()));
    }
    let (guard, mut file) = SafeFs::create_unique_temp(dir, filename, "report-upstream-stage")
        .map_err(|e| e.message)?;
    file.write_all(bytes).map_err(|e| format!("failed to write {filename}: {e}"))?;
    file.flush().map_err(|e| format!("failed to flush {filename}: {e}"))?;
    file.sync_all().map_err(|e| format!("failed to sync {filename}: {e}"))?;
    #[cfg(unix)]
    file.set_permissions(fs::Permissions::from_mode(0o600))
        .map_err(|e| format!("failed to enforce 0600 permissions: {e}"))?;
    drop(file);
    fs::rename(guard.path(), &dst).map_err(|e| format!("failed to publish {filename}: {e}"))?;
    guard.disarm();
    Ok(dst)
}

fn open_exclusive_state_lock(state_dir: &Path) -> Result<fs::File, String> {
    let lock_path = state_dir.join(SEEN_FINGERPRINTS_LOCK_FILE);
    if let Ok(meta) = fs::symlink_metadata(&lock_path)
        && (meta.file_type().is_symlink() || !meta.file_type().is_file())
    {
        return Err(format!(
            "refusing non-regular or symlinked lock file: {}",
            lock_path.display()
        ));
    }
    let mut opts = fs::OpenOptions::new();
    opts.read(true).write(true).create(true);
    #[cfg(unix)]
    opts.mode(0o600).custom_flags(libc::O_NOFOLLOW);
    let file = opts
        .open(&lock_path)
        .map_err(|e| format!("cannot open lock file {}: {e}", lock_path.display()))?;
    #[cfg(unix)]
    file.set_permissions(fs::Permissions::from_mode(0o600))
        .map_err(|e| format!("cannot set 0600 on lock file {}: {e}", lock_path.display()))?;
    file.lock()
        .map_err(|e| format!("cannot acquire exclusive lock on {}: {e}", lock_path.display()))?;
    Ok(file)
}

fn load_seen_fingerprints(state_dir: &Path) -> Result<SeenFingerprintsStore, String> {
    let path = state_dir.join(SEEN_FINGERPRINTS_FILE);
    match fs::symlink_metadata(&path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            return Ok(SeenFingerprintsStore { schema_version: 1, entries: Vec::new() });
        }
        Err(e) => return Err(format!("cannot inspect {}: {e}", path.display())),
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return Err(format!(
                    "refusing non-regular or symlinked state file: {}",
                    path.display()
                ));
            }
        }
    }
    let raw = SafeFs::read_regular_string_capped(&path, MAX_REPORT_INPUT_BYTES, "report-upstream")
        .map_err(|e| e.message)?;
    let store: SeenFingerprintsStore =
        serde_json::from_str(&raw).map_err(|e| format!("corrupt {}: {e}", path.display()))?;
    if store.schema_version != 1 {
        return Err(format!(
            "unsupported {} schema_version {}",
            path.display(),
            store.schema_version
        ));
    }
    Ok(store)
}

#[allow(clippy::too_many_arguments)]
fn run_stage(
    input: &str,
    mode: CheckMode,
    schema: Option<&str>,
    workspace: &Path,
    signal: Option<&str>,
    fingerprint: Option<&str>,
    force: bool,
    state_dir_override: Option<&Path>,
    env_inputs: &EnvInputs,
) -> StageOutput {
    run_stage_with_version(
        input,
        mode,
        schema,
        workspace,
        signal,
        fingerprint,
        force,
        state_dir_override,
        env!("CARGO_PKG_VERSION"),
        env_inputs,
    )
}

#[allow(clippy::too_many_arguments)]
fn run_stage_with_version(
    input: &str,
    mode: CheckMode,
    schema: Option<&str>,
    workspace: &Path,
    signal: Option<&str>,
    fingerprint: Option<&str>,
    force: bool,
    state_dir_override: Option<&Path>,
    tool_version: &str,
    env_inputs: &EnvInputs,
) -> StageOutput {
    let signal_type = signal.unwrap_or("draft").to_owned();
    let check_res = run_check(input, mode, schema, workspace, env_inputs);
    let resolved_fp = fingerprint.unwrap_or(check_res.canonical_sha256.as_str()).to_owned();

    let fail = |error: String, findings: Vec<CheckFinding>| StageOutput {
        ok: false,
        staged: false,
        duplicate: false,
        draft_path: None,
        canonical_sha256: check_res.canonical_sha256.clone(),
        byte_len: check_res.byte_len,
        signal_type: signal_type.clone(),
        fingerprint: resolved_fp.clone(),
        cargo_anneal_version: tool_version.to_owned(),
        first_seen_at: None,
        findings,
        error: Some(error),
    };

    if let Err(err) = validate_signal_slug(&signal_type) {
        return fail(err, check_res.findings);
    }
    if let Err(err) = validate_fingerprint_slug(&resolved_fp) {
        return fail(err, check_res.findings);
    }
    if !check_res.ok {
        return fail(
            "draft failed deterministic check; refusing to stage".to_owned(),
            check_res.findings,
        );
    }

    let raw_state_dir = match resolve_state_dir(state_dir_override, env_inputs) {
        Ok(d) => d,
        Err(err) => return fail(err, Vec::new()),
    };
    let state_dir = match ensure_safe_non_git_dir(&raw_state_dir) {
        Ok(d) => d,
        Err(err) => return fail(err, Vec::new()),
    };
    let drafts_dir = match ensure_safe_non_git_dir(&state_dir.join("drafts")) {
        Ok(d) => d,
        Err(err) => return fail(err, Vec::new()),
    };

    if let Err(err) = SafeFs::create_dir_mode(&state_dir, 0o700, "report-upstream-stage") {
        return fail(err.message, Vec::new());
    }
    if let Err(err) = SafeFs::create_dir_mode(&drafts_dir, 0o700, "report-upstream-stage") {
        return fail(err.message, Vec::new());
    }

    // Re-check containment after directory creation against race/symlink swaps.
    if let Err(err) = ensure_safe_non_git_dir(&drafts_dir) {
        return fail(err, Vec::new());
    }

    // Acquire exclusive OS advisory lock covering read -> dedupe -> draft write
    // -> atomic seen_fingerprints.json update.
    let lock_file = match open_exclusive_state_lock(&state_dir) {
        Ok(f) => f,
        Err(err) => return fail(err, Vec::new()),
    };

    let outcome = (|| -> Result<StageOutput, String> {
        let mut store = load_seen_fingerprints(&state_dir)?;
        if let Some(existing) = store.entries.iter().find(|e| {
            e.signal_type == signal_type
                && e.fingerprint == resolved_fp
                && e.cargo_anneal_version == tool_version
        }) && !force
        {
            return Ok(StageOutput {
                ok: true,
                staged: false,
                duplicate: true,
                draft_path: Some(existing.draft_path.clone()),
                canonical_sha256: check_res.canonical_sha256.clone(),
                byte_len: check_res.byte_len,
                signal_type: signal_type.clone(),
                fingerprint: resolved_fp.clone(),
                cargo_anneal_version: tool_version.to_owned(),
                first_seen_at: Some(existing.first_seen_at),
                findings: Vec::new(),
                error: None,
            });
        }

        let short_sha = &check_res.canonical_sha256[..16];
        let filename = format!("{signal_type}-{short_sha}.md");
        let dst = atomic_write_private_file(&drafts_dir, &filename, input.as_bytes())?;
        let now = current_unix_secs();
        let draft_path_str = dst.display().to_string();

        if let Some(existing) = store.entries.iter_mut().find(|e| {
            e.signal_type == signal_type
                && e.fingerprint == resolved_fp
                && e.cargo_anneal_version == tool_version
        }) {
            existing.draft_path = draft_path_str.clone();
            existing.canonical_sha256 = check_res.canonical_sha256.clone();
        } else {
            store.entries.push(SeenFingerprintEntry {
                signal_type: signal_type.clone(),
                fingerprint: resolved_fp.clone(),
                cargo_anneal_version: tool_version.to_owned(),
                first_seen_at: now,
                draft_path: draft_path_str.clone(),
                canonical_sha256: check_res.canonical_sha256.clone(),
            });
        }

        let serialized = serde_json::to_vec_pretty(&store)
            .map_err(|e| format!("failed to serialize seen_fingerprints.json: {e}"))?;
        let _ = atomic_write_private_file(&state_dir, SEEN_FINGERPRINTS_FILE, &serialized)?;

        Ok(StageOutput {
            ok: true,
            staged: true,
            duplicate: false,
            draft_path: Some(draft_path_str),
            canonical_sha256: check_res.canonical_sha256.clone(),
            byte_len: check_res.byte_len,
            signal_type: signal_type.clone(),
            fingerprint: resolved_fp.clone(),
            cargo_anneal_version: tool_version.to_owned(),
            first_seen_at: Some(now),
            findings: Vec::new(),
            error: None,
        })
    })();

    let _ = lock_file.unlock();
    drop(lock_file);

    match outcome {
        Ok(out) => out,
        Err(err) => fail(err, Vec::new()),
    }
}

fn validate_repo_slug(repo: &str) -> Result<(&str, &str), String> {
    let Some((owner, name)) = repo.split_once('/') else {
        return Err(format!(
            "invalid --repo \"{}\": expected `<owner>/<repo>`",
            sanitize_inline_string(repo)
        ));
    };
    if name.contains('/') {
        return Err(format!(
            "invalid --repo \"{}\": expected `<owner>/<repo>`",
            sanitize_inline_string(repo)
        ));
    }
    let valid_seg = |s: &str| {
        !s.is_empty()
            && s.len() <= 100
            && s != "."
            && s != ".."
            && s.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    };
    if !valid_seg(owner) || !valid_seg(name) {
        return Err(format!(
            "invalid --repo \"{}\": invalid owner or repo name",
            sanitize_inline_string(repo)
        ));
    }
    Ok((owner, name))
}

fn validate_template_id(template: &str) -> Result<(), String> {
    if template.is_empty()
        || template.len() > 100
        || template == "."
        || template == ".."
        || !template.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    {
        return Err(format!(
            "invalid --template \"{}\": expected safe filename/identifier",
            sanitize_inline_string(template)
        ));
    }
    Ok(())
}

fn validate_category_slug(category: &str) -> Result<(), String> {
    let bytes = category.as_bytes();
    if bytes.is_empty()
        || bytes.len() > 64
        || !(bytes[0].is_ascii_lowercase() || bytes[0].is_ascii_digit())
        || !bytes.iter().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'-')
    {
        return Err(format!(
            "invalid --category \"{}\": expected closed slug `[a-z0-9][a-z0-9-]{{0,63}}`",
            sanitize_inline_string(category)
        ));
    }
    Ok(())
}

fn validate_label_slug(label: &str) -> Result<(), String> {
    let bytes = label.as_bytes();
    if bytes.is_empty()
        || bytes.len() > 48
        || !(bytes[0].is_ascii_lowercase() || bytes[0].is_ascii_digit())
        || !bytes.iter().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b':' | b'_' | b'-')
        })
    {
        return Err(format!(
            "invalid --labels entry \"{}\": expected `[a-z0-9][a-z0-9:_-]{{0,47}}`",
            sanitize_inline_string(label)
        ));
    }
    Ok(())
}

/// Strict RFC 3986 §2.3 percent-encoding (`A-Z a-z 0-9 - . _ ~` unreserved).
pub fn rfc3986_percent_encode(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for b in input.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b'~') {
            out.push(b as char);
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

fn run_handoff(args: &HandoffArgs, env_inputs: &EnvInputs) -> HandoffOutput {
    let fail = |error: String, canonical_sha256: Option<String>, findings: Vec<CheckFinding>| {
        HandoffOutput {
            ok: false,
            kind: args.kind,
            tier: None,
            repo: args.repo.clone(),
            template: args.template.clone(),
            category: args.category.clone(),
            labels: args.labels.clone(),
            title: args.title.clone(),
            url: None,
            url_bytes: None,
            max_tier1b_url_bytes: MAX_TIER1B_URL_BYTES,
            tier1b_url_bytes: None,
            draft_path: args.draft.display().to_string(),
            canonical_sha256,
            fallback_reason: None,
            findings,
            error: Some(error),
        }
    };

    let (owner, repo_name) = match validate_repo_slug(&args.repo) {
        Ok(pair) => pair,
        Err(err) => return fail(err, None, Vec::new()),
    };
    for lbl in &args.labels {
        if let Err(err) = validate_label_slug(lbl) {
            return fail(err, None, Vec::new());
        }
    }

    let tier1a_url = match args.kind {
        HandoffKind::Issue => {
            if args.category.is_some() {
                return fail(
                    "--category is only valid with --kind discussion".to_owned(),
                    None,
                    Vec::new(),
                );
            }
            let Some(template) = args.template.as_deref() else {
                return fail(
                    "--template is required for --kind issue".to_owned(),
                    None,
                    Vec::new(),
                );
            };
            if let Err(err) = validate_template_id(template) {
                return fail(err, None, Vec::new());
            }
            let enc_template = rfc3986_percent_encode(template);
            let mut url = format!(
                "https://github.com/{owner}/{repo_name}/issues/new?template={enc_template}"
            );
            if !args.labels.is_empty() {
                let joined = args.labels.join(",");
                let _ = write!(url, "&labels={}", rfc3986_percent_encode(&joined));
            }
            url
        }
        HandoffKind::Discussion => {
            if args.template.is_some() {
                return fail(
                    "--template is only valid with --kind issue (use --category for discussions)"
                        .to_owned(),
                    None,
                    Vec::new(),
                );
            }
            let Some(category) = args.category.as_deref() else {
                return fail(
                    "--category is required for --kind discussion".to_owned(),
                    None,
                    Vec::new(),
                );
            };
            if let Err(err) = validate_category_slug(category) {
                return fail(err, None, Vec::new());
            }
            let enc_category = rfc3986_percent_encode(category);
            format!(
                "https://github.com/{owner}/{repo_name}/discussions/new?category={enc_category}"
            )
        }
    };

    if args.title.trim().is_empty() {
        return fail("--title must not be empty".to_owned(), None, Vec::new());
    }

    let draft_body = match SafeFs::read_regular_string_capped(
        &args.draft,
        MAX_REPORT_INPUT_BYTES,
        "report-upstream",
    ) {
        Ok(s) => s,
        Err(err) => return fail(err.message, None, Vec::new()),
    };

    let check_res =
        run_check(&draft_body, args.mode, args.schema.as_deref(), &args.workspace, env_inputs);
    let actual_sha = check_res.canonical_sha256.clone();

    // Anti-TOCTOU SHA-256 verification.
    if let Some(expected) = &args.expected_sha256 {
        let trimmed = expected.trim();
        if trimmed.len() != 64 || !trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
            return fail(
                format!(
                    "invalid --expected-sha256 \"{}\": expected 64 hex characters",
                    sanitize_inline_string(trimmed)
                ),
                Some(actual_sha),
                Vec::new(),
            );
        }
        if !actual_sha.eq_ignore_ascii_case(trimmed) {
            return fail(
                format!(
                    "TOCTOU mismatch: draft SHA-256 {actual_sha} != expected {}",
                    trimmed.to_ascii_lowercase()
                ),
                Some(actual_sha),
                Vec::new(),
            );
        }
    }

    // Also audit `--title` for LITL, beacons/URLs, and (in synthetic mode)
    // private leaks.
    let mut findings = check_res.findings;
    scan_litl_obfuscation(&args.title, "title", &mut findings);
    scan_markdown_beacons_and_urls(&args.title, "title", &mut findings);
    if args.mode == CheckMode::Synthetic {
        let ws_syms = resolve_workspace_dir(&args.workspace)
            .ok()
            .map(|dir| extract_workspace_identifiers(&dir, env_inputs))
            .unwrap_or_else(|| extract_env_identifiers(env_inputs));
        scan_synthetic_leaks(&args.title, "title", &ws_syms, env_inputs, &mut findings);
    }

    if !findings.is_empty() {
        return fail(
            "draft or title failed deterministic check; refusing handoff".to_owned(),
            Some(actual_sha),
            findings,
        );
    }

    let enc_title = rfc3986_percent_encode(&args.title);
    let enc_body = rfc3986_percent_encode(&draft_body);
    let tier1b_url = format!("{tier1a_url}&title={enc_title}&body={enc_body}");
    let tier1b_len = tier1b_url.len();

    if args.tier == HandoffTierArg::Tier1a {
        return HandoffOutput {
            ok: true,
            kind: args.kind,
            tier: Some(EmittedTier::Tier1a),
            repo: args.repo.clone(),
            template: args.template.clone(),
            category: args.category.clone(),
            labels: args.labels.clone(),
            title: args.title.clone(),
            url_bytes: Some(tier1a_url.len()),
            url: Some(tier1a_url),
            max_tier1b_url_bytes: MAX_TIER1B_URL_BYTES,
            tier1b_url_bytes: Some(tier1b_len),
            draft_path: args.draft.display().to_string(),
            canonical_sha256: Some(actual_sha),
            fallback_reason: Some("requested_tier_1a"),
            findings: Vec::new(),
            error: None,
        };
    }

    if tier1b_len <= MAX_TIER1B_URL_BYTES {
        HandoffOutput {
            ok: true,
            kind: args.kind,
            tier: Some(EmittedTier::Tier1b),
            repo: args.repo.clone(),
            template: args.template.clone(),
            category: args.category.clone(),
            labels: args.labels.clone(),
            title: args.title.clone(),
            url_bytes: Some(tier1b_len),
            url: Some(tier1b_url),
            max_tier1b_url_bytes: MAX_TIER1B_URL_BYTES,
            tier1b_url_bytes: Some(tier1b_len),
            draft_path: args.draft.display().to_string(),
            canonical_sha256: Some(actual_sha),
            fallback_reason: None,
            findings: Vec::new(),
            error: None,
        }
    } else {
        // Fail closed cleanly to Tier 1a without silently truncating the body.
        HandoffOutput {
            ok: true,
            kind: args.kind,
            tier: Some(EmittedTier::Tier1a),
            repo: args.repo.clone(),
            template: args.template.clone(),
            category: args.category.clone(),
            labels: args.labels.clone(),
            title: args.title.clone(),
            url_bytes: Some(tier1a_url.len()),
            url: Some(tier1a_url),
            max_tier1b_url_bytes: MAX_TIER1B_URL_BYTES,
            tier1b_url_bytes: Some(tier1b_len),
            draft_path: args.draft.display().to_string(),
            canonical_sha256: Some(actual_sha),
            fallback_reason: Some("url_exceeds_7500_bytes"),
            findings: Vec::new(),
            error: None,
        }
    }
}

fn print_status(out: &StatusOutput, json: bool) {
    if json {
        println!("{}", serde_json::to_string_pretty(out).expect("StatusOutput is serializable"));
        return;
    }
    println!("env_var: {}", out.env_var);
    println!("mode: {:?}", out.mode);
    println!("source: {:?}", out.source);
    println!("suggest_setting_env: {}", out.suggest_setting_env);
    if let Some(w) = &out.warning {
        eprintln!("warning: {w}");
    }
}

fn emit_check_io_error(mode: CheckMode, err: &str, json: bool) {
    if json {
        let out = CheckOutput {
            ok: false,
            mode,
            findings: vec![CheckFinding { kind: "io_error", detail: err.to_owned() }],
            canonical_sha256: String::new(),
            byte_len: 0,
        };
        println!("{}", serde_json::to_string_pretty(&out).expect("CheckOutput is serializable"));
    } else {
        eprintln!("error: {err}");
    }
}

fn print_check(out: &CheckOutput, json: bool) {
    if json {
        println!("{}", serde_json::to_string_pretty(out).expect("CheckOutput is serializable"));
        return;
    }
    if out.ok {
        println!("check passed ({} bytes, sha256={})", out.byte_len, out.canonical_sha256);
    } else {
        eprintln!(
            "check failed with {} finding(s) ({} bytes, sha256={}):",
            out.findings.len(),
            out.byte_len,
            out.canonical_sha256
        );
        for f in &out.findings {
            eprintln!("  - [{}] {}", f.kind, f.detail);
        }
    }
}

fn print_stage(out: &StageOutput, json: bool) {
    if json {
        println!("{}", serde_json::to_string_pretty(out).expect("StageOutput is serializable"));
        return;
    }
    if out.ok {
        if out.duplicate {
            println!(
                "duplicate fingerprint skipped (signal={}, fingerprint={}, first_seen_at={}, \
                 existing_draft={})",
                out.signal_type,
                out.fingerprint,
                out.first_seen_at.unwrap_or(0),
                out.draft_path.as_deref().unwrap_or("")
            );
        } else {
            println!(
                "staged draft at {} (signal={}, fingerprint={}, sha256={})",
                out.draft_path.as_deref().unwrap_or(""),
                out.signal_type,
                out.fingerprint,
                out.canonical_sha256
            );
        }
    } else {
        if let Some(err) = &out.error {
            eprintln!("error: {err}");
        }
        for f in &out.findings {
            eprintln!("  - [{}] {}", f.kind, f.detail);
        }
    }
}

fn print_handoff(out: &HandoffOutput, json: bool) {
    if json {
        println!("{}", serde_json::to_string_pretty(out).expect("HandoffOutput is serializable"));
        return;
    }
    if out.ok {
        let tier = match out.tier {
            Some(EmittedTier::Tier1b) => "1b",
            Some(EmittedTier::Tier1a) => "1a",
            None => "none",
        };
        let kind = match out.kind {
            HandoffKind::Issue => "issue",
            HandoffKind::Discussion => "discussion",
        };
        println!("kind: {kind}");
        println!("tier: {tier}");
        println!("repo: {}", out.repo);
        if let Some(tpl) = &out.template {
            println!("template: {tpl}");
        }
        if let Some(cat) = &out.category {
            println!("category: {cat}");
        }
        if !out.labels.is_empty() {
            println!("labels: {}", out.labels.join(","));
        }
        println!("draft_path: {}", out.draft_path);
        if let Some(sha) = &out.canonical_sha256 {
            println!("canonical_sha256: {sha}");
        }
        if let Some(reason) = out.fallback_reason {
            println!("fallback_reason: {reason}");
        }
        if let Some(url) = &out.url {
            println!("url: {url}");
        }
    } else {
        if let Some(err) = &out.error {
            eprintln!("error: {err}");
        }
        for f in &out.findings {
            eprintln!("  - [{}] {}", f.kind, f.detail);
        }
    }
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::*;

    fn make_synthetic_workspace() -> TempDir {
        let dir = TempDir::new().expect("create tempdir");
        fs::write(
            dir.path().join("Cargo.toml"),
            "[package]\nname = \"acme-fraud-ledger\"\nversion = \"0.1.0\"\n\n\
             [dependencies]\nvault-settlement = \"1.0\"\n",
        )
        .unwrap();
        fs::create_dir_all(dir.path().join("src")).unwrap();
        fs::write(
            dir.path().join("src/lib.rs"),
            "pub struct AcmeFraudLedger { pub merchant_risk_id: VaultSettlementId }\n\
             pub fn compute_merchant_risk_score(x: u64) -> u64 { x }\n",
        )
        .unwrap();
        fs::create_dir_all(dir.path().join("proof")).unwrap();
        fs::write(dir.path().join("proof/Spec.lean"), "def ProprietaryLedgerSpec : Prop := True\n")
            .unwrap();
        fs::create_dir_all(dir.path().join(".git")).unwrap();
        fs::write(
            dir.path().join(".git/config"),
            "[remote \"origin\"]\n\turl = git@git.acme-internal.example:secretorg/secretrepo.git\n",
        )
        .unwrap();
        dir
    }

    fn test_env() -> EnvInputs {
        EnvInputs {
            user: Some("alice_dev".to_owned()),
            logname: Some("alice_dev".to_owned()),
            home: Some("/home/alice_dev".to_owned()),
            hostname: Some("workstation99.prod.example".to_owned()),
            xdg_state_home: None,
        }
    }

    #[test]
    fn status_evaluates_all_modes_and_ignores_unrelated_env() {
        let unset = evaluate_status_str(None);
        assert_eq!(unset.mode, ReportMode::Ask);
        assert_eq!(unset.source, ModeSource::Unset);
        assert!(unset.suggest_setting_env);
        assert!(unset.warning.is_none());

        for (raw, expected) in [
            ("never", ReportMode::Never),
            ("  NEVER \n", ReportMode::Never),
            ("ask", ReportMode::Ask),
            ("Ask", ReportMode::Ask),
            ("always", ReportMode::Always),
            (" ALWAYS ", ReportMode::Always),
        ] {
            let out = evaluate_status_str(Some(raw));
            assert_eq!(out.mode, expected, "raw={raw:?}");
            assert_eq!(out.source, ModeSource::Env);
            assert!(!out.suggest_setting_env);
            assert!(out.warning.is_none());
        }

        for bad in ["", "   ", "true", "1", "off", "bogus"] {
            let out = evaluate_status_str(Some(bad));
            assert_eq!(out.mode, ReportMode::Never, "bad={bad:?}");
            assert_eq!(out.source, ModeSource::InvalidFailClosed);
            assert!(!out.suggest_setting_env);
            assert!(out.warning.is_some());
        }

        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt as _;
            let non_utf8 = OsStr::from_bytes(&[0xFF, 0xFE]);
            let out = evaluate_status_os(Some(non_utf8));
            assert_eq!(out.mode, ReportMode::Never);
            assert_eq!(out.source, ModeSource::InvalidFailClosed);
            assert!(out.warning.as_deref().unwrap().contains("non-UTF-8"));
        }

        // Verify `status` reports the exact canonical env var name.
        assert_eq!(unset.env_var, "ANNEAL_AGENTS_REPORT_ISSUES_UPSTREAM");
    }

    #[test]
    fn check_closed_vocab_accepts_allowlisted_json_and_rejects_free_text() {
        let ws = make_synthetic_workspace();
        let env = test_env();

        let valid = r#"{
            "schema": "signal_v1",
            "schema_version": 1,
            "category": "diagnostic_ux",
            "toolchain_version": "0.2.0-alpha.17",
            "target": "x86_64-unknown-linux-gnu",
            "error_code": "DIAG-0412",
            "count": 3,
            "tainted": false
        }"#;
        let res = run_check(valid, CheckMode::ClosedVocab, Some("signal_v1"), ws.path(), &env);
        assert!(res.ok, "expected pass, got findings: {:?}", res.findings);

        let exfil_key = r#"{
            "schema_version": 1,
            "category": "diagnostic_ux",
            "free_text_note": "Customer AcmePay ledger key leaked here"
        }"#;
        let bad = run_check(exfil_key, CheckMode::ClosedVocab, None, ws.path(), &env);
        assert!(!bad.ok);
        assert!(bad.findings.iter().any(|f| f.kind == "closed_vocab_disallowed_key"));
        assert!(bad.findings.iter().any(|f| f.kind == "closed_vocab_free_text_value"));

        let free_text_val = r#"{"category": "arbitrary prose sentence here"}"#;
        let bad_val = run_check(free_text_val, CheckMode::ClosedVocab, None, ws.path(), &env);
        assert!(!bad_val.ok);
        assert!(bad_val.findings.iter().any(|f| f.kind == "closed_vocab_free_text_value"));

        let dup_key = r#"{"category": "diagnostic_ux", "category": "compiler_ice"}"#;
        let bad_dup = run_check(dup_key, CheckMode::ClosedVocab, None, ws.path(), &env);
        assert!(!bad_dup.ok);
        assert!(bad_dup.findings.iter().any(|f| f.kind == "closed_vocab_invalid_json"));

        let bad_schema = r#"{"schema": "other_v1", "count": 1}"#;
        let mismatch =
            run_check(bad_schema, CheckMode::ClosedVocab, Some("signal_v1"), ws.path(), &env);
        assert!(!mismatch.ok);
        assert!(mismatch.findings.iter().any(|f| f.kind == "closed_vocab_schema_mismatch"));
    }

    #[test]
    fn check_synthetic_accepts_clean_mre_and_blocks_all_negative_controls() {
        let ws = make_synthetic_workspace();
        let env = test_env();

        let clean = "\
## Summary
Synthetic minimal reproducer for slice verification — UTF-8 check (α + β).
See https://github.com/google/anneal/issues and https://doc.rust-lang.org/std/.
Also https://anneal.rs and https://lean-lang.org.

```rust
pub struct Wrapper { pub id: u64 }
pub fn repro(x: u32) -> u32 { x }
```

*Drafted with AI assistance and reviewed by a human.*
";
        let ok = run_check(clean, CheckMode::Synthetic, None, ws.path(), &env);
        assert!(ok.ok, "clean synthetic MRE failed: {:?}", ok.findings);

        // 1. LITL: ANSI escape, CR, BiDi override, Unicode Tag, >= 8 blank
        //    lines.
        let litl = "Safe line\x1b[31mred\x1b[0m\r\u{202E}rtl\u{E0041}\n\n\n\n\n\n\n\n\nHidden\n";
        let r_litl = run_check(litl, CheckMode::Synthetic, None, ws.path(), &env);
        assert!(!r_litl.ok);
        assert!(r_litl.findings.iter().any(|f| f.kind == "litl_ansi_escape"));
        assert!(r_litl.findings.iter().any(|f| f.kind == "litl_carriage_return"));
        assert!(r_litl.findings.iter().any(|f| f.kind == "litl_dangerous_unicode"));
        assert!(r_litl.findings.iter().any(|f| f.kind == "litl_excessive_blank_lines"));

        // 2. Markdown inline image, ref-style image, HTML <img>, host spoof
        let beacons = "\
![px](https://github.com/google/anneal/px.png)
![diag][exfil]
<img src=\"https://github.com/google/anneal/a.png\">
See https://github.com.evil.example/exfil?q=1
See https://github.com@evil.example/exfil

[exfil]: https://github.com/google/anneal/x.png
";
        let r_beacons = run_check(beacons, CheckMode::Synthetic, None, ws.path(), &env);
        assert!(!r_beacons.ok);
        assert!(r_beacons.findings.iter().any(|f| f.kind == "markdown_inline_image"));
        assert!(r_beacons.findings.iter().any(|f| f.kind == "markdown_ref_image"));
        assert!(r_beacons.findings.iter().any(|f| f.kind == "html_autofetch_tag"));
        assert!(r_beacons.findings.iter().any(|f| f.kind == "url_disallowed_host"));

        // Shortcut ref image `![exfil]`
        let shortcut = "![exfil]\n\n[exfil]: https://github.com/google/anneal/x.png\n";
        let r_short = run_check(shortcut, CheckMode::Synthetic, None, ws.path(), &env);
        assert!(r_short.findings.iter().any(|f| f.kind == "markdown_ref_image"));

        // 3. Workspace identifier overlap (Rust, Lean, Cargo.toml, git remote,
        //    USER, hostname).
        for leaked in [
            "struct AcmeFraudLedger { x: u64 }",
            "fn compute_merchant_risk_score() {}",
            "def ProprietaryLedgerSpec := True",
            "crate acme-fraud-ledger failed",
            "dep vault_settlement failed",
            "repo secretrepo on secretorg",
            "run by alice_dev on workstation99",
        ] {
            let r = run_check(leaked, CheckMode::Synthetic, None, ws.path(), &env);
            assert!(
                r.findings.iter().any(|f| f.kind == "leak_workspace_identifier"),
                "expected workspace identifier leak for {leaked:?}, got {:?}",
                r.findings
            );
        }

        // 4. Absolute paths, emails, and private/internal hosts
        let leaks = concat!(
            "Path /home/bob/work and /Users/bob/src and /root/work and C:\\Users\\bob\n",
            "Contact bob@example.org on ci-04.prod.corp and box.internal and host.local and nas.lan\n",
        );
        let r_leaks = run_check(leaks, CheckMode::Synthetic, None, ws.path(), &env);
        assert!(r_leaks.findings.iter().any(|f| f.kind == "leak_absolute_path"));
        assert!(r_leaks.findings.iter().any(|f| f.kind == "leak_email_address"));
        assert!(r_leaks.findings.iter().any(|f| f.kind == "leak_internal_host"));

        // 5. IEEE CRC-32-validated GitHub PAT vs invalid placeholder PAT
        let dummy_body30 = "SyntheticTestPayload0000000001";
        let cksum6 = base62_encode_crc32(dummy_body30.as_bytes());
        let valid_pat = format!("Token: ghp_{dummy_body30}{cksum6}\n");
        let r_pat = run_check(&valid_pat, CheckMode::Synthetic, None, ws.path(), &env);
        assert!(
            r_pat.findings.iter().any(|f| f.kind == "leak_github_pat"),
            "expected CRC-32 PAT detection, got {:?}",
            r_pat.findings
        );
        // Ensure the raw secret is never echoed back in finding details.
        assert!(!r_pat.findings[0].detail.contains(dummy_body30));

        let placeholder_pat = "Token: ghp_ExamplePlaceholderToken00000000000\n";
        let r_placeholder = run_check(placeholder_pat, CheckMode::Synthetic, None, ws.path(), &env);
        assert!(
            !r_placeholder.findings.iter().any(|f| f.kind == "leak_github_pat"),
            "invalid-CRC placeholder should not flag as valid PAT: {:?}",
            r_placeholder.findings
        );
    }

    #[test]
    fn stage_enforces_0600_perms_and_refuses_git_repo_and_symlinks() {
        let ws = make_synthetic_workspace();
        let env = test_env();
        let clean = "Synthetic draft for unit test.\n";

        // 1. Refuses staging inside a git working tree (ws has `.git/`).
        let in_git = run_stage(
            clean,
            CheckMode::Synthetic,
            None,
            ws.path(),
            Some("test-sig"),
            None,
            false,
            Some(&ws.path().join("subdir")),
            &env,
        );
        assert!(!in_git.ok);
        assert!(
            in_git.error.as_deref().unwrap_or("").contains("git working tree"),
            "got {:?}",
            in_git.error
        );

        // 2. Stages cleanly outside git with 0600 permissions.
        let outside = TempDir::new().expect("outside tempdir");
        let state_root = outside.path().join("state");
        let staged = run_stage(
            clean,
            CheckMode::Synthetic,
            None,
            ws.path(),
            Some("test-sig"),
            Some("fp-one"),
            false,
            Some(&state_root),
            &env,
        );
        assert!(staged.ok, "stage failed: {:?}", staged.error);
        assert!(staged.staged);
        assert!(!staged.duplicate);
        let draft_path = PathBuf::from(staged.draft_path.as_ref().unwrap());
        assert!(draft_path.is_file());
        assert_eq!(fs::read_to_string(&draft_path).unwrap(), clean);
        assert_eq!(staged.canonical_sha256, sha256_bytes(clean.as_bytes()));
        #[cfg(unix)]
        {
            let mode = fs::metadata(&draft_path).unwrap().permissions().mode() & 0o777;
            assert_eq!(mode, 0o600, "draft must have 0600 permissions, got {:o}", mode);
            let fp_mode =
                fs::metadata(state_root.join(SEEN_FINGERPRINTS_FILE)).unwrap().permissions().mode()
                    & 0o777;
            assert_eq!(fp_mode, 0o600, "seen_fingerprints.json must have 0600 permissions");
        }

        // 2b. Repeat with same (signal, fingerprint, version) deduplicates.
        let dup = run_stage(
            clean,
            CheckMode::Synthetic,
            None,
            ws.path(),
            Some("test-sig"),
            Some("fp-one"),
            false,
            Some(&state_root),
            &env,
        );
        assert!(dup.ok);
        assert!(!dup.staged);
        assert!(dup.duplicate);
        assert!(dup.first_seen_at.is_some());

        // 2c. `--force` bypasses dedupe; a newer version stages independently.
        let forced = run_stage(
            clean,
            CheckMode::Synthetic,
            None,
            ws.path(),
            Some("test-sig"),
            Some("fp-one"),
            true,
            Some(&state_root),
            &env,
        );
        assert!(forced.ok && forced.staged && !forced.duplicate);

        let next_ver = run_stage_with_version(
            clean,
            CheckMode::Synthetic,
            None,
            ws.path(),
            Some("test-sig"),
            Some("fp-one"),
            false,
            Some(&state_root),
            "9.9.9-next",
            &env,
        );
        assert!(next_ver.ok && next_ver.staged && !next_ver.duplicate);

        // 3. Refuses symlinked state dir.
        #[cfg(unix)]
        {
            let real_dir = outside.path().join("real_target");
            fs::create_dir(&real_dir).unwrap();
            let link_dir = outside.path().join("link_state");
            std::os::unix::fs::symlink(&real_dir, &link_dir).unwrap();
            let sym_res = run_stage(
                clean,
                CheckMode::Synthetic,
                None,
                ws.path(),
                Some("test-sig"),
                None,
                false,
                Some(&link_dir),
                &env,
            );
            assert!(!sym_res.ok);
            assert!(sym_res.error.as_deref().unwrap_or("").contains("symlink"));
        }

        // 4. Fails closed without writing when draft fails check.
        let leaky = "Draft mentioning AcmeFraudLedger\n";
        let state_leaky = outside.path().join("state_leaky");
        let leaky_res = run_stage(
            leaky,
            CheckMode::Synthetic,
            None,
            ws.path(),
            Some("test-sig"),
            None,
            false,
            Some(&state_leaky),
            &env,
        );
        assert!(!leaky_res.ok);
        assert!(!state_leaky.exists(), "failed check must write zero files");
    }

    #[test]
    fn stage_concurrent_file_lock_dedupes_and_preserves_distinct_fingerprints() {
        let ws = make_synthetic_workspace();
        let outside = TempDir::new().expect("outside tempdir");
        let state_root = outside.path().join("concurrent_state");
        let ws_path = ws.path().to_path_buf();
        let barrier = std::sync::Arc::new(std::sync::Barrier::new(12));

        let mut handles = Vec::new();
        for idx in 0..12usize {
            let b = std::sync::Arc::clone(&barrier);
            let wp = ws_path.clone();
            let sr = state_root.clone();
            handles.push(std::thread::spawn(move || {
                let env = test_env();
                let (fp, body) = if idx < 8 {
                    (
                        "shared-race-fp".to_owned(),
                        "Synthetic concurrent draft for shared fingerprint.\n".to_owned(),
                    )
                } else {
                    (
                        format!("unique-fp-{idx}"),
                        format!("Synthetic concurrent draft number {idx}.\n"),
                    )
                };
                b.wait();
                run_stage(
                    &body,
                    CheckMode::Synthetic,
                    None,
                    &wp,
                    Some("race-sig"),
                    Some(&fp),
                    false,
                    Some(&sr),
                    &env,
                )
            }));
        }

        let results: Vec<StageOutput> =
            handles.into_iter().map(|h| h.join().expect("thread join")).collect();
        for r in &results {
            assert!(r.ok, "concurrent stage failed: {:?}", r.error);
        }

        let shared_staged = results.iter().take(8).filter(|r| r.staged && !r.duplicate).count();
        let shared_dups = results.iter().take(8).filter(|r| !r.staged && r.duplicate).count();
        assert_eq!(shared_staged, 1, "exactly 1 racer must win shared fingerprint");
        assert_eq!(shared_dups, 7, "remaining 7 racers must observe duplicate");

        let unique_staged = results.iter().skip(8).filter(|r| r.staged && !r.duplicate).count();
        assert_eq!(unique_staged, 4, "all 4 distinct fingerprints must stage");

        // Verify persisted JSON is well-formed and holds all 5 entries.
        let store = load_seen_fingerprints(&state_root).expect("valid seen_fingerprints.json");
        assert_eq!(store.entries.len(), 5, "expected 1 shared + 4 unique entries");
    }

    #[test]
    fn check_registered_closed_vocab_schemas_validate_strictly() {
        let ws = make_synthetic_workspace();
        let env = test_env();

        let perf_ok = r#"{
            "schema": "anneal-perf-sidecar-v1",
            "cargo_anneal_version": "0.2.0-alpha.17",
            "target_triple": "x86_64-unknown-linux-gnu",
            "mir_profile_version": 2,
            "signal_type": "pipeline_cache_or_capture_perf",
            "status": "crate_verified",
            "phase": "capture",
            "reason": null,
            "taint_reasons": [],
            "elaboration_sandbox": "linux_bwrap",
            "hint_present": false,
            "timing": {
                "capture_ms": 18200,
                "proof_and_audit_ms": 940,
                "total_ms": 19140,
                "subprocess_count": 4,
                "phases_ms": { "capture": 18200, "elaborate": 620, "audit": 210, "nanoda": 110 },
                "cache_hits": { "sysroot_consts": false, "init_primitives": true }
            },
            "workload_shape": { "bb_count": 12, "stmt_count": 48, "exit_code": 0 }
        }"#;
        let r_perf = run_check(
            perf_ok,
            CheckMode::ClosedVocab,
            Some("anneal-perf-sidecar-v1"),
            ws.path(),
            &env,
        );
        assert!(r_perf.ok, "anneal-perf-sidecar-v1 failed: {:?}", r_perf.findings);

        let perf_extra = r#"{
            "schema": "anneal-perf-sidecar-v1",
            "cargo_anneal_version": "0.2.0-alpha.17",
            "target_triple": "x86_64-unknown-linux-gnu",
            "mir_profile_version": 1,
            "signal_type": "cli_unmapped_diagnostic",
            "status": "tool_failed",
            "unknown_extra": 1
        }"#;
        let r_perf_bad = run_check(
            perf_extra,
            CheckMode::ClosedVocab,
            Some("anneal-perf-sidecar-v1"),
            ws.path(),
            &env,
        );
        assert!(!r_perf_bad.ok);
        assert!(r_perf_bad.findings.iter().any(|f| f.kind == "closed_vocab_unknown_schema_key"));

        let disc_ok = r#"{
            "schema": "anneal-discoverability-v1",
            "cargo_anneal_version": "0.2.0-alpha.17",
            "target_triple": "x86_64-unknown-linux-gnu",
            "mir_profile_version": 1,
            "signal_type": "theory_discoverability_or_bundle_gap",
            "gap_kind": "bundled_hard_to_discover",
            "anneal_module": "Anneal.MirWp.Scalars",
            "skill_consulted": "proof-scaling",
            "wasted_turns_bucket": "3-5",
            "manual_loc_bucket": "30-99"
        }"#;
        let r_disc = run_check(
            disc_ok,
            CheckMode::ClosedVocab,
            Some("anneal-discoverability-v1"),
            ws.path(),
            &env,
        );
        assert!(r_disc.ok, "anneal-discoverability-v1 failed: {:?}", r_disc.findings);

        let mir_ok = r#"{
            "schema": "anneal-mir-refusal-v1",
            "cargo_anneal_version": "0.2.0-alpha.17",
            "target_triple": "x86_64-unknown-linux-gnu",
            "mir_profile_version": 2,
            "signal_type": "mir_coverage_refusal",
            "status": "unsupported",
            "phase": "capture",
            "refusal_category": "generic_call",
            "hint_present": true,
            "occurrence_count": 2,
            "workaround_available": false,
            "workaround_cost_turns": "none"
        }"#;
        let r_mir = run_check(
            mir_ok,
            CheckMode::ClosedVocab,
            Some("anneal-mir-refusal-v1"),
            ws.path(),
            &env,
        );
        assert!(r_mir.ok, "anneal-mir-refusal-v1 failed: {:?}", r_mir.findings);
    }

    #[test]
    fn handoff_supports_hybrid_issue_and_discussion_tiers_and_enforces_sha256() {
        let ws = make_synthetic_workspace();
        let env = test_env();
        let outside = TempDir::new().expect("outside tempdir");

        let small_body = "Synthetic minimal reproducer.\n```rust\nfn repro() {}\n```\n";
        let staged = run_stage(
            small_body,
            CheckMode::Synthetic,
            None,
            ws.path(),
            Some("bug"),
            Some("handoff-small"),
            false,
            Some(&outside.path().join("state")),
            &env,
        );
        assert!(staged.ok);
        let draft_path = PathBuf::from(staged.draft_path.unwrap());
        let sha = staged.canonical_sha256;

        // 1. Issue Tier 1b within 7,500-byte budget with labels and matching
        //    SHA-256.
        let ok_1b = run_handoff(
            &HandoffArgs {
                kind: HandoffKind::Issue,
                draft: draft_path.clone(),
                template: Some("anneal_usability_and_perf.yml".to_owned()),
                category: None,
                labels: vec!["agent-report".to_owned(), "agent-report:usability-perf".to_owned()],
                title: "[agent-report][cli_unmapped_diagnostic] Missing hint".to_owned(),
                mode: CheckMode::Synthetic,
                schema: None,
                workspace: ws.path().to_path_buf(),
                repo: DEFAULT_REPO.to_owned(),
                expected_sha256: Some(sha.clone()),
                tier: HandoffTierArg::Auto,
                json: true,
            },
            &env,
        );
        assert!(ok_1b.ok, "handoff issue 1b failed: {:?}", ok_1b.error);
        assert_eq!(ok_1b.kind, HandoffKind::Issue);
        assert_eq!(ok_1b.tier, Some(EmittedTier::Tier1b));
        let url = ok_1b.url.as_deref().unwrap();
        assert!(url.starts_with(
            "https://github.com/google/anneal/issues/new?template=anneal_usability_and_perf.yml&labels=agent-report%2Cagent-report%3Ausability-perf&title="
        ));
        assert!(url.contains("&body="));
        assert!(url.len() <= MAX_TIER1B_URL_BYTES);
        assert!(ok_1b.fallback_reason.is_none());

        // 2. Discussion Tier 1b within 7,500-byte budget.
        let disc_1b = run_handoff(
            &HandoffArgs {
                kind: HandoffKind::Discussion,
                draft: draft_path.clone(),
                template: None,
                category: Some("agent-reports".to_owned()),
                labels: Vec::new(),
                title: "[agent-report][theory_lemma_candidate] Helper lemma".to_owned(),
                mode: CheckMode::Synthetic,
                schema: None,
                workspace: ws.path().to_path_buf(),
                repo: DEFAULT_REPO.to_owned(),
                expected_sha256: Some(sha.clone()),
                tier: HandoffTierArg::Auto,
                json: true,
            },
            &env,
        );
        assert!(disc_1b.ok, "handoff discussion 1b failed: {:?}", disc_1b.error);
        assert_eq!(disc_1b.kind, HandoffKind::Discussion);
        assert_eq!(disc_1b.tier, Some(EmittedTier::Tier1b));
        let durl = disc_1b.url.as_deref().unwrap();
        assert!(durl.starts_with(
            "https://github.com/google/anneal/discussions/new?category=agent-reports&title="
        ));
        assert!(durl.contains("&body="));
        assert!(durl.len() <= MAX_TIER1B_URL_BYTES);

        // 3. TOCTOU SHA-256 mismatch is rejected.
        let wrong_sha = "0".repeat(64);
        let bad_sha = run_handoff(
            &HandoffArgs {
                kind: HandoffKind::Issue,
                draft: draft_path.clone(),
                template: Some("anneal_defect.yml".to_owned()),
                category: None,
                labels: Vec::new(),
                title: "Diagnostic panic on empty slice".to_owned(),
                mode: CheckMode::Synthetic,
                schema: None,
                workspace: ws.path().to_path_buf(),
                repo: DEFAULT_REPO.to_owned(),
                expected_sha256: Some(wrong_sha),
                tier: HandoffTierArg::Auto,
                json: true,
            },
            &env,
        );
        assert!(!bad_sha.ok);
        assert!(bad_sha.error.as_deref().unwrap_or("").contains("TOCTOU"));

        // 4. Large draft (> 7,500 encoded bytes) fails closed cleanly to
        //    Tier 1a without truncation for BOTH Issue and Discussion.
        let large_body =
            "Synthetic reproducer line with spaces & symbols (a + b = c).\n".repeat(120);
        let large_staged = run_stage(
            &large_body,
            CheckMode::Synthetic,
            None,
            ws.path(),
            Some("large"),
            Some("handoff-large"),
            false,
            Some(&outside.path().join("state")),
            &env,
        );
        assert!(large_staged.ok);
        let large_path = PathBuf::from(large_staged.draft_path.unwrap());
        let fallback_issue = run_handoff(
            &HandoffArgs {
                kind: HandoffKind::Issue,
                draft: large_path.clone(),
                template: Some("anneal_defect.yml".to_owned()),
                category: None,
                labels: Vec::new(),
                title: "Large synthetic reproducer".to_owned(),
                mode: CheckMode::Synthetic,
                schema: None,
                workspace: ws.path().to_path_buf(),
                repo: DEFAULT_REPO.to_owned(),
                expected_sha256: Some(large_staged.canonical_sha256.clone()),
                tier: HandoffTierArg::Auto,
                json: true,
            },
            &env,
        );
        assert!(fallback_issue.ok);
        assert_eq!(fallback_issue.tier, Some(EmittedTier::Tier1a));
        assert_eq!(fallback_issue.fallback_reason, Some("url_exceeds_7500_bytes"));
        assert!(fallback_issue.tier1b_url_bytes.unwrap() > MAX_TIER1B_URL_BYTES);
        assert_eq!(
            fallback_issue.url.as_deref(),
            Some("https://github.com/google/anneal/issues/new?template=anneal_defect.yml")
        );

        let fallback_disc = run_handoff(
            &HandoffArgs {
                kind: HandoffKind::Discussion,
                draft: large_path,
                template: None,
                category: Some("agent-reports".to_owned()),
                labels: Vec::new(),
                title: "[agent-report][theory_lemma_candidate] Large candidate".to_owned(),
                mode: CheckMode::Synthetic,
                schema: None,
                workspace: ws.path().to_path_buf(),
                repo: DEFAULT_REPO.to_owned(),
                expected_sha256: Some(large_staged.canonical_sha256),
                tier: HandoffTierArg::Auto,
                json: true,
            },
            &env,
        );
        assert!(fallback_disc.ok);
        assert_eq!(fallback_disc.kind, HandoffKind::Discussion);
        assert_eq!(fallback_disc.tier, Some(EmittedTier::Tier1a));
        assert_eq!(fallback_disc.fallback_reason, Some("url_exceeds_7500_bytes"));
        assert_eq!(
            fallback_disc.url.as_deref(),
            Some("https://github.com/google/anneal/discussions/new?category=agent-reports")
        );

        // 5. Title leak and mismatched kind/flag combinations are rejected.
        let leaky_title = run_handoff(
            &HandoffArgs {
                kind: HandoffKind::Issue,
                draft: draft_path.clone(),
                template: Some("anneal_defect.yml".to_owned()),
                category: None,
                labels: Vec::new(),
                title: "Bug in AcmeFraudLedger".to_owned(),
                mode: CheckMode::Synthetic,
                schema: None,
                workspace: ws.path().to_path_buf(),
                repo: DEFAULT_REPO.to_owned(),
                expected_sha256: Some(sha.clone()),
                tier: HandoffTierArg::Auto,
                json: true,
            },
            &env,
        );
        assert!(!leaky_title.ok);
        assert!(leaky_title.findings.iter().any(|f| f.kind == "leak_workspace_identifier"));

        let bad_disc_cat = run_handoff(
            &HandoffArgs {
                kind: HandoffKind::Discussion,
                draft: draft_path,
                template: None,
                category: Some("Bad/Category".to_owned()),
                labels: Vec::new(),
                title: "Valid title".to_owned(),
                mode: CheckMode::Synthetic,
                schema: None,
                workspace: ws.path().to_path_buf(),
                repo: DEFAULT_REPO.to_owned(),
                expected_sha256: Some(sha),
                tier: HandoffTierArg::Auto,
                json: true,
            },
            &env,
        );
        assert!(!bad_disc_cat.ok);
        assert!(bad_disc_cat.error.as_deref().unwrap_or("").contains("--category"));
    }
}
