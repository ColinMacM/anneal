// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Defines the canonical trusted-source and correspondence-provenance
//! inventory plus deterministic rendering shared between `build.rs`,
//! `bundle.rs`, and `anneal-audit`.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::{self, Write as _},
    fs, io,
    path::{Component, Path, PathBuf},
};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use walkdir::WalkDir;

/// Names the pinned SHA-256 manifest digest of all
/// `<prefix>/lib/lean/{Init,Std,Lean}*` `.olean`, `.olean.server`,
/// `.olean.private`, `.ir.sig`, and `.ir` artifacts in the pinned Lean
/// 4.35.0 toolchain, computed over sorted `"{rel_path}:{sha256}\n"` lines.
///
/// Pinned `Checker::tool_admission` verifies this manifest before running
/// `TrustedBoundary.lean` (so both `anneal-audit` Pass 1/2 and
/// `cargo-anneal verify` authenticate the sysroot `.olean` and `.ir`
/// dependency cone of the standalone inspector), and `anneal-audit` Pass 2
/// additionally extracts the sorted `.sysrootFoundation` module list before
/// compiling or loading `.vendorMiri` and `.sysrootFoundation` modules.
pub const LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256: &str =
    "8b5ba347abb4df0b4c0113ced81ba23099de6a420051b9aa2d8d693134fbceb9";

/// Lists the canonical repository-relative `TrustedBoundary.*` inspector
/// submodule sources in dependency-first topological order (excluding the root
/// `trusted/audit/TrustedBoundary.lean` facade).
pub const TRUSTED_BOUNDARY_SUBMODULES: &[&str] = &[
    "trusted/audit/TrustedBoundary/Types.lean",
    "trusted/audit/TrustedBoundary/Preflight.lean",
    "trusted/audit/TrustedBoundary/KernelAudit.lean",
    "trusted/audit/TrustedBoundary/RepoAudit.lean",
    "trusted/audit/TrustedBoundary/SpecLint.lean",
    "trusted/audit/TrustedBoundary/TargetAudit.lean",
];

/// Names the canonical repository-relative path of the Ring-0 cartridge
/// registry embedded into `cargo-anneal` and verified at runtime against
/// loaded `Trusted.*` Lean modules.
pub const CARTRIDGES_LOCK_PATH: &str = "trusted/locks/cartridges.lock.json";

/// Lists the canonical repository-relative trusted source files embedded into
/// `cargo-anneal` at build time into `$OUT_DIR/bundled_resources.rs`.
///
/// Resource ownership remains explicit so runtime target verification never
/// discovers model, lock, or inspector files from an untrusted checkout.
/// Bundled Pass 1 `theory/` libraries are registered separately in
/// `theory/bundle-manifest.json` and generated at build time into
/// `$OUT_DIR/bundled_theory.json`, keeping `trusted/` registrations decoupled
/// from untrusted proof-library additions.
pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[
    "trusted/audit/SpecPreflight.lean",
    "trusted/audit/TrustedBoundary.lean",
    "trusted/audit/TrustedBoundary/Types.lean",
    "trusted/audit/TrustedBoundary/Preflight.lean",
    "trusted/audit/TrustedBoundary/KernelAudit.lean",
    "trusted/audit/TrustedBoundary/RepoAudit.lean",
    "trusted/audit/TrustedBoundary/SpecLint.lean",
    "trusted/audit/TrustedBoundary/TargetAudit.lean",
    "trusted/audit/library-lock.json",
    "trusted/lean/foundation-lock.json",
    "trusted/lean/lean-toolchain",
    "trusted/locks/cartridges.lock.json",
    "trusted/lean/Trusted.lean",
];

/// Names the repository-relative path of the unowned Ring-1 manifest listing
/// candidate `trusted/lean/Trusted/**/*.lean` modules.
///
/// Entries are path-only (no per-file SHA-256 pins) so editing an existing
/// candidate `.lean` file requires zero manifest edits, while adding a new
/// candidate module never requires editing Ring-0 `trusted_bundle.rs`.
/// Every entry is verified fail-closed against
/// `trusted/locks/cartridges.lock.json` and its
/// `-- anneal-trust-tier: candidate:<feature>` directive so a candidate
/// registration can never claim `vetted` (stable) status.
pub const CANDIDATE_LEAN_MANIFEST: &str = "trusted/lean/candidate-manifest.json";

/// Names the repository-relative root directory of `Trusted` Lean sources.
const TRUSTED_LEAN_DIR: &str = "trusted/lean";

/// Represents the validated contents of [`CANDIDATE_LEAN_MANIFEST`].
#[derive(Debug, Clone, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CandidateLeanManifest {
    /// Manifest format version (must be `1`).
    pub schema_version: u32,
    /// Strictly lexicographically sorted, duplicate-free list of candidate
    /// `trusted/lean/Trusted/**/*.lean` module paths.
    pub modules: Vec<String>,
}

/// Names the repository-relative path of the pinned upstream Miri manifest.
pub const UPSTREAM_PIN_PATH: &str = "vendor/lean-miri/UPSTREAM_PIN.json";
/// Names the repository-relative path of the pinned upstream MiniRust manifest.
pub const MINIRUST_UPSTREAM_PIN_PATH: &str = "vendor/minirust/UPSTREAM_PIN.json";
/// Names the repository-relative root directory of Pass 2 trusted adapters.
pub const CORRESPONDENCE_ADAPTER_DIR: &str = "trusted/correspondence";
/// Lists the repository-relative Pass 2 trusted correspondence adapter sources.
pub const CORRESPONDENCE_ADAPTER_PATHS: &[&str] = &[
    "trusted/correspondence/Trusted/Correspondence.lean",
    "trusted/correspondence/Trusted/Correspondence/Codec.lean",
    "trusted/correspondence/Trusted/Correspondence/Config.lean",
    "trusted/correspondence/Trusted/Correspondence/Eval.lean",
    "trusted/correspondence/Trusted/Correspondence/Rc11Declarative.lean",
    "trusted/correspondence/Trusted/Correspondence/Simulation.lean",
    "trusted/correspondence/Trusted/Correspondence/State.lean",
];
/// Names the repository-relative root of Pass 2 correspondence proofs.
pub const CORRESPONDENCE_PROOF_DIR: &str = "correspondence";
/// Lists the repository-relative Pass 2 correspondence proof modules.
pub const CORRESPONDENCE_PROOF_PATHS: &[&str] = &[
    "correspondence/Anneal/MiniRust/Anchors.lean",
    "correspondence/Anneal/MiniRust/Machine.lean",
    "correspondence/Anneal/MiniRust/Memory.lean",
    "correspondence/Anneal/MiniRust/OpSim.lean",
    "correspondence/Anneal/MiniRust/OracleCert.lean",
    "correspondence/Anneal/MiniRust/Relation.lean",
    "correspondence/Anneal/MiniRust/StepSim.lean",
    "correspondence/Anneal/MiniRust/Syntax.lean",
    "correspondence/Anneal/MiniRust/Translate.lean",
    "correspondence/Anneal/MiniRustProof.lean",
    "correspondence/Anneal/MirCorrespondence/ByteCodec.lean",
    "correspondence/Anneal/MirCorrespondence/Codec.lean",
    "correspondence/Anneal/MirCorrespondence/ConcMiriScSim.lean",
    "correspondence/Anneal/MirCorrespondence/ConcRc11Sim.lean",
    "correspondence/Anneal/MirCorrespondence/CopyReturnPair.lean",
    "correspondence/Anneal/MirCorrespondence/CopyReturnScalar.lean",
    "correspondence/Anneal/MirCorrespondence/EnumEquiv.lean",
    "correspondence/Anneal/MirCorrespondence/InitAndSim.lean",
    "correspondence/Anneal/MirCorrespondence/LayoutAndAlign.lean",
    "correspondence/Anneal/MirCorrespondence/MemAlloc.lean",
    "correspondence/Anneal/MirCorrespondence/MemRoundTrip.lean",
    "correspondence/Anneal/MirCorrespondence/MiriMemoryBridge.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2C3AndBundles.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2Canaries.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2Correspondence.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2EdgeWitnesses.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2ExtendedCodecs.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2PosCanaries.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2PosCanariesC1.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2RefMachine.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2Witnesses.lean",
    "correspondence/Anneal/MirCorrespondence/Rc11DeclarativeCanaries.lean",
    "correspondence/Anneal/MirCorrespondence/RefinementBundles.lean",
    "correspondence/Anneal/MirCorrespondence/RetPlace.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Cast.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Discriminant.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/EvalRvalue.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Frame.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Operand.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Place.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/PrimRead.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/ScalarOps.lean",
    "correspondence/Anneal/MirCorrespondence/ScalarEquiv.lean",
    "correspondence/Anneal/MirCorrespondence/SimHelpers.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/CallArgs.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/CallFrame.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/CallPush.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/EvalStep.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/Helpers.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/Return.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/Statement.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/Terminator.lean",
    "correspondence/Anneal/MirCorrespondence/ValidateLocal.lean",
    "correspondence/Anneal/MirCorrespondenceProof.lean",
];
const TRUSTED_LEAN_PREFIX: &str = "trusted/lean/";

/// Lists the canonical repository-relative files hashed into the Pass 2
/// correspondence provenance record.
///
/// These files are never embedded verbatim or shipped to target users; only
/// their pinned metadata and SHA-256 digests are recorded so the packaged
/// archive's provenance record identifies the Pass 2 correspondence
/// certification performed in repository CI. `cargo-anneal` neither embeds
/// nor watches them, so Pass 2 edits never force a `cargo-anneal` rebuild.
/// Derived from the single set of named provenance constants above and
/// cross-checked against the `.lean` trees under `trusted/correspondence/`
/// and `correspondence/` during rendering.
pub const PROVENANCE_SOURCES: &[&str] = &[
    UPSTREAM_PIN_PATH,
    MINIRUST_UPSTREAM_PIN_PATH,
    "trusted/correspondence/Trusted/Correspondence.lean",
    "trusted/correspondence/Trusted/Correspondence/Codec.lean",
    "trusted/correspondence/Trusted/Correspondence/Config.lean",
    "trusted/correspondence/Trusted/Correspondence/Eval.lean",
    "trusted/correspondence/Trusted/Correspondence/Rc11Declarative.lean",
    "trusted/correspondence/Trusted/Correspondence/Simulation.lean",
    "trusted/correspondence/Trusted/Correspondence/State.lean",
    "correspondence/Anneal/MiniRust/Anchors.lean",
    "correspondence/Anneal/MiniRust/Machine.lean",
    "correspondence/Anneal/MiniRust/Memory.lean",
    "correspondence/Anneal/MiniRust/OpSim.lean",
    "correspondence/Anneal/MiniRust/OracleCert.lean",
    "correspondence/Anneal/MiniRust/Relation.lean",
    "correspondence/Anneal/MiniRust/StepSim.lean",
    "correspondence/Anneal/MiniRust/Syntax.lean",
    "correspondence/Anneal/MiniRust/Translate.lean",
    "correspondence/Anneal/MiniRustProof.lean",
    "correspondence/Anneal/MirCorrespondence/ByteCodec.lean",
    "correspondence/Anneal/MirCorrespondence/Codec.lean",
    "correspondence/Anneal/MirCorrespondence/ConcMiriScSim.lean",
    "correspondence/Anneal/MirCorrespondence/ConcRc11Sim.lean",
    "correspondence/Anneal/MirCorrespondence/CopyReturnPair.lean",
    "correspondence/Anneal/MirCorrespondence/CopyReturnScalar.lean",
    "correspondence/Anneal/MirCorrespondence/EnumEquiv.lean",
    "correspondence/Anneal/MirCorrespondence/InitAndSim.lean",
    "correspondence/Anneal/MirCorrespondence/LayoutAndAlign.lean",
    "correspondence/Anneal/MirCorrespondence/MemAlloc.lean",
    "correspondence/Anneal/MirCorrespondence/MemRoundTrip.lean",
    "correspondence/Anneal/MirCorrespondence/MiriMemoryBridge.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2C3AndBundles.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2Canaries.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2Correspondence.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2EdgeWitnesses.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2ExtendedCodecs.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2PosCanaries.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2PosCanariesC1.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2RefMachine.lean",
    "correspondence/Anneal/MirCorrespondence/ProfileV2Witnesses.lean",
    "correspondence/Anneal/MirCorrespondence/Rc11DeclarativeCanaries.lean",
    "correspondence/Anneal/MirCorrespondence/RefinementBundles.lean",
    "correspondence/Anneal/MirCorrespondence/RetPlace.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Cast.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Discriminant.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/EvalRvalue.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Frame.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Operand.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/Place.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/PrimRead.lean",
    "correspondence/Anneal/MirCorrespondence/RvalueStep/ScalarOps.lean",
    "correspondence/Anneal/MirCorrespondence/ScalarEquiv.lean",
    "correspondence/Anneal/MirCorrespondence/SimHelpers.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/CallArgs.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/CallFrame.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/CallPush.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/EvalStep.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/Helpers.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/Return.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/Statement.lean",
    "correspondence/Anneal/MirCorrespondence/StmtTermStep/Terminator.lean",
    "correspondence/Anneal/MirCorrespondence/ValidateLocal.lean",
    "correspondence/Anneal/MirCorrespondenceProof.lean",
];

/// Describes what the Pass 2 provenance does and does not certify, matching
/// `docs/trust/mir-correspondence-design.md`: the kernel checks only the
/// Profile v1 operational execution rules of `Trusted/MirSemantics*` against a
/// locked claim, while its theorem-stating surface, shared model types,
/// correspondence adapter, unlocked MiniRust claims, and unlocked
/// domain-relativized Profile v2 machine/claim definitions remain
/// human-audited.
pub const CORRESPONDENCE_PROVENANCE_NOTE: &str = "Pass 2 (anneal-audit --require-correspondence) \
    kernel-certifies the Profile v1 initState/evalStep execution rules of \
    Trusted/MirSemantics* against pinned vendor/lean-miri/ via \
    Trusted/Correspondence* (CorrespondenceClaim, FaultEquivalenceClaim), \
    kernel-replays correspondence/Anneal/MiniRust* (whose claim statements and \
    transcribed machine reside in unlocked correspondence/, with \
    vendor/minirust/UPSTREAM_PIN.json verified by Tier-0 CI and recorded here), \
    and kernel-replays correspondence/Anneal/MirCorrespondence/ProfileV2* \
    (unlocked domain-relativized Profile v2 correspondence over \
    initStateV2/evalStepV2 and CallerMemory without a universal locked claim, \
    so per-crate Profile v2 receipts still mark correspondence_provenance \
    inapplicable) in blocking repository CI. \
    The theorem-stating surface of Trusted/MirSemantics* (Behavior, \
    BodyVerified, ProgramVerified, CrateTheorem, UnitTheorem, their Profile v2 \
    *V2 counterparts, and the helpers they reference), Trusted/MirModel.lean, \
    vendor/lean-miri/, vendor/minirust/, Trusted/Correspondence*, unlocked \
    MiniRust claims, and unlocked Profile v2 claim definitions, domain \
    predicates, reference machine, and theorem types remain human-audited.";

fn deserialize_unique_btreemap<'de, D>(
    deserializer: D,
) -> Result<BTreeMap<String, String>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct UniqueMapVisitor;

    impl<'de> serde::de::Visitor<'de> for UniqueMapVisitor {
        type Value = BTreeMap<String, String>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            formatter.write_str("a JSON object mapping file paths to SHA-256 digests")
        }

        fn visit_map<M>(self, mut access: M) -> Result<Self::Value, M::Error>
        where
            M: serde::de::MapAccess<'de>,
        {
            let mut map = BTreeMap::new();
            while let Some((key, value)) = access.next_entry::<String, String>()? {
                if map.insert(key.clone(), value).is_some() {
                    return Err(serde::de::Error::custom(format!(
                        "duplicate files entry: {key:?}"
                    )));
                }
            }
            Ok(map)
        }
    }

    deserializer.deserialize_map(UniqueMapVisitor)
}

#[derive(Deserialize)]
struct UpstreamPinProvenance {
    repository: String,
    commit: String,
    upstream_lean_toolchain: String,
    build_lean_toolchain: String,
    patched_files: Vec<PatchedFileProvenance>,
}

#[derive(Deserialize, Serialize)]
struct PatchedFileProvenance {
    path: String,
    upstream_sha256: String,
    patched_sha256: String,
}

#[derive(Deserialize)]
struct MiniRustPinInput {
    upstream_repo: String,
    commit: String,
    tarball_sha256: String,
    file_count: usize,
    manifest_sha256: String,
    #[serde(deserialize_with = "deserialize_unique_btreemap")]
    files: BTreeMap<String, String>,
}

#[derive(Serialize)]
struct MiniRustProvenance {
    upstream_repository: String,
    upstream_commit: String,
    upstream_pin_sha256: String,
    tarball_sha256: String,
    manifest_sha256: String,
    file_count: usize,
    files: BTreeMap<String, String>,
}

#[derive(Serialize)]
struct CorrespondenceProvenance {
    schema_version: u32,
    upstream_repository: String,
    upstream_commit: String,
    upstream_lean_toolchain: String,
    build_lean_toolchain: String,
    upstream_pin_sha256: String,
    sysroot_foundation_manifest_sha256: &'static str,
    patched_files: Vec<PatchedFileProvenance>,
    minirust_upstream: MiniRustProvenance,
    correspondence_adapters: BTreeMap<&'static str, String>,
    correspondence_proofs: BTreeMap<&'static str, String>,
    trusted_lean: BTreeMap<String, String>,
    note: &'static str,
}

/// Names the legacy checked-in Rust bundle path, which must stay absent from
/// clean repository checkouts now that `build.rs` emits into `$OUT_DIR`.
pub const LEGACY_BUNDLE_DESTINATION: &str = "trusted/cargo-anneal/src/bundled_resources.rs";

/// Names the repository-relative path used strictly for transient standalone
/// `.crate` packaging snapshots (`regenerate_bundle --stage-package`).
pub const PACKAGED_BUNDLE_DESTINATION: &str =
    "trusted/cargo-anneal/packaged/bundled_resources.rs";

/// Names the crate-relative path of the standalone `.crate` packaging snapshot
/// inside `cargo-anneal`.
pub const PACKAGED_BUNDLE_CRATE_REL: &str = "packaged/bundled_resources.rs";

/// Names the generated header emitted at the top of `bundled_resources.rs`.
pub const BUNDLE_HEADER: &str = "\
// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// @generated by build.rs / trusted_bundle::render_bundled_resources; do not edit.

#[rustfmt::skip]
const BUNDLE: &[(&str, &str)] = &[
";

/// Closes the `BUNDLE` array opened by [`BUNDLE_HEADER`]; every rendered
/// `bundled_resources.rs` ends with exactly this suffix.
const BUNDLE_FOOTER: &str = "];\n";

/// Compute the lowercase hex-encoded FIPS 180-4 SHA-256 digest of `data`.
pub fn sha256_bytes(data: &[u8]) -> String {
    let mut hex = String::with_capacity(64);
    for byte in Sha256::digest(data) {
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex
}

/// Return `true` if `s` is a 64-character lowercase ASCII hex digest.
pub fn is_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Classifies failures encountered while validating or rendering embedded
/// bundle files.
#[derive(Debug)]
pub enum BundleError {
    /// Indicates a missing file, non-regular file, or symlink along a bundle
    /// source or destination path.
    Policy(String),
    /// Indicates an OS I/O failure while inspecting or reading a regular file.
    Io(io::Error),
}

impl fmt::Display for BundleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Policy(msg) => f.write_str(msg),
            Self::Io(err) => fmt::Display::fmt(err, f),
        }
    }
}

impl std::error::Error for BundleError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Policy(_) => None,
            Self::Io(err) => Some(err),
        }
    }
}

/// Validate each parent directory of `rel` under `root`, one component at a
/// time with `symlink_metadata`, and return the joined parent path.
///
/// Checking every component rejects a symlinked ancestor even when the final
/// path would resolve to a regular file, so neither regeneration nor parity
/// checking can read or write outside `root`. A missing, non-directory, or
/// symlinked component is a [`BundleError::Policy`] labeled with `label`; any
/// other inspection failure is a [`BundleError::Io`].
pub fn validate_parent_directories(
    root: &Path,
    rel: &Path,
    label: &str,
) -> Result<PathBuf, BundleError> {
    let mut directory = root.to_path_buf();
    if let Some(parent) = rel.parent() {
        for component in parent.components() {
            let Component::Normal(segment) = component else {
                return Err(BundleError::Policy(format!(
                    "invalid relative {label} path: {}",
                    rel.display()
                )));
            };
            directory.push(segment);
            let meta = fs::symlink_metadata(&directory).map_err(|err| {
                if err.kind() == io::ErrorKind::NotFound {
                    BundleError::Policy(format!(
                        "{label} must be a regular directory: {}",
                        directory.display()
                    ))
                } else {
                    BundleError::Io(err)
                }
            })?;
            if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                return Err(BundleError::Policy(format!(
                    "{label} must be a regular directory: {}",
                    directory.display()
                )));
            }
        }
    }
    Ok(directory)
}

/// Validate that every parent component of `rel_dest` under `root` is a regular
/// directory (not a symlink) and that `rel_dest` itself, if present, is a
/// regular file.
pub fn validate_destination_path(
    root: &Path,
    rel_dest: &str,
) -> Result<(PathBuf, Option<fs::Permissions>), BundleError> {
    let rel = Path::new(rel_dest);
    validate_parent_directories(root, rel, "bundle parent")?;
    let destination = root.join(rel);
    let permissions = match fs::symlink_metadata(&destination) {
        Ok(meta) if !meta.file_type().is_symlink() && meta.file_type().is_file() => {
            Some(meta.permissions())
        }
        Ok(_) => {
            return Err(BundleError::Policy(format!(
                "bundle destination must be a regular file: {}",
                destination.display()
            )));
        }
        Err(err) if err.kind() == io::ErrorKind::NotFound => None,
        Err(err) => return Err(BundleError::Io(err)),
    };
    Ok((destination, permissions))
}

/// Prepare and validate [`PACKAGED_BUNDLE_DESTINATION`] under `root`.
///
/// Validates that every existing parent component of
/// [`PACKAGED_BUNDLE_DESTINATION`] under `root` is a regular directory (not a
/// symlink), creates `trusted/cargo-anneal/packaged` if it does not yet
/// exist, and validates that [`PACKAGED_BUNDLE_DESTINATION`] itself, if
/// present, is a regular file.
pub fn prepare_packaged_bundle_destination(
    root: &Path,
) -> Result<(PathBuf, Option<fs::Permissions>), BundleError> {
    let rel = Path::new(PACKAGED_BUNDLE_DESTINATION);
    if let Some(parent) = rel.parent() {
        let pkg_dir = root.join(parent);
        if let Err(err) = fs::symlink_metadata(&pkg_dir)
            && err.kind() == io::ErrorKind::NotFound
        {
            validate_parent_directories(root, parent, "bundle parent")?;
            fs::create_dir(&pkg_dir).map_err(BundleError::Io)?;
        }
    }
    validate_destination_path(root, PACKAGED_BUNDLE_DESTINATION)
}

/// Validate that every parent component and the leaf file of `rel` under `root`
/// exist and are regular directories and a regular file without symlinks, and
/// return the joined source path.
pub fn validate_bundle_source(root: &Path, rel: &str) -> Result<PathBuf, BundleError> {
    let rel_path = Path::new(rel);
    validate_parent_directories(root, rel_path, "bundle source parent")?;
    let source = root.join(rel_path);
    match fs::symlink_metadata(&source) {
        Ok(meta) if !meta.file_type().is_symlink() && meta.file_type().is_file() => Ok(source),
        Ok(_) => Err(BundleError::Policy(format!(
            "bundle source must be a regular file: {}",
            source.display()
        ))),
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            Err(BundleError::Policy(format!("missing canonical bundle source: {rel}")))
        }
        Err(err) => Err(BundleError::Io(err)),
    }
}

/// Walk `root/<subdir>` without following symlinks and assert that its exact
/// set of `.lean` files matches `expected`, failing closed if a newly added
/// Pass 2 certified module would otherwise be omitted from provenance.
fn verify_correspondence_lean_inventory(
    root: &Path,
    subdir: &str,
    expected: &[&str],
) -> Result<(), BundleError> {
    let dir_rel = Path::new(subdir);
    validate_parent_directories(root, dir_rel, "correspondence directory parent")?;
    let dir = root.join(dir_rel);
    let root_meta = fs::symlink_metadata(&dir).map_err(|err| {
        if err.kind() == io::ErrorKind::NotFound {
            BundleError::Policy(format!("missing correspondence directory: {}", dir.display()))
        } else {
            BundleError::Io(err)
        }
    })?;
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return Err(BundleError::Policy(format!(
            "correspondence directory must be a regular directory: {}",
            dir.display()
        )));
    }
    let mut found = BTreeSet::new();
    for entry in WalkDir::new(&dir).follow_links(false) {
        let entry = entry.map_err(|err| {
            let msg = err.to_string();
            err.into_io_error().map_or(BundleError::Policy(msg), BundleError::Io)
        })?;
        let ft = entry.file_type();
        if ft.is_symlink() {
            return Err(BundleError::Policy(format!(
                "symlink forbidden under {subdir}: {}",
                entry.path().display()
            )));
        }
        if ft.is_dir() {
            continue;
        }
        if !ft.is_file() {
            return Err(BundleError::Policy(format!(
                "non-regular file under {subdir}: {}",
                entry.path().display()
            )));
        }
        let rel =
            entry.path().strip_prefix(root).map_err(|e| BundleError::Policy(e.to_string()))?;
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        if rel_str.ends_with(".lean") {
            found.insert(rel_str);
        }
    }
    let expected_set: BTreeSet<String> = expected.iter().map(|s| (*s).to_string()).collect();
    if found != expected_set {
        return Err(BundleError::Policy(format!(
            "correspondence provenance inventory mismatch under {subdir}: expected {expected_set:?}, found {found:?}"
        )));
    }
    Ok(())
}

fn hash_bundle_sources(
    root: &Path,
    paths: &[&'static str],
) -> Result<BTreeMap<&'static str, String>, BundleError> {
    let mut hashes = BTreeMap::new();
    for rel in paths {
        let path = validate_bundle_source(root, rel)?;
        let bytes = fs::read(path).map_err(BundleError::Io)?;
        hashes.insert(*rel, sha256_bytes(&bytes));
    }
    Ok(hashes)
}

/// Render the Pass 2 correspondence provenance record from canonical Miri and
/// MiniRust `UPSTREAM_PIN.json` manifests, `trusted/correspondence/`,
/// `correspondence/`, and `trusted_lean` digests.
pub fn render_correspondence_provenance(
    root: &Path,
    trusted_lean: BTreeMap<String, String>,
) -> Result<String, BundleError> {
    let pin_path = validate_bundle_source(root, UPSTREAM_PIN_PATH)?;
    let pin_bytes = fs::read(pin_path).map_err(BundleError::Io)?;
    let upstream_pin_sha256 = sha256_bytes(&pin_bytes);
    let mut pin: UpstreamPinProvenance = serde_json::from_slice(&pin_bytes).map_err(|err| {
        BundleError::Policy(format!("malformed {UPSTREAM_PIN_PATH} for provenance: {err}"))
    })?;
    if pin.repository.is_empty()
        || pin.commit.is_empty()
        || pin.upstream_lean_toolchain.is_empty()
        || pin.build_lean_toolchain.is_empty()
    {
        return Err(BundleError::Policy(format!(
            "empty provenance metadata field in {UPSTREAM_PIN_PATH}"
        )));
    }
    pin.patched_files.sort_by(|a, b| a.path.cmp(&b.path));
    let mut seen_paths = BTreeSet::new();
    for entry in &pin.patched_files {
        if entry.path.is_empty()
            || !seen_paths.insert(entry.path.as_str())
            || !is_sha256_hex(&entry.upstream_sha256)
            || !is_sha256_hex(&entry.patched_sha256)
        {
            return Err(BundleError::Policy(format!(
                "invalid patched_files provenance record in {UPSTREAM_PIN_PATH}: {}",
                entry.path
            )));
        }
    }

    let mr_pin_path = validate_bundle_source(root, MINIRUST_UPSTREAM_PIN_PATH)?;
    let mr_pin_bytes = fs::read(mr_pin_path).map_err(BundleError::Io)?;
    let mr_pin_sha256 = sha256_bytes(&mr_pin_bytes);
    let mr_pin: MiniRustPinInput = serde_json::from_slice(&mr_pin_bytes).map_err(|err| {
        BundleError::Policy(format!(
            "malformed {MINIRUST_UPSTREAM_PIN_PATH} for provenance: {err}"
        ))
    })?;
    if mr_pin.upstream_repo.is_empty() || mr_pin.commit.is_empty() {
        return Err(BundleError::Policy(format!(
            "empty provenance metadata field in {MINIRUST_UPSTREAM_PIN_PATH}"
        )));
    }
    if !is_sha256_hex(&mr_pin.tarball_sha256) || !is_sha256_hex(&mr_pin.manifest_sha256) {
        return Err(BundleError::Policy(format!(
            "invalid SHA-256 metadata field in {MINIRUST_UPSTREAM_PIN_PATH}"
        )));
    }
    if mr_pin.file_count == 0 || mr_pin.files.len() != mr_pin.file_count {
        return Err(BundleError::Policy(format!(
            "invalid file_count ({}) vs files length ({}) in {MINIRUST_UPSTREAM_PIN_PATH}",
            mr_pin.file_count,
            mr_pin.files.len()
        )));
    }
    for (path, sha) in &mr_pin.files {
        if path.is_empty() || !is_sha256_hex(sha) {
            return Err(BundleError::Policy(format!(
                "invalid files provenance record in {MINIRUST_UPSTREAM_PIN_PATH}: {path:?}"
            )));
        }
    }
    let minirust_upstream = MiniRustProvenance {
        upstream_repository: mr_pin.upstream_repo,
        upstream_commit: mr_pin.commit,
        upstream_pin_sha256: mr_pin_sha256,
        tarball_sha256: mr_pin.tarball_sha256,
        manifest_sha256: mr_pin.manifest_sha256,
        file_count: mr_pin.file_count,
        files: mr_pin.files,
    };

    let correspondence_adapters = hash_bundle_sources(root, CORRESPONDENCE_ADAPTER_PATHS)?;
    let correspondence_proofs = hash_bundle_sources(root, CORRESPONDENCE_PROOF_PATHS)?;

    verify_correspondence_lean_inventory(
        root,
        CORRESPONDENCE_ADAPTER_DIR,
        CORRESPONDENCE_ADAPTER_PATHS,
    )?;
    verify_correspondence_lean_inventory(
        root,
        CORRESPONDENCE_PROOF_DIR,
        CORRESPONDENCE_PROOF_PATHS,
    )?;

    let provenance = CorrespondenceProvenance {
        schema_version: 1,
        upstream_repository: pin.repository,
        upstream_commit: pin.commit,
        upstream_lean_toolchain: pin.upstream_lean_toolchain,
        build_lean_toolchain: pin.build_lean_toolchain,
        upstream_pin_sha256,
        sysroot_foundation_manifest_sha256: LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256,
        patched_files: pin.patched_files,
        minirust_upstream,
        correspondence_adapters,
        correspondence_proofs,
        trusted_lean,
        note: CORRESPONDENCE_PROVENANCE_NOTE,
    };
    serde_json::to_string(&provenance).map_err(|err| {
        BundleError::Policy(format!("failed to serialize correspondence provenance: {err}"))
    })
}

fn is_lean_ident(s: &str) -> bool {
    let mut chars = s.chars();
    chars.next().is_some_and(|first| first.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_clean_relative_path(rel: &str) -> bool {
    if rel.is_empty()
        || rel.contains('\\')
        || rel.contains('\0')
        || rel.split('/').any(|seg| seg.is_empty() || seg == "." || seg == "..")
    {
        return false;
    }
    let path = Path::new(rel);
    if path.is_absolute() {
        return false;
    }
    let mut comps = path.components();
    comps.clone().next().is_some() && comps.all(|c| matches!(c, Component::Normal(_)))
}

fn is_candidate_feature_name(s: &str) -> bool {
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && bytes.len() <= 64
        && bytes[0].is_ascii_lowercase()
        && bytes[1..].iter().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'_')
}

fn is_valid_cartridge_stability(s: &str) -> bool {
    s == "vetted" || s.strip_prefix("candidate:").is_some_and(is_candidate_feature_name)
}

fn trim_lean_ascii_whitespace(s: &str) -> &str {
    s.trim_matches([' ', '\t', '\r', '\n'])
}

fn trim_loose_ascii_whitespace(s: &str) -> &str {
    s.trim_matches([' ', '\t', '\r', '\n', '\x0b', '\x0c'])
}

fn is_near_tier_directive(trimmed: &str) -> bool {
    let Some(rest) = trimmed.strip_prefix("--") else {
        return false;
    };
    let rest = rest.trim_start_matches([' ', '\t', '\r', '\n', '\x0b', '\x0c']);
    let Some(after) = rest.strip_prefix("anneal-trust-tier") else {
        return false;
    };
    after.is_empty()
        || (!after.as_bytes()[0].is_ascii_alphanumeric() && after.as_bytes()[0] != b'_')
}

/// Validate a single [`CANDIDATE_LEAN_MANIFEST`] path and return its Lean
/// module name (e.g. `"Trusted.MirAst.Types"`).
fn validate_candidate_lean_path(path: &str) -> Result<String, BundleError> {
    if !is_clean_relative_path(path) {
        return Err(BundleError::Policy(format!("invalid relative candidate Lean path: {path}")));
    }
    let Some(rest) = path.strip_prefix(TRUSTED_LEAN_PREFIX) else {
        return Err(BundleError::Policy(format!(
            "candidate Lean path must reside under trusted/lean/Trusted/: {path}"
        )));
    };
    let Some(stem) = rest.strip_suffix(".lean") else {
        return Err(BundleError::Policy(format!("candidate Lean path must end in .lean: {path}")));
    };
    let components: Vec<&str> = stem.split('/').collect();
    if components.len() < 2
        || components[0] != "Trusted"
        || !components.iter().copied().all(is_lean_ident)
    {
        return Err(BundleError::Policy(format!(
            "candidate Lean path must name a module under trusted/lean/Trusted/: {path}"
        )));
    }
    if components[1] == "Vetted" {
        return Err(BundleError::Policy(format!(
            "candidate Lean path must not target vetted namespace trusted/lean/Trusted/Vetted: {path}"
        )));
    }
    Ok(components.join("."))
}

/// Load and strictly validate [`CANDIDATE_LEAN_MANIFEST`] under `root`.
///
/// Rejects symlinks, malformed JSON, unknown fields, wrong `schema_version`,
/// out-of-tree / traversal / non-`.lean` / `Vetted` paths, duplicate or
/// unsorted entries, and any overlap with Ring-0 [`TRUSTED_BUNDLE_SOURCES`].
pub fn load_candidate_lean_manifest(root: &Path) -> Result<CandidateLeanManifest, BundleError> {
    let manifest_path = validate_bundle_source(root, CANDIDATE_LEAN_MANIFEST)?;
    let manifest_bytes = fs::read(manifest_path).map_err(BundleError::Io)?;
    let manifest: CandidateLeanManifest = serde_json::from_slice(&manifest_bytes).map_err(|err| {
        BundleError::Policy(format!("malformed {CANDIDATE_LEAN_MANIFEST}: {err}"))
    })?;
    if manifest.schema_version != 1 {
        return Err(BundleError::Policy(format!(
            "unsupported schema_version {} in {CANDIDATE_LEAN_MANIFEST}",
            manifest.schema_version
        )));
    }
    let ring0_set: BTreeSet<&str> = TRUSTED_BUNDLE_SOURCES.iter().copied().collect();
    let mut seen = BTreeSet::new();
    let mut prev: Option<&str> = None;
    for path in &manifest.modules {
        validate_candidate_lean_path(path)?;
        if !seen.insert(path.as_str()) {
            return Err(BundleError::Policy(format!(
                "duplicate candidate Lean path in {CANDIDATE_LEAN_MANIFEST}: {path}"
            )));
        }
        if let Some(prev_path) = prev
            && path.as_str() < prev_path
        {
            return Err(BundleError::Policy(format!(
                "unsorted candidate Lean entry in {CANDIDATE_LEAN_MANIFEST}: {path} precedes {prev_path}"
            )));
        }
        if ring0_set.contains(path.as_str()) {
            return Err(BundleError::Policy(format!(
                "candidate Lean entry overlaps Ring-0 TRUSTED_BUNDLE_SOURCES: {path}"
            )));
        }
        prev = Some(path.as_str());
    }
    Ok(manifest)
}

/// Return the combined ordered list of Ring-0 [`TRUSTED_BUNDLE_SOURCES`]
/// followed by all validated candidate modules in [`CANDIDATE_LEAN_MANIFEST`].
pub fn list_trusted_bundle_sources(root: &Path) -> Result<Vec<String>, BundleError> {
    let candidate = load_candidate_lean_manifest(root)?;
    let mut all = Vec::with_capacity(TRUSTED_BUNDLE_SOURCES.len() + candidate.modules.len());
    all.extend(TRUSTED_BUNDLE_SOURCES.iter().map(|s| (*s).to_owned()));
    all.extend(candidate.modules);
    Ok(all)
}

fn parse_candidate_tier_directive(rel: &str, source: &str) -> Result<String, BundleError> {
    const DIRECTIVE: &str = "-- anneal-trust-tier:";
    let mut directives = Vec::new();
    for raw_line in source.split('\n') {
        let strict = trim_lean_ascii_whitespace(raw_line);
        let loose = trim_loose_ascii_whitespace(raw_line);
        let is_strict = strict.starts_with(DIRECTIVE);
        let is_loose = loose.starts_with(DIRECTIVE);
        if is_strict != is_loose {
            return Err(BundleError::Policy(format!(
                "ambiguous whitespace on trust-tier directive in candidate manifest entry {rel}"
            )));
        }
        if is_strict {
            directives.push(trim_lean_ascii_whitespace(&strict[DIRECTIVE.len()..]));
        } else if is_near_tier_directive(loose) {
            return Err(BundleError::Policy(format!(
                "malformed trust-tier directive in candidate manifest entry {rel}"
            )));
        }
    }
    match directives.as_slice() {
        [] => Err(BundleError::Policy(format!(
            "candidate manifest entry {rel} is missing `-- anneal-trust-tier: candidate:<feature>`"
        ))),
        [_, _, ..] => Err(BundleError::Policy(format!(
            "candidate manifest entry {rel} has multiple trust-tier directives"
        ))),
        [raw_tier] => {
            if *raw_tier == "vetted" {
                return Err(BundleError::Policy(format!(
                    "candidate manifest entry {rel} must not declare `vetted` trust tier"
                )));
            }
            if let Some(feat) = raw_tier.strip_prefix("candidate:")
                && is_candidate_feature_name(feat)
            {
                Ok((*raw_tier).to_owned())
            } else {
                Err(BundleError::Policy(format!(
                    "candidate manifest entry {rel} has invalid trust tier `{raw_tier}`"
                )))
            }
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CartridgeLockEntryMin {
    id: String,
    namespace_prefix: String,
    stability: String,
    #[serde(default)]
    #[allow(dead_code)]
    parents: Vec<String>,
    #[serde(default)]
    #[allow(dead_code)]
    incompatible_with: Vec<String>,
    #[serde(default)]
    #[allow(dead_code)]
    stage_l_required: bool,
    #[serde(default)]
    #[allow(dead_code)]
    required_semantic_epoch: Option<u64>,
    #[serde(default)]
    #[allow(dead_code)]
    decl_map_sha256: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CartridgesLockMin {
    schema_version: u32,
    reference_lean_id: String,
    #[serde(default)]
    #[allow(dead_code)]
    polarized_bridge_rustc_commit: Option<String>,
    cartridges: Vec<CartridgeLockEntryMin>,
}

fn load_cartridges_lock_stability(root: &Path) -> Result<Vec<CartridgeLockEntryMin>, BundleError> {
    let lock_path = validate_bundle_source(root, CARTRIDGES_LOCK_PATH)?;
    let lock_bytes = fs::read(lock_path).map_err(BundleError::Io)?;
    let lock: CartridgesLockMin = serde_json::from_slice(&lock_bytes).map_err(|err| {
        BundleError::Policy(format!("malformed {CARTRIDGES_LOCK_PATH}: {err}"))
    })?;
    if lock.schema_version != 1 {
        return Err(BundleError::Policy(format!(
            "unsupported schema_version {} in {CARTRIDGES_LOCK_PATH}",
            lock.schema_version
        )));
    }
    if lock.reference_lean_id.trim().is_empty() || lock.cartridges.is_empty() {
        return Err(BundleError::Policy(format!(
            "invalid metadata or empty cartridges in {CARTRIDGES_LOCK_PATH}"
        )));
    }
    let mut seen_ids = BTreeSet::new();
    let mut seen_prefixes = BTreeSet::new();
    for entry in &lock.cartridges {
        if entry.id.is_empty() || !seen_ids.insert(entry.id.as_str()) {
            return Err(BundleError::Policy(format!(
                "invalid or duplicate cartridge id `{}` in {CARTRIDGES_LOCK_PATH}",
                entry.id
            )));
        }
        if entry.namespace_prefix.is_empty()
            || !seen_prefixes.insert(entry.namespace_prefix.as_str())
        {
            return Err(BundleError::Policy(format!(
                "invalid or duplicate namespace_prefix `{}` in {CARTRIDGES_LOCK_PATH}",
                entry.namespace_prefix
            )));
        }
        if !is_valid_cartridge_stability(&entry.stability) {
            return Err(BundleError::Policy(format!(
                "invalid cartridge stability `{}` for `{}` in {CARTRIDGES_LOCK_PATH}",
                entry.stability, entry.id
            )));
        }
    }
    Ok(lock.cartridges)
}

fn owning_non_root_cartridge<'a>(
    cartridges: &'a [CartridgeLockEntryMin],
    module: &str,
) -> Option<&'a CartridgeLockEntryMin> {
    let mut best: Option<&CartridgeLockEntryMin> = None;
    for entry in cartridges {
        if entry.namespace_prefix == "Trusted" {
            continue;
        }
        let matches = module == entry.namespace_prefix
            || (module.starts_with(&entry.namespace_prefix)
                && module.as_bytes().get(entry.namespace_prefix.len()) == Some(&b'.'));
        if matches && best.is_none_or(|b| entry.namespace_prefix.len() > b.namespace_prefix.len()) {
            best = Some(entry);
        }
    }
    best
}

/// Walk `root/trusted/lean` without following symlinks and assert that its
/// exact set of `.lean` files equals the union of Ring-0
/// [`TRUSTED_BUNDLE_SOURCES`] under `trusted/lean/` and `candidate_modules`,
/// failing closed on any unregistered `.lean` file or symlink.
fn verify_trusted_lean_inventory(
    root: &Path,
    candidate_modules: &[String],
) -> Result<(), BundleError> {
    let dir_rel = Path::new(TRUSTED_LEAN_DIR);
    validate_parent_directories(root, dir_rel, "trusted/lean directory parent")?;
    let dir = root.join(dir_rel);
    let root_meta = fs::symlink_metadata(&dir).map_err(|err| {
        if err.kind() == io::ErrorKind::NotFound {
            BundleError::Policy(format!("missing trusted/lean directory: {}", dir.display()))
        } else {
            BundleError::Io(err)
        }
    })?;
    if root_meta.file_type().is_symlink() || !root_meta.file_type().is_dir() {
        return Err(BundleError::Policy(format!(
            "trusted/lean directory must be a regular directory: {}",
            dir.display()
        )));
    }
    let mut found = BTreeSet::new();
    for entry in WalkDir::new(&dir).follow_links(false) {
        let entry = entry.map_err(|err| {
            let msg = err.to_string();
            err.into_io_error().map_or(BundleError::Policy(msg), BundleError::Io)
        })?;
        let ft = entry.file_type();
        if ft.is_symlink() {
            return Err(BundleError::Policy(format!(
                "symlink forbidden under {TRUSTED_LEAN_DIR}: {}",
                entry.path().display()
            )));
        }
        if ft.is_dir() {
            continue;
        }
        if !ft.is_file() {
            return Err(BundleError::Policy(format!(
                "non-regular file under {TRUSTED_LEAN_DIR}: {}",
                entry.path().display()
            )));
        }
        let rel =
            entry.path().strip_prefix(root).map_err(|e| BundleError::Policy(e.to_string()))?;
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        if rel_str.ends_with(".lean") {
            found.insert(rel_str);
        }
    }
    let expected: BTreeSet<String> = TRUSTED_BUNDLE_SOURCES
        .iter()
        .copied()
        .filter(|p| p.starts_with(TRUSTED_LEAN_PREFIX) && p.ends_with(".lean"))
        .map(str::to_owned)
        .chain(candidate_modules.iter().cloned())
        .collect();
    if found != expected {
        let unregistered: Vec<&str> = found.difference(&expected).map(String::as_str).collect();
        let missing: Vec<&str> = expected.difference(&found).map(String::as_str).collect();
        return Err(BundleError::Policy(format!(
            "trusted/lean inventory mismatch (unregistered: {unregistered:?}, missing: {missing:?})"
        )));
    }
    Ok(())
}

/// Render the Pass 2 correspondence provenance record directly from the
/// canonical sources under `root`.
///
/// `anneal-audit` uses this to check the repository's Pass 2 inventory, and
/// CI checks that `ci/render_correspondence_provenance.py` (which renders the
/// archive's `share/anneal/correspondence-provenance.json`) agrees with it.
pub fn render_correspondence_provenance_from_checkout(root: &Path) -> Result<String, BundleError> {
    let candidate_manifest = load_candidate_lean_manifest(root)?;
    verify_trusted_lean_inventory(root, &candidate_manifest.modules)?;
    let mut trusted_lean = BTreeMap::new();
    for path in TRUSTED_BUNDLE_SOURCES {
        if path.starts_with(TRUSTED_LEAN_PREFIX) {
            let source_path = validate_bundle_source(root, path)?;
            let bytes = fs::read(source_path).map_err(BundleError::Io)?;
            trusted_lean.insert((*path).to_owned(), sha256_bytes(&bytes));
        }
    }
    for path in &candidate_manifest.modules {
        let source_path = validate_bundle_source(root, path)?;
        let bytes = fs::read(source_path).map_err(BundleError::Io)?;
        trusted_lean.insert(path.clone(), sha256_bytes(&bytes));
    }
    render_correspondence_provenance(root, trusted_lean)
}

/// Holds rendered canonical bundle entries.
pub struct RenderedBundleParts {
    /// Ordered `(repo_rel_path, source_text)` entries matching `BUNDLE`.
    pub entries: Vec<(String, String)>,
}

/// Validate canonical files in [`TRUSTED_BUNDLE_SOURCES`] plus candidate
/// modules in [`CANDIDATE_LEAN_MANIFEST`] under `root` and return
/// [`RenderedBundleParts`].
///
/// [`PROVENANCE_SOURCES`] are deliberately not read here, so Pass 2
/// correspondence edits never change (or invalidate) the `cargo-anneal`
/// binary.
pub fn render_bundled_resources_parts(root: &Path) -> Result<RenderedBundleParts, BundleError> {
    let candidate_manifest = load_candidate_lean_manifest(root)?;
    let cartridges = load_cartridges_lock_stability(root)?;
    verify_trusted_lean_inventory(root, &candidate_manifest.modules)?;

    let mut entries =
        Vec::with_capacity(TRUSTED_BUNDLE_SOURCES.len() + candidate_manifest.modules.len());
    for path in TRUSTED_BUNDLE_SOURCES {
        let source_path = validate_bundle_source(root, path)?;
        let source = fs::read_to_string(source_path).map_err(BundleError::Io)?;
        entries.push(((*path).to_owned(), source));
    }
    for path in candidate_manifest.modules {
        let module_name = validate_candidate_lean_path(&path)?;
        let source_path = validate_bundle_source(root, &path)?;
        let source = fs::read_to_string(source_path).map_err(BundleError::Io)?;
        let declared_tier = parse_candidate_tier_directive(&path, &source)?;
        let Some(cartridge) = owning_non_root_cartridge(&cartridges, &module_name) else {
            return Err(BundleError::Policy(format!(
                "candidate manifest entry {path} (module {module_name}) has no owning non-root \
                 cartridge in {CARTRIDGES_LOCK_PATH}"
            )));
        };
        if cartridge.stability == "vetted" {
            return Err(BundleError::Policy(format!(
                "candidate manifest entry {path} (module {module_name}) belongs to vetted \
                 (stable) cartridge `{}` in {CARTRIDGES_LOCK_PATH}; stable modules \
                 must be registered in Ring-0 TRUSTED_BUNDLE_SOURCES",
                cartridge.id
            )));
        }
        if cartridge.stability != declared_tier {
            return Err(BundleError::Policy(format!(
                "candidate manifest entry {path} declares `{declared_tier}`, which does not \
                 match cartridge `{}` stability `{}` in {CARTRIDGES_LOCK_PATH}",
                cartridge.id, cartridge.stability
            )));
        }
        entries.push((path, source));
    }
    Ok(RenderedBundleParts { entries })
}

/// Render the exact expected contents of `bundled_resources.rs` (generated
/// into `$OUT_DIR/bundled_resources.rs` by `build.rs` or staged for standalone
/// `.crate` packaging) from the canonical regular files in
/// [`TRUSTED_BUNDLE_SOURCES`] under `root`.
pub fn render_bundled_resources(root: &Path) -> Result<String, BundleError> {
    let RenderedBundleParts { entries } = render_bundled_resources_parts(root)?;
    let mut generated = BUNDLE_HEADER.to_owned();
    for (path, source) in entries {
        // Rust's standard string formatter supplies valid Rust literal escapes.
        // The embedded bytes must equal the canonical UTF-8 source exactly.
        writeln!(generated, "    (\n        {path:?},\n        {source:?},\n    ),")
            .expect("writing to String cannot fail");
    }
    generated.push_str(BUNDLE_FOOTER);
    Ok(generated)
}

/// Output of [`resolve_build_script_bundle`]: the Cargo `rerun-if-changed`
/// paths to emit and the deterministic Rust source to write to `$OUT_DIR`.
// Consumed by `build.rs` (via `#[path]`) and unit tests in this module.
#[allow(dead_code)]
#[derive(Debug, PartialEq, Eq)]
pub struct BuildScriptPlan {
    /// Paths to emit as `cargo:rerun-if-changed=<path>` directives.
    pub rerun_if_changed: Vec<PathBuf>,
    /// Deterministic contents of `$OUT_DIR/bundled_resources.rs`.
    pub rendered_source: String,
}

/// Returns `true` when building `cargo-anneal` in its canonical repository
/// workspace (`../../trusted/cargo-anneal`) rather than from an unpacked
/// standalone crate archive.
///
/// Checking both canonical path equality against `workspace_root` and the
/// presence of at least one canonical TCB Lean root (`TrustedBoundary.lean` or
/// `Trusted.lean`) prevents a standalone unpacked archive whose temporary
/// parent happens to end in `trusted/cargo-anneal` from entering workspace
/// mode, while ensuring workspace builds still run (and fail closed inside
/// `render_bundled_resources`) when other canonical source files are missing.
#[allow(dead_code)]
pub fn is_anneal_workspace(manifest_dir: &Path, workspace_root: &Path) -> bool {
    let canonical_member = fs::canonicalize(workspace_root.join("trusted/cargo-anneal"));
    let canonical_manifest = fs::canonicalize(manifest_dir);
    let matches_workspace_member = match (canonical_member, canonical_manifest) {
        (Ok(member), Ok(manifest)) => member == manifest,
        _ => false,
    };
    matches_workspace_member
        && (fs::symlink_metadata(workspace_root.join("trusted/audit/TrustedBoundary.lean")).is_ok()
            || fs::symlink_metadata(workspace_root.join("trusted/lean/Trusted.lean")).is_ok())
}

/// Resolve workspace-vs-standalone mode, fail-closed bundle checks, and Cargo
/// `rerun-if-changed` paths for `trusted/cargo-anneal/build.rs`.
#[allow(dead_code)]
pub fn resolve_build_script_bundle(manifest_dir: &Path) -> Result<BuildScriptPlan, BundleError> {
    if fs::symlink_metadata(manifest_dir.join("src/bundled_resources.rs")).is_ok() {
        return Err(BundleError::Policy(
            "legacy checked-in src/bundled_resources.rs is forbidden; \
             build.rs generates $OUT_DIR/bundled_resources.rs"
                .to_owned(),
        ));
    }

    let workspace_root = manifest_dir.join("../..");
    let in_workspace = is_anneal_workspace(manifest_dir, &workspace_root);
    let packaged_exists = fs::symlink_metadata(manifest_dir.join("packaged")).is_ok();

    let mut rerun_if_changed = vec![
        PathBuf::from("build.rs"),
        PathBuf::from("src/trusted_bundle.rs"),
        PathBuf::from("src"),
    ];

    // Only watch `.` in workspace mode when `packaged/` does not yet exist:
    // Cargo walks directory watches recursively, so emitting `.` in standalone
    // builds where `target/` sits inside the package root would force a dirty
    // rebuild on every invocation. In workspace mode `target/` lives at
    // `anneal/target/` (outside `trusted/cargo-anneal/`), so watching `.`
    // catches a newly created `packaged/` directory while keeping clean builds
    // fresh. Once `packaged/` exists (or in standalone mode where it is
    // mandatory), watching `packaged` and `packaged/bundled_resources.rs`
    // directly suffices.
    if packaged_exists {
        rerun_if_changed.push(PathBuf::from("packaged"));
        rerun_if_changed.push(PathBuf::from(PACKAGED_BUNDLE_CRATE_REL));
    } else if in_workspace {
        rerun_if_changed.push(PathBuf::from("."));
    }

    if in_workspace {
        for rel in TRUSTED_BUNDLE_SOURCES {
            rerun_if_changed.push(workspace_root.join(rel));
        }
        rerun_if_changed.push(workspace_root.join(CANDIDATE_LEAN_MANIFEST));
        rerun_if_changed.push(workspace_root.join(CARTRIDGES_LOCK_PATH));
        let candidate_manifest = load_candidate_lean_manifest(&workspace_root)?;
        for rel in &candidate_manifest.modules {
            rerun_if_changed.push(workspace_root.join(rel));
        }

        let rendered_source = render_bundled_resources(&workspace_root)?;

        if packaged_exists {
            let (pkg_path, perms) =
                validate_destination_path(manifest_dir, PACKAGED_BUNDLE_CRATE_REL)?;
            if perms.is_none() {
                return Err(BundleError::Policy(format!(
                    "packaged/ directory exists without {PACKAGED_BUNDLE_CRATE_REL}; remove \
                     trusted/cargo-anneal/packaged first (for example: \
                     rm -rf trusted/cargo-anneal/packaged)"
                )));
            }
            let staged = fs::read(&pkg_path).map_err(BundleError::Io)?;
            if staged != rendered_source.as_bytes() {
                return Err(BundleError::Policy(format!(
                    "{} is stale relative to canonical workspace sources; \
                     remove trusted/cargo-anneal/packaged first \
                     (cargo run -p cargo-anneal --example regenerate_bundle \
                     cannot run while stale packaged/ exists), then re-stage \
                     with --stage-package if publishing",
                    pkg_path.display()
                )));
            }
        }

        Ok(BuildScriptPlan { rerun_if_changed, rendered_source })
    } else {
        let (pkg_path, perms) = validate_destination_path(manifest_dir, PACKAGED_BUNDLE_CRATE_REL)?;
        if perms.is_none() {
            return Err(BundleError::Policy(format!(
                "missing {} for standalone cargo-anneal crate build",
                pkg_path.display()
            )));
        }
        let rendered_source = fs::read_to_string(&pkg_path).map_err(BundleError::Io)?;
        if !rendered_source.starts_with(BUNDLE_HEADER) || !rendered_source.ends_with(BUNDLE_FOOTER)
        {
            return Err(BundleError::Policy(format!(
                "malformed packaged bundle snapshot at {}",
                pkg_path.display()
            )));
        }
        Ok(BuildScriptPlan { rerun_if_changed, rendered_source })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seed_synthetic_workspace_fixture(dest: &Path) -> PathBuf {
        let manifest_dir = dest.join("trusted/cargo-anneal");
        fs::create_dir_all(manifest_dir.join("src")).unwrap();
        for rel in TRUSTED_BUNDLE_SOURCES.iter().copied().chain(PROVENANCE_SOURCES.iter().copied())
        {
            let dst = dest.join(rel);
            if let Some(parent) = dst.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            if rel == UPSTREAM_PIN_PATH {
                let pin = format!(
                    concat!(
                        "{{\n",
                        "  \"repository\": \"https://example.invalid/lean-miri\",\n",
                        "  \"commit\": \"0123456789abcdef0123456789abcdef01234567\",\n",
                        "  \"upstream_lean_toolchain\": \"leanprover/lean4:v4.34.1\",\n",
                        "  \"build_lean_toolchain\": \"leanprover/lean4:v4.34.1\",\n",
                        "  \"patched_files\": [\n",
                        "    {{\n",
                        "      \"path\": \"vendor/lean-miri/Example.lean\",\n",
                        "      \"upstream_sha256\": \"{}\",\n",
                        "      \"patched_sha256\": \"{}\"\n",
                        "    }}\n",
                        "  ]\n",
                        "}}\n"
                    ),
                    "a".repeat(64),
                    "b".repeat(64)
                );
                fs::write(&dst, pin).unwrap();
            } else if rel == MINIRUST_UPSTREAM_PIN_PATH {
                let pin = format!(
                    concat!(
                        "{{\n",
                        "  \"schema_version\": 1,\n",
                        "  \"upstream_repo\": \"https://example.invalid/minirust\",\n",
                        "  \"commit\": \"fedcba9876543210fedcba9876543210fedcba98\",\n",
                        "  \"tarball_sha256\": \"{}\",\n",
                        "  \"file_count\": 1,\n",
                        "  \"manifest_sha256\": \"{}\",\n",
                        "  \"files\": {{\n",
                        "    \"spec/lang/machine.md\": \"{}\"\n",
                        "  }}\n",
                        "}}\n"
                    ),
                    "c".repeat(64),
                    "d".repeat(64),
                    "e".repeat(64)
                );
                fs::write(&dst, pin).unwrap();
            } else {
                fs::write(&dst, format!("-- synthetic fixture for {rel}\n")).unwrap();
            }
        }
        let candidate_rel = "trusted/lean/Trusted/MirAst.lean";
        let candidate_path = dest.join(candidate_rel);
        fs::create_dir_all(candidate_path.parent().unwrap()).unwrap();
        fs::write(
            &candidate_path,
            "-- anneal-trust-tier: candidate:mir_ast\n-- synthetic candidate\n",
        )
        .unwrap();
        let candidate_manifest = CandidateLeanManifest {
            schema_version: 1,
            modules: vec![candidate_rel.to_owned()],
        };
        fs::write(
            dest.join(CANDIDATE_LEAN_MANIFEST),
            format!("{}\n", serde_json::to_string_pretty(&candidate_manifest).unwrap()),
        )
        .unwrap();
        let lock_path = dest.join(CARTRIDGES_LOCK_PATH);
        fs::create_dir_all(lock_path.parent().unwrap()).unwrap();
        fs::write(
            &lock_path,
            concat!(
                "{\n",
                "  \"schema_version\": 1,\n",
                "  \"reference_lean_id\": \"v4.35.0\",\n",
                "  \"cartridges\": [\n",
                "    {\n",
                "      \"id\": \"Trusted\",\n",
                "      \"namespace_prefix\": \"Trusted\",\n",
                "      \"stability\": \"vetted\",\n",
                "      \"parents\": []\n",
                "    },\n",
                "    {\n",
                "      \"id\": \"Trusted.MirAst\",\n",
                "      \"namespace_prefix\": \"Trusted.MirAst\",\n",
                "      \"stability\": \"candidate:mir_ast\",\n",
                "      \"parents\": [\"Trusted\"]\n",
                "    }\n",
                "  ]\n",
                "}\n",
            ),
        )
        .unwrap();
        manifest_dir
    }

    #[test]
    fn build_script_workspace_mode_and_fail_closed_packaged_guards() {
        let tmp = tempfile::tempdir().unwrap();
        let workspace_root = tmp.path().join("anneal");
        let manifest_dir = seed_synthetic_workspace_fixture(&workspace_root);

        // Clean workspace: enters workspace mode and watches `.` for packaged/,
        // but never watches Pass 2 correspondence inputs.
        let plan = resolve_build_script_bundle(&manifest_dir).unwrap();
        assert!(plan.rerun_if_changed.contains(&PathBuf::from(".")));
        assert!(plan.rerun_if_changed.contains(&PathBuf::from("src")));
        assert!(!plan.rerun_if_changed.contains(&PathBuf::from("packaged")));
        // Watches are spelled `<manifest_dir>/../../<rel>`, so match them by
        // component suffix rather than by an exact (differently spelled) path;
        // the trusted sources prove the predicate sees real watches.
        let watches = |rel: &str| plan.rerun_if_changed.iter().any(|p| p.ends_with(rel));
        for rel in TRUSTED_BUNDLE_SOURCES {
            assert!(watches(rel), "{rel}");
        }
        assert!(watches(CANDIDATE_LEAN_MANIFEST));
        assert!(watches(CARTRIDGES_LOCK_PATH));
        assert!(watches("trusted/lean/Trusted/MirAst.lean"));
        for rel in PROVENANCE_SOURCES
            .iter()
            .chain([&CORRESPONDENCE_ADAPTER_DIR, &CORRESPONDENCE_PROOF_DIR])
        {
            assert!(!watches(rel), "{rel}");
        }
        assert_eq!(plan.rendered_source, render_bundled_resources(&workspace_root).unwrap());
        assert!(!plan.rendered_source.contains("CORRESPONDENCE_PROVENANCE_JSON"));

        // Missing or malformed Pass 2 inputs do not affect the embedded bundle;
        // only checkout provenance rendering (used by `anneal-audit`) fails.
        let pin = workspace_root.join(UPSTREAM_PIN_PATH);
        let orig_pin = fs::read(&pin).unwrap();
        fs::write(&pin, b"not json").unwrap();
        assert_eq!(render_bundled_resources(&workspace_root).unwrap(), plan.rendered_source);
        let err = render_correspondence_provenance_from_checkout(&workspace_root).unwrap_err();
        assert!(err.to_string().contains("malformed vendor/lean-miri/UPSTREAM_PIN.json"), "{err}");
        fs::write(&pin, orig_pin).unwrap();
        render_correspondence_provenance_from_checkout(&workspace_root).unwrap();

        // Reintroduced legacy src/bundled_resources.rs fails closed.
        let legacy = manifest_dir.join("src/bundled_resources.rs");
        fs::write(&legacy, b"// legacy\n").unwrap();
        let err = resolve_build_script_bundle(&manifest_dir).unwrap_err();
        assert!(err.to_string().contains("legacy checked-in src/bundled_resources.rs"), "{err}");
        fs::remove_file(&legacy).unwrap();

        // Empty packaged/ directory fails closed with removal guidance.
        let packaged_dir = manifest_dir.join("packaged");
        fs::create_dir(&packaged_dir).unwrap();
        let err = resolve_build_script_bundle(&manifest_dir).unwrap_err();
        assert!(
            err.to_string().contains("packaged/ directory exists without")
                && err.to_string().contains("rm -rf trusted/cargo-anneal/packaged"),
            "{err}"
        );

        // Stale packaged/bundled_resources.rs fails closed with removal advice.
        let pkg_file = manifest_dir.join(PACKAGED_BUNDLE_CRATE_REL);
        fs::write(&pkg_file, b"// stale\n").unwrap();
        let err = resolve_build_script_bundle(&manifest_dir).unwrap_err();
        assert!(
            err.to_string().contains("is stale relative to canonical workspace sources")
                && err.to_string().contains("remove trusted/cargo-anneal/packaged first"),
            "{err}"
        );

        // Matching staged snapshot succeeds and watches `packaged` (not `.`).
        fs::write(&pkg_file, plan.rendered_source.as_bytes()).unwrap();
        let staged_plan = resolve_build_script_bundle(&manifest_dir).unwrap();
        assert!(!staged_plan.rerun_if_changed.contains(&PathBuf::from(".")));
        assert!(staged_plan.rerun_if_changed.contains(&PathBuf::from("packaged")));
        assert!(staged_plan.rerun_if_changed.contains(&PathBuf::from(PACKAGED_BUNDLE_CRATE_REL)));
        assert_eq!(staged_plan.rendered_source, plan.rendered_source);
    }

    #[test]
    fn build_script_standalone_mode_omits_dot_watch_and_fails_closed() {
        let tmp = tempfile::tempdir().unwrap();
        // Even if the unpacked directory happens to end in
        // `trusted/cargo-anneal`, the absence of canonical TCB Lean roots
        // keeps it in standalone mode.
        let manifest_dir = tmp.path().join("unpacked/trusted/cargo-anneal");
        fs::create_dir_all(manifest_dir.join("src")).unwrap();
        assert!(!is_anneal_workspace(&manifest_dir, &manifest_dir.join("../..")));

        // Missing packaged/ directory fails closed.
        let err = resolve_build_script_bundle(&manifest_dir).unwrap_err();
        assert!(err.to_string().contains("bundle parent must be a regular directory"), "{err}");

        // Empty packaged/ directory (missing snapshot) fails closed.
        let packaged_dir = manifest_dir.join("packaged");
        fs::create_dir(&packaged_dir).unwrap();
        let err = resolve_build_script_bundle(&manifest_dir).unwrap_err();
        assert!(err.to_string().contains("missing"), "{err}");

        // Malformed snapshots (missing header, unterminated `BUNDLE`, or a
        // legacy trailing provenance const) fail closed.
        let pkg_file = manifest_dir.join(PACKAGED_BUNDLE_CRATE_REL);
        fs::write(&pkg_file, BUNDLE_FOOTER.as_bytes()).unwrap();
        let err = resolve_build_script_bundle(&manifest_dir).unwrap_err();
        assert!(err.to_string().contains("malformed packaged bundle snapshot"), "{err}");

        fs::write(&pkg_file, BUNDLE_HEADER.as_bytes()).unwrap();
        let err = resolve_build_script_bundle(&manifest_dir).unwrap_err();
        assert!(err.to_string().contains("malformed packaged bundle snapshot"), "{err}");

        let legacy_snapshot = format!(
            "{BUNDLE_HEADER}{BUNDLE_FOOTER}\n\
             const CORRESPONDENCE_PROVENANCE_JSON: &str = \"{{}}\";\n"
        );
        fs::write(&pkg_file, legacy_snapshot.as_bytes()).unwrap();
        let err = resolve_build_script_bundle(&manifest_dir).unwrap_err();
        assert!(err.to_string().contains("malformed packaged bundle snapshot"), "{err}");

        // Valid standalone snapshot succeeds and MUST NOT emit `.` so in-place
        // builds with a crate-local `target/` remain fresh.
        let valid_snapshot = format!("{BUNDLE_HEADER}{BUNDLE_FOOTER}");
        fs::write(&pkg_file, valid_snapshot.as_bytes()).unwrap();
        let plan = resolve_build_script_bundle(&manifest_dir).unwrap();
        assert!(!plan.rerun_if_changed.contains(&PathBuf::from(".")));
        assert!(plan.rerun_if_changed.contains(&PathBuf::from("packaged")));
        assert!(plan.rerun_if_changed.contains(&PathBuf::from(PACKAGED_BUNDLE_CRATE_REL)));
        assert_eq!(plan.rendered_source, valid_snapshot);

        // Symlinked packaged/bundled_resources.rs fails closed.
        #[cfg(unix)]
        {
            let outside = tmp.path().join("outside.rs");
            fs::write(&outside, valid_snapshot.as_bytes()).unwrap();
            fs::remove_file(&pkg_file).unwrap();
            std::os::unix::fs::symlink(&outside, &pkg_file).unwrap();
            let err = resolve_build_script_bundle(&manifest_dir).unwrap_err();
            assert!(err.to_string().contains("regular file"), "{err}");
        }
    }

    #[test]
    fn minirust_upstream_pin_validation_fails_closed() {
        let tmp = tempfile::tempdir().unwrap();
        let workspace_root = tmp.path().join("anneal");
        seed_synthetic_workspace_fixture(&workspace_root);
        let mr_pin_path = workspace_root.join(MINIRUST_UPSTREAM_PIN_PATH);
        let valid = fs::read_to_string(&mr_pin_path).unwrap();

        let h = "a".repeat(64);
        let bad_cases = [
            (
                valid.replace("\"https://example.invalid/minirust\"", "\"\""),
                "empty provenance metadata field",
            ),
            (
                valid.replace("\"fedcba9876543210fedcba9876543210fedcba98\"", "\"\""),
                "empty provenance metadata field",
            ),
            (valid.replace(&"c".repeat(64), "not-sha256"), "invalid SHA-256 metadata field"),
            (valid.replace("\"file_count\": 1", "\"file_count\": 2"), "invalid file_count"),
            (valid.replace("\"file_count\": 1", "\"file_count\": 0"), "invalid file_count"),
            (valid.replace(&"e".repeat(64), "bad"), "invalid files provenance record"),
            (
                valid.replace("\"spec/lang/machine.md\"", "\"\""),
                "invalid files provenance record",
            ),
            (
                format!(
                    "{{\"upstream_repo\":\"r\",\"commit\":\"c\",\"tarball_sha256\":\"{h}\",\
                     \"file_count\":1,\"manifest_sha256\":\"{h}\",\
                     \"files\":{{\"a.md\":\"{h}\",\"a.md\":\"{h}\"}}}}"
                ),
                "duplicate files entry",
            ),
        ];
        for (payload, expected) in bad_cases {
            fs::write(&mr_pin_path, payload).unwrap();
            let err = match render_correspondence_provenance_from_checkout(&workspace_root) {
                Ok(_) => panic!("expected rejection containing {expected:?}"),
                Err(err) => err,
            };
            assert!(err.to_string().contains(expected), "expected {expected:?}, got: {err}");
        }

        fs::write(&mr_pin_path, valid).unwrap();
        assert!(render_correspondence_provenance_from_checkout(&workspace_root).is_ok());
    }

    #[test]
    fn candidate_manifest_validation_enforces_path_tier_and_cartridge_invariants() {
        let tmp = tempfile::tempdir().unwrap();
        let workspace_root = tmp.path().join("anneal");
        seed_synthetic_workspace_fixture(&workspace_root);
        let manifest_path = workspace_root.join(CANDIDATE_LEAN_MANIFEST);
        let orig_manifest = fs::read(&manifest_path).unwrap();
        let candidate_path = workspace_root.join("trusted/lean/Trusted/MirAst.lean");
        let orig_candidate = fs::read(&candidate_path).unwrap();
        let lock_path = workspace_root.join(CARTRIDGES_LOCK_PATH);
        let orig_lock = fs::read(&lock_path).unwrap();

        // Valid baseline renders and includes the candidate module.
        let parts = render_bundled_resources_parts(&workspace_root).unwrap();
        assert!(parts.entries.iter().any(|(p, _)| p == "trusted/lean/Trusted/MirAst.lean"));

        // Path rejections: traversal, absolute, non-.lean, root Trusted.lean,
        // Vetted namespace, duplicate, unsorted, wrong schema, unknown field.
        for (payload, needle) in [
            (
                r#"{"schema_version": 2, "modules": []}"#,
                "unsupported schema_version 2",
            ),
            (
                r#"{"schema_version": 1, "modules": [], "extra": true}"#,
                "malformed trusted/lean/candidate-manifest.json",
            ),
            (
                r#"{"schema_version": 1, "modules": ["trusted/lean/Trusted/../MirAst.lean"]}"#,
                "invalid relative candidate Lean path",
            ),
            (
                r#"{"schema_version": 1, "modules": ["trusted/lean/Trusted.lean"]}"#,
                "must name a module under trusted/lean/Trusted/",
            ),
            (
                r#"{"schema_version": 1, "modules": ["trusted/lean/Trusted/Vetted/X.lean"]}"#,
                "must not target vetted namespace",
            ),
            (
                r#"{"schema_version": 1, "modules": ["trusted/lean/Trusted/Vetted.lean"]}"#,
                "must not target vetted namespace",
            ),
            (
                r#"{"schema_version": 1, "modules": ["trusted/lean/Trusted/MirAst.txt"]}"#,
                "must end in .lean",
            ),
            (
                r#"{"schema_version": 1, "modules": ["trusted/lean/Trusted/MirAst.lean", "trusted/lean/Trusted/MirAst.lean"]}"#,
                "duplicate candidate Lean path",
            ),
            (
                r#"{"schema_version": 1, "modules": ["trusted/lean/Trusted/Z.lean", "trusted/lean/Trusted/A.lean"]}"#,
                "unsorted candidate Lean entry",
            ),
        ] {
            fs::write(&manifest_path, payload).unwrap();
            let err = render_bundled_resources(&workspace_root).unwrap_err();
            assert!(err.to_string().contains(needle), "expected {needle:?}, got: {err}");
        }
        fs::write(&manifest_path, &orig_manifest).unwrap();

        // Candidate file declaring vetted, missing, multiple, or mismatched
        // tier fails.
        for (content, needle) in [
            ("-- anneal-trust-tier: vetted\n", "must not declare `vetted` trust tier"),
            ("-- no tier directive\n", "missing `-- anneal-trust-tier: candidate:<feature>`"),
            (
                "-- anneal-trust-tier: candidate:mir_ast\n-- anneal-trust-tier: candidate:mir_ast\n",
                "multiple trust-tier directives",
            ),
            (
                "--anneal-trust-tier: candidate:mir_ast\n",
                "malformed trust-tier directive",
            ),
            (
                "-- anneal-trust-tier: candidate:mir_semantics\n",
                "does not match cartridge `Trusted.MirAst` stability `candidate:mir_ast`",
            ),
        ] {
            fs::write(&candidate_path, content).unwrap();
            let err = render_bundled_resources(&workspace_root).unwrap_err();
            assert!(err.to_string().contains(needle), "expected {needle:?}, got: {err}");
        }
        fs::write(&candidate_path, &orig_candidate).unwrap();

        // Candidate registered under a vetted (stable) cartridge in
        // `cartridges.lock.json` fails.
        let vetted_lock = String::from_utf8(orig_lock.clone())
            .unwrap()
            .replace("\"candidate:mir_ast\"", "\"vetted\"");
        fs::write(&lock_path, vetted_lock).unwrap();
        let err = render_bundled_resources(&workspace_root).unwrap_err();
        assert!(err.to_string().contains("belongs to vetted (stable) cartridge"), "{err}");
        fs::write(&lock_path, &orig_lock).unwrap();

        // Unregistered cartridge (falls through to root `Trusted`) fails.
        let extra_path = workspace_root.join("trusted/lean/Trusted/Sneaky.lean");
        fs::write(&extra_path, "-- anneal-trust-tier: candidate:mir_ast\n").unwrap();
        fs::write(
            &manifest_path,
            r#"{"schema_version": 1, "modules": ["trusted/lean/Trusted/MirAst.lean", "trusted/lean/Trusted/Sneaky.lean"]}"#,
        )
        .unwrap();
        let err = render_bundled_resources(&workspace_root).unwrap_err();
        assert!(err.to_string().contains("has no owning non-root cartridge"), "{err}");

        // Unregistered `.lean` file on disk fails inventory check.
        fs::write(&manifest_path, &orig_manifest).unwrap();
        let err = render_bundled_resources(&workspace_root).unwrap_err();
        assert!(err.to_string().contains("trusted/lean inventory mismatch"), "{err}");
        fs::remove_file(&extra_path).unwrap();

        // Restored fixture passes cleanly.
        assert!(render_bundled_resources(&workspace_root).is_ok());
    }
}
