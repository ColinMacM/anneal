#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Cross-validator for staged two-root verdict lock files and upstream pin sync.

Note: These lock files are staged in Phase 1a (not yet consumed at runtime by
`cargo-anneal` or `anneal-audit`, which wire runtime enforcement in a follow-up
phase). This checker enforces in CI that `trusted/locks/verdict-locks.sha256`
and every field of the staged lock manifests stay consistent with their
authoritative repository sources:
- Exact 5-file coverage in `trusted/locks/verdict-locks.sha256` with valid
  SHA-256 digests and zero Ring-0 `.rs`/`.c` sources, build manifests
  (`Cargo.lock`/`flake.lock`), or `ring0-policy-ledger.seed.json`.
- `trusted/root-manifest.sha256` also excludes `ring0-policy-ledger.seed.json`
  and Ring-0 source files.
- `trusted/locks/lean-foundations.lock.json` matches
  `trusted/lean/lean-toolchain`, `trusted/lean/foundation-lock.json`
  (digest, `init_modules`, `distributions`, `permitted_axioms`, `lean_version`,
  `lean_commit`), and `vendor/lean-miri/UPSTREAM_PIN.json`
  (`build_lean_toolchain`), and validates `wf_nat_pins` and `decls`.
- Every pin in `trusted/toolchain-epoch-lock.json` matches its authoritative
  source: `core_version` (`trusted/core-verified/Cargo.toml`),
  `min_supported_core_version`, `raw_mir_wire_version`
  (`trusted/mir-ir/src/lib.rs`), `capture_rustc_commit` /
  `capture_rustc_channel` / `miri_oracle_commit` (`ci/miri_oracle_pin.json`,
  `flake.nix`, and `ci/docker/anneal-verify.Dockerfile`), `minirust_commit`
  (`vendor/minirust/UPSTREAM_PIN.json`), `lean_miri_commit`
  (`vendor/lean-miri/UPSTREAM_PIN.json`), and `lean_miri_rustc_commit` /
  `rust_reference_commit` (`trusted/lean/Trusted/MirSemantics.lean`).
- `trusted/locks/cartridges.lock.json` agrees with
  `trusted/locks/lean-foundations.lock.json` (`reference_lean_id`) and
  `trusted/toolchain-epoch-lock.json` (`capture_rustc_commit`).
- `trusted/locks/allowed-features.json` enforces strict schema, disjoint
  admitted vs. banned features, and `register_tool`/`rustc_private` invariants.
- `trusted/locks/rustc-opsem-manifest.json` enforces strict schema,
  `opt_level=0`/`mir_opt_level=0`/`mir_preserve_ub=true`, and target-triple
  coverage against `trusted/lean/foundation-lock.json` distributions.
- `trusted/locks/ring0-policy-ledger.seed.json` is valid duplicate-free JSON
  consistent with `trusted/toolchain-epoch-lock.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tomllib
from typing import Any

SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
SHA40_RE = re.compile(r"^[0-9a-f]{40}$")
SEMVER_RE = re.compile(r"^([0-9]+)\.([0-9]+)\.([0-9]+)$")
RUST_CHANNEL_RE = re.compile(r"^nightly-[0-9]{4}-[0-9]{2}-[0-9]{2}$")
MANIFEST_LINE_RE = re.compile(r"^([0-9a-f]{64})  (\S+)$")
RAW_MIR_VER_RE = re.compile(
    r"^\s*pub\s+const\s+RAW_MIR_SCHEMA_VERSION\s*:\s*u64\s*=\s*([0-9]+)\s*;",
    re.MULTILINE,
)
FLAKE_RUST_DATE_RE = re.compile(r'rustDate\s*=\s*"([0-9]{4}-[0-9]{2}-[0-9]{2})"\s*;')
DOCKERFILE_CAPTURE_NIGHTLY_RE = re.compile(
    r"^\s*ARG\s+CAPTURE_NIGHTLY=(nightly-[0-9]{4}-[0-9]{2}-[0-9]{2})\s*$",
    re.MULTILINE,
)
DOCKERFILE_CAPTURE_COMMIT_RE = re.compile(
    r"^\s*ARG\s+CAPTURE_RUSTC_COMMIT=([0-9a-f]{40})\s*$",
    re.MULTILINE,
)

EXPECTED_VERDICT_LOCK_PATHS = (
    "trusted/toolchain-epoch-lock.json",
    "trusted/locks/allowed-features.json",
    "trusted/locks/rustc-opsem-manifest.json",
    "trusted/locks/lean-foundations.lock.json",
    "trusted/locks/cartridges.lock.json",
)

ALLOWED_EPOCH_KEYS = frozenset({
    "schema_version",
    "core_version",
    "min_supported_core_version",
    "raw_mir_wire_version",
    "capture_rustc_commit",
    "capture_rustc_channel",
    "lean_miri_commit",
    "lean_miri_rustc_commit",
    "rust_reference_commit",
    "minirust_commit",
    "miri_oracle_commit",
    "allowed_dialect_deltas",
    "cpp_reference",
})

FORBIDDEN_SEALED_SUFFIXES = (".rs", ".c", ".h")
FORBIDDEN_SEALED_PATHS = frozenset({
    "Cargo.lock",
    "flake.lock",
    "trusted/locks/ring0-policy-ledger.seed.json",
})


ALLOWED_LEAN_FOUNDATIONS_KEYS = frozenset({
    "schema_version",
    "reference_lean_id",
    "init_modules",
    "foundations",
    "admitted_history",
})

ALLOWED_FOUNDATION_ENTRY_KEYS = frozenset({
    "lean_version",
    "lean_commit",
    "legacy_foundation_lock_sha256",
    "distributions",
    "permitted_axioms",
    "wf_nat_pins",
    "decls",
})

EXPECTED_OVERFLOW_CHECKS_POLICY = "explicit_checked_or_wrapping_mir"
EXPECTED_UB_CHECKS_POLICY = "preserved_in_mir"


def _is_exact_int(val: Any, expected: int) -> bool:
    """Return True iff `val` is an exact `int` (not `bool`) equal to `expected`."""
    return type(val) is int and val == expected


def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate JSON key `{k}`")
        out[k] = v
    return out


def _read_regular_bytes(repo_root: Path, rel_path: str) -> bytes:
    if (
        not rel_path
        or rel_path.startswith("/")
        or rel_path.endswith("/")
        or "\\" in rel_path
        or "\x00" in rel_path
    ):
        raise ValueError(f"{rel_path!r}: must be a normalized relative path")
    parts = rel_path.split("/")
    if any(seg in ("", ".", "..") for seg in parts):
        raise ValueError(f"{rel_path!r}: invalid path segment")

    cur = repo_root
    for seg in parts:
        cur = cur / seg
        if cur.is_symlink():
            raise ValueError(f"{rel_path}: symlinks are forbidden (at `{cur}`)")

    resolved_root = repo_root.resolve()
    resolved_path = cur.resolve()
    if not resolved_path.is_relative_to(resolved_root):
        raise ValueError(f"{rel_path}: path escapes repository root")
    if not cur.is_file():
        raise ValueError(f"{rel_path}: missing regular file")
    return cur.read_bytes()


def _reject_nonfinite_json(token: str) -> Any:
    raise ValueError(f"non-finite JSON constant `{token}` is forbidden")


def _load_json(repo_root: Path, rel_path: str) -> Any:
    raw = _read_regular_bytes(repo_root, rel_path).decode("utf-8")
    return json.loads(
        raw,
        object_pairs_hook=_no_duplicate_keys,
        parse_constant=_reject_nonfinite_json,
    )


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _parse_semver(val: Any) -> tuple[int, int, int] | None:
    if not isinstance(val, str):
        return None
    m = SEMVER_RE.fullmatch(val)
    if not m:
        return None
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)))


def _parse_sha256_manifest(
    repo_root: Path, rel_path: str
) -> tuple[list[tuple[str, str]], list[str]]:
    errors: list[str] = []
    entries: list[tuple[str, str]] = []
    try:
        text = _read_regular_bytes(repo_root, rel_path).decode("utf-8")
    except ValueError as exc:
        return entries, [str(exc)]

    if "\r" in text:
        return entries, [f"{rel_path}: CR line endings are forbidden"]

    seen: set[str] = set()
    for lineno, line in enumerate(text.split("\n"), start=1):
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        m = MANIFEST_LINE_RE.fullmatch(line)
        if not m:
            errors.append(f"{rel_path}:{lineno}: malformed sha256sum entry")
            continue
        digest, target = m.group(1), m.group(2)
        if target in seen:
            errors.append(f"{rel_path}:{lineno}: duplicate path `{target}`")
            continue
        seen.add(target)
        entries.append((digest, target))
    return entries, errors


def _extract_lean_tag(lean_toolchain_text: str) -> str:
    line = lean_toolchain_text.strip()
    if ":" not in line:
        raise ValueError(
            f"trusted/lean/lean-toolchain missing `:` tag separator: {line!r}"
        )
    return line.rsplit(":", 1)[1].strip()


def validate_verdict_locks(repo_root: Path) -> list[str]:
    """Validate two-root verdict locks and upstream pin alignment."""
    errors: list[str] = []

    # 1. Verify `trusted/locks/verdict-locks.sha256` entries and digests.
    v_entries, v_errs = _parse_sha256_manifest(
        repo_root, "trusted/locks/verdict-locks.sha256"
    )
    errors.extend(v_errs)
    v_paths = [p for _, p in v_entries]
    expected_set = set(EXPECTED_VERDICT_LOCK_PATHS)
    for digest, target in v_entries:
        if target in FORBIDDEN_SEALED_PATHS or target.endswith(
            FORBIDDEN_SEALED_SUFFIXES
        ):
            errors.append(
                f"trusted/locks/verdict-locks.sha256: forbidden sealed path `{target}`"
            )
            continue
        if target not in expected_set:
            errors.append(
                f"trusted/locks/verdict-locks.sha256: unexpected sealed path `{target}`"
            )
            continue
        try:
            actual = _sha256_bytes(_read_regular_bytes(repo_root, target))
        except ValueError as exc:
            errors.append(str(exc))
            continue
        if actual != digest:
            errors.append(
                f"trusted/locks/verdict-locks.sha256: digest mismatch for `{target}` "
                f"(manifest={digest}, actual={actual})"
            )

    if tuple(v_paths) != EXPECTED_VERDICT_LOCK_PATHS:
        errors.append(
            "trusted/locks/verdict-locks.sha256: expected exact paths "
            f"{list(EXPECTED_VERDICT_LOCK_PATHS)}, got {v_paths}"
        )

    # 2. Verify `trusted/root-manifest.sha256` does not seal Ring-0 sources or
    #    the policy ledger seed.
    r_entries, r_errs = _parse_sha256_manifest(
        repo_root, "trusted/root-manifest.sha256"
    )
    errors.extend(r_errs)
    for _, target in r_entries:
        if target == "trusted/locks/ring0-policy-ledger.seed.json" or target.endswith(
            FORBIDDEN_SEALED_SUFFIXES
        ):
            errors.append(
                f"trusted/root-manifest.sha256: forbidden sealed path `{target}`"
            )

    # Load JSON files for cross-validation.
    required_json = {
        "epoch": "trusted/toolchain-epoch-lock.json",
        "allowed_features": "trusted/locks/allowed-features.json",
        "opsem": "trusted/locks/rustc-opsem-manifest.json",
        "lean_foundations": "trusted/locks/lean-foundations.lock.json",
        "cartridges": "trusted/locks/cartridges.lock.json",
        "ledger": "trusted/locks/ring0-policy-ledger.seed.json",
        "foundation_legacy": "trusted/lean/foundation-lock.json",
        "miri_pin": "ci/miri_oracle_pin.json",
        "minirust_pin": "vendor/minirust/UPSTREAM_PIN.json",
        "lean_miri_pin": "vendor/lean-miri/UPSTREAM_PIN.json",
    }
    loaded: dict[str, dict[str, Any]] = {}
    for key, rel in required_json.items():
        try:
            parsed = _load_json(repo_root, rel)
        except (ValueError, UnicodeDecodeError) as exc:
            errors.append(f"{rel}: failed to parse JSON: {exc}")
            continue
        if not isinstance(parsed, dict):
            errors.append(f"{rel}: root JSON value must be an object")
            continue
        loaded[key] = parsed

    try:
        lean_tc_text = _read_regular_bytes(
            repo_root, "trusted/lean/lean-toolchain"
        ).decode("utf-8").strip()
        expected_lean_tag = _extract_lean_tag(lean_tc_text)
    except (ValueError, UnicodeDecodeError) as exc:
        errors.append(str(exc))
        lean_tc_text = ""
        expected_lean_tag = None

    try:
        legacy_foundation_sha = _sha256_bytes(
            _read_regular_bytes(repo_root, "trusted/lean/foundation-lock.json")
        )
    except ValueError as exc:
        errors.append(str(exc))
        legacy_foundation_sha = None

    try:
        core_cargo = tomllib.loads(
            _read_regular_bytes(
                repo_root, "trusted/core-verified/Cargo.toml"
            ).decode("utf-8")
        )
        expected_core_ver = core_cargo.get("package", {}).get("version")
    except (ValueError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        errors.append(f"trusted/core-verified/Cargo.toml: {exc}")
        expected_core_ver = None

    try:
        mir_ir_src = _read_regular_bytes(
            repo_root, "trusted/mir-ir/src/lib.rs"
        ).decode("utf-8")
        m_ver = RAW_MIR_VER_RE.search(mir_ir_src)
        expected_raw_mir_ver = int(m_ver.group(1)) if m_ver else None
        if expected_raw_mir_ver is None:
            errors.append(
                "trusted/mir-ir/src/lib.rs: missing `pub const RAW_MIR_SCHEMA_VERSION`"
            )
    except (ValueError, UnicodeDecodeError) as exc:
        errors.append(f"trusted/mir-ir/src/lib.rs: {exc}")
        expected_raw_mir_ver = None

    try:
        flake_src = _read_regular_bytes(repo_root, "flake.nix").decode("utf-8")
        m_date = FLAKE_RUST_DATE_RE.search(flake_src)
        expected_flake_channel = (
            f"nightly-{m_date.group(1)}" if m_date else None
        )
        if expected_flake_channel is None:
            errors.append("flake.nix: missing `rustDate = \"YYYY-MM-DD\";`")
    except (ValueError, UnicodeDecodeError) as exc:
        errors.append(f"flake.nix: {exc}")
        expected_flake_channel = None

    try:
        verify_df_src = _read_regular_bytes(
            repo_root, "ci/docker/anneal-verify.Dockerfile"
        ).decode("utf-8")
        m_df_nightly = DOCKERFILE_CAPTURE_NIGHTLY_RE.search(verify_df_src)
        expected_df_channel = m_df_nightly.group(1) if m_df_nightly else None
        if expected_df_channel is None:
            errors.append(
                "ci/docker/anneal-verify.Dockerfile: "
                "missing `ARG CAPTURE_NIGHTLY=nightly-YYYY-MM-DD`"
            )
        m_df_commit = DOCKERFILE_CAPTURE_COMMIT_RE.search(verify_df_src)
        expected_df_commit = m_df_commit.group(1) if m_df_commit else None
        if expected_df_commit is None:
            errors.append(
                "ci/docker/anneal-verify.Dockerfile: "
                "missing `ARG CAPTURE_RUSTC_COMMIT=<40-hex-sha>`"
            )
    except (ValueError, UnicodeDecodeError) as exc:
        errors.append(f"ci/docker/anneal-verify.Dockerfile: {exc}")
        expected_df_channel = None
        expected_df_commit = None

    try:
        mir_sem_src = _read_regular_bytes(
            repo_root, "trusted/lean/Trusted/MirSemantics.lean"
        ).decode("utf-8")
    except (ValueError, UnicodeDecodeError) as exc:
        errors.append(f"trusted/lean/Trusted/MirSemantics.lean: {exc}")
        mir_sem_src = ""

    if len(loaded) != len(required_json):
        return errors

    epoch = loaded["epoch"]
    allowed = loaded["allowed_features"]
    opsem = loaded["opsem"]
    lean_f = loaded["lean_foundations"]
    cartridges = loaded["cartridges"]
    ledger = loaded["ledger"]
    legacy_f = loaded["foundation_legacy"]
    miri_pin = loaded["miri_pin"]
    minirust_pin = loaded["minirust_pin"]
    lean_miri_pin = loaded["lean_miri_pin"]

    # 3. Cross-validate `trusted/locks/lean-foundations.lock.json`.
    if set(lean_f.keys()) != ALLOWED_LEAN_FOUNDATIONS_KEYS:
        errors.append(
            "trusted/locks/lean-foundations.lock.json: key set mismatch "
            f"(got {sorted(lean_f.keys())})"
        )
    if not _is_exact_int(lean_f.get("schema_version"), 1):
        errors.append(
            "trusted/locks/lean-foundations.lock.json: `schema_version` must be integer 1"
        )
    if not isinstance(lean_f.get("admitted_history"), list):
        errors.append(
            "trusted/locks/lean-foundations.lock.json: `admitted_history` must be a list"
        )
    ref_lean = lean_f.get("reference_lean_id")
    if not isinstance(ref_lean, str) or not ref_lean:
        errors.append(
            "trusted/locks/lean-foundations.lock.json: `reference_lean_id` must be a non-empty string"
        )
    elif expected_lean_tag is not None and ref_lean != expected_lean_tag:
        errors.append(
            "trusted/locks/lean-foundations.lock.json: `reference_lean_id` "
            f"({ref_lean!r}) != trusted/lean/lean-toolchain ({expected_lean_tag!r})"
        )
    if lean_tc_text and lean_miri_pin.get("build_lean_toolchain") != lean_tc_text:
        errors.append(
            "vendor/lean-miri/UPSTREAM_PIN.json: `build_lean_toolchain` "
            f"({lean_miri_pin.get('build_lean_toolchain')!r}) != "
            f"trusted/lean/lean-toolchain ({lean_tc_text!r})"
        )
    foundations_map = lean_f.get("foundations")
    if not isinstance(foundations_map, dict) or not isinstance(ref_lean, str) or ref_lean not in foundations_map:
        errors.append(
            "trusted/locks/lean-foundations.lock.json: missing `foundations`"
            f" entry for {ref_lean!r}"
        )
    else:
        for fk, fv in foundations_map.items():
            if not isinstance(fk, str) or not fk:
                errors.append(
                    "trusted/locks/lean-foundations.lock.json: `foundations` keys must be non-empty strings"
                )
            if not isinstance(fv, dict) or set(fv.keys()) != ALLOWED_FOUNDATION_ENTRY_KEYS:
                errors.append(
                    f"trusted/locks/lean-foundations.lock.json: `foundations[{fk!r}]` "
                    "must be an object with exact schema keys"
                )
        ref_entry = foundations_map[ref_lean]
        if not isinstance(ref_entry, dict):
            errors.append(
                f"trusted/locks/lean-foundations.lock.json: `foundations[{ref_lean!r}]` must be an object"
            )
        else:
            lean_ver = ref_entry.get("lean_version")
            lean_commit = ref_entry.get("lean_commit")
            if not isinstance(lean_ver, str) or lean_ver != ref_lean.lstrip("v"):
                errors.append(
                    "trusted/locks/lean-foundations.lock.json: `lean_version` "
                    f"({lean_ver!r}) does not match `reference_lean_id` ({ref_lean!r})"
                )
            if not isinstance(lean_commit, str) or not SHA40_RE.fullmatch(lean_commit):
                errors.append(
                    "trusted/locks/lean-foundations.lock.json: `lean_commit` must be "
                    f"a 40-hex SHA, got {lean_commit!r}"
                )
            if (
                legacy_foundation_sha is not None
                and ref_entry.get("legacy_foundation_lock_sha256")
                != legacy_foundation_sha
            ):
                errors.append(
                    "trusted/locks/lean-foundations.lock.json: "
                    "`legacy_foundation_lock_sha256` does not match "
                    "trusted/lean/foundation-lock.json"
                )
            legacy_graph = legacy_f.get("graph")
            expected_modules = (
                sorted(legacy_graph.keys())
                if isinstance(legacy_graph, dict)
                else None
            )
            if expected_modules is None or lean_f.get("init_modules") != expected_modules:
                errors.append(
                    "trusted/locks/lean-foundations.lock.json: `init_modules` "
                    "diverges from trusted/lean/foundation-lock.json `graph`"
                )
            dists = ref_entry.get("distributions")
            legacy_dists = legacy_f.get("distributions")
            if not isinstance(dists, dict) or dists != legacy_dists:
                errors.append(
                    "trusted/locks/lean-foundations.lock.json: `distributions` "
                    "diverges from trusted/lean/foundation-lock.json"
                )
            elif isinstance(lean_ver, str) and isinstance(lean_commit, str):
                for dist_key in dists:
                    if not isinstance(dist_key, str) or (
                        f"version {lean_ver}," not in dist_key
                        or f"commit {lean_commit}," not in dist_key
                    ):
                        errors.append(
                            "trusted/locks/lean-foundations.lock.json: distribution "
                            f"key {dist_key!r} does not match lean_version={lean_ver!r} "
                            f"and lean_commit={lean_commit!r}"
                        )
            legacy_axioms = legacy_f.get("axioms")
            if isinstance(legacy_axioms, list) and all(
                isinstance(ax, list) and ax and isinstance(ax[0], str)
                for ax in legacy_axioms
            ):
                expected_axioms = sorted(ax[0] for ax in legacy_axioms)
            else:
                expected_axioms = None
            if expected_axioms is None or ref_entry.get("permitted_axioms") != expected_axioms:
                errors.append(
                    "trusted/locks/lean-foundations.lock.json: `permitted_axioms` "
                    "diverges from trusted/lean/foundation-lock.json `axioms`"
                )
            wf_pins = ref_entry.get("wf_nat_pins")
            if (
                not isinstance(wf_pins, list)
                or not wf_pins
                or not all(
                    isinstance(p, str) and p.startswith("Nat.") for p in wf_pins
                )
                or wf_pins != sorted(set(wf_pins))
            ):
                errors.append(
                    "trusted/locks/lean-foundations.lock.json: `wf_nat_pins` must "
                    "be a non-empty sorted unique list of `Nat.*` names"
                )
            decls_map = ref_entry.get("decls")
            if not isinstance(decls_map, dict) or not all(
                isinstance(k, str)
                and k
                and isinstance(v, str)
                and SHA256_RE.fullmatch(v)
                for k, v in decls_map.items()
            ):
                errors.append(
                    "trusted/locks/lean-foundations.lock.json: `decls` must map "
                    "non-empty declaration names to 64-hex SHA-256 digests"
                )

    # 4. Cross-validate every pin in `trusted/toolchain-epoch-lock.json`.
    extra_epoch = sorted(set(epoch.keys()) - ALLOWED_EPOCH_KEYS)
    missing_epoch = sorted(ALLOWED_EPOCH_KEYS - set(epoch.keys()))
    if extra_epoch:
        errors.append(
            f"trusted/toolchain-epoch-lock.json: unexpected keys {extra_epoch}"
        )
    if missing_epoch:
        errors.append(
            f"trusted/toolchain-epoch-lock.json: missing keys {missing_epoch}"
        )
    if not _is_exact_int(epoch.get("schema_version"), 1):
        errors.append(
            "trusted/toolchain-epoch-lock.json: `schema_version` must be integer 1"
        )
    core_ver_tuple = _parse_semver(epoch.get("core_version"))
    min_core_tuple = _parse_semver(epoch.get("min_supported_core_version"))
    if core_ver_tuple is None:
        errors.append(
            "trusted/toolchain-epoch-lock.json: invalid `core_version`"
        )
    elif expected_core_ver is not None and epoch.get("core_version") != expected_core_ver:
        errors.append(
            "trusted/toolchain-epoch-lock.json: `core_version` "
            f"({epoch.get('core_version')!r}) != trusted/core-verified/Cargo.toml "
            f"({expected_core_ver!r})"
        )
    if min_core_tuple is None or (
        core_ver_tuple is not None and min_core_tuple > core_ver_tuple
    ):
        errors.append(
            "trusted/toolchain-epoch-lock.json: `min_supported_core_version` "
            "must be valid semver <= `core_version`"
        )
    if (
        expected_raw_mir_ver is not None
        and not _is_exact_int(
            epoch.get("raw_mir_wire_version"), expected_raw_mir_ver
        )
    ):
        errors.append(
            "trusted/toolchain-epoch-lock.json: `raw_mir_wire_version` "
            f"({epoch.get('raw_mir_wire_version')!r}) != "
            f"trusted/mir-ir/src/lib.rs RAW_MIR_SCHEMA_VERSION ({expected_raw_mir_ver!r})"
        )

    commit_checks = [
        (
            "capture_rustc_commit",
            miri_pin.get("rustc_commit"),
            "ci/miri_oracle_pin.json:rustc_commit",
        ),
        (
            "miri_oracle_commit",
            miri_pin.get("miri_commit"),
            "ci/miri_oracle_pin.json:miri_commit",
        ),
        (
            "minirust_commit",
            minirust_pin.get("commit"),
            "vendor/minirust/UPSTREAM_PIN.json:commit",
        ),
        (
            "lean_miri_commit",
            lean_miri_pin.get("commit"),
            "vendor/lean-miri/UPSTREAM_PIN.json:commit",
        ),
    ]
    if expected_df_commit is not None:
        commit_checks.append((
            "capture_rustc_commit",
            expected_df_commit,
            "ci/docker/anneal-verify.Dockerfile:CAPTURE_RUSTC_COMMIT",
        ))
    for field, expected_val, src in commit_checks:
        actual_val = epoch.get(field)
        if not isinstance(actual_val, str) or not SHA40_RE.fullmatch(actual_val):
            errors.append(
                f"trusted/toolchain-epoch-lock.json: `{field}` must be a "
                f"40-hex SHA, got {actual_val!r}"
            )
        if not isinstance(expected_val, str) or not SHA40_RE.fullmatch(
            expected_val
        ):
            errors.append(
                f"{src}: expected a valid 40-hex SHA, got {expected_val!r}"
            )
        elif actual_val != expected_val:
            errors.append(
                f"trusted/toolchain-epoch-lock.json: `{field}` ({actual_val!r}) "
                f"!= {src} ({expected_val!r})"
            )

    channel_checks = [
        (
            miri_pin.get("rustc_toolchain_channel"),
            "ci/miri_oracle_pin.json:rustc_toolchain_channel",
        ),
    ]
    if expected_flake_channel is not None:
        channel_checks.append((expected_flake_channel, "flake.nix:rustDate"))
    if expected_df_channel is not None:
        channel_checks.append((
            expected_df_channel,
            "ci/docker/anneal-verify.Dockerfile:CAPTURE_NIGHTLY",
        ))
    actual_channel = epoch.get("capture_rustc_channel")
    if (
        not isinstance(actual_channel, str)
        or not RUST_CHANNEL_RE.fullmatch(actual_channel)
    ):
        errors.append(
            "trusted/toolchain-epoch-lock.json: `capture_rustc_channel` "
            f"must match `nightly-YYYY-MM-DD`, got {actual_channel!r}"
        )
    for expected_val, src in channel_checks:
        if (
            not isinstance(expected_val, str)
            or not RUST_CHANNEL_RE.fullmatch(expected_val)
        ):
            errors.append(
                f"{src}: expected `nightly-YYYY-MM-DD`, got {expected_val!r}"
            )
        elif actual_channel != expected_val:
            errors.append(
                "trusted/toolchain-epoch-lock.json: `capture_rustc_channel` "
                f"({actual_channel!r}) != {src} ({expected_val!r})"
            )

    for sem_field in ("lean_miri_rustc_commit", "rust_reference_commit"):
        val = epoch.get(sem_field)
        if not isinstance(val, str) or not SHA40_RE.fullmatch(val):
            errors.append(
                f"trusted/toolchain-epoch-lock.json: `{sem_field}` must be "
                f"a 40-hex SHA, got {val!r}"
            )
        elif mir_sem_src and val not in mir_sem_src:
            errors.append(
                f"trusted/toolchain-epoch-lock.json: `{sem_field}` ({val!r}) "
                "is not cited in trusted/lean/Trusted/MirSemantics.lean"
            )

    deltas = epoch.get("allowed_dialect_deltas")
    if not isinstance(deltas, list) or not all(isinstance(d, str) for d in deltas):
        errors.append(
            "trusted/toolchain-epoch-lock.json: `allowed_dialect_deltas` must "
            "be a list of strings"
        )
    cpp_ref = epoch.get("cpp_reference")
    if cpp_ref is not None and not isinstance(cpp_ref, dict):
        errors.append(
            "trusted/toolchain-epoch-lock.json: `cpp_reference` must be null "
            "or a JSON object"
        )

    # 5. Cross-validate `trusted/locks/cartridges.lock.json` alignment.
    if cartridges.get("reference_lean_id") != ref_lean:
        errors.append(
            "trusted/locks/cartridges.lock.json: `reference_lean_id` "
            f"({cartridges.get('reference_lean_id')!r}) != "
            f"lean-foundations.lock.json ({ref_lean!r})"
        )
    if cartridges.get("polarized_bridge_rustc_commit") != epoch.get(
        "capture_rustc_commit"
    ):
        errors.append(
            "trusted/locks/cartridges.lock.json: "
            "`polarized_bridge_rustc_commit` != "
            "toolchain-epoch-lock.json `capture_rustc_commit`"
        )

    # 6. Validate `allowed-features.json`, `rustc-opsem-manifest.json`, and
    #    `ring0-policy-ledger.seed.json`.
    allowed_keys = {
        "schema_version",
        "default_normal_allowlist",
        "admitted_operator_features",
        "hard_banned_features",
        "admitted_history",
    }
    if set(allowed.keys()) != allowed_keys:
        errors.append(
            "trusted/locks/allowed-features.json: key set mismatch "
            f"(got {sorted(allowed.keys())})"
        )
    if not _is_exact_int(allowed.get("schema_version"), 1):
        errors.append(
            "trusted/locks/allowed-features.json: `schema_version` must be integer 1"
        )
    feat_re = re.compile(r"^[a-z][a-z0-9_]{0,63}$")
    feat_sets: dict[str, set[str]] = {}
    for list_key in (
        "default_normal_allowlist",
        "admitted_operator_features",
        "hard_banned_features",
    ):
        vals = allowed.get(list_key)
        if (
            not isinstance(vals, list)
            or not all(isinstance(x, str) and feat_re.fullmatch(x) for x in vals)
            or vals != sorted(set(vals))
        ):
            errors.append(
                f"trusted/locks/allowed-features.json: `{list_key}` must be a "
                "sorted unique list of Rust feature identifiers"
            )
            feat_sets[list_key] = set()
        else:
            feat_sets[list_key] = set(vals)
    if not isinstance(allowed.get("admitted_history"), list):
        errors.append(
            "trusted/locks/allowed-features.json: `admitted_history` must be a list"
        )
    normal_feats = feat_sets["default_normal_allowlist"]
    op_feats = feat_sets["admitted_operator_features"]
    banned_feats = feat_sets["hard_banned_features"]
    overlap = sorted((normal_feats | op_feats) & banned_feats)
    if overlap:
        errors.append(
            "trusted/locks/allowed-features.json: overlap between admitted "
            f"and hard_banned_features: {overlap}"
        )
    if "register_tool" not in op_feats:
        errors.append(
            "trusted/locks/allowed-features.json: `admitted_operator_features` "
            "must include `register_tool`"
        )
    if "rustc_private" not in banned_feats:
        errors.append(
            "trusted/locks/allowed-features.json: `hard_banned_features` must "
            "include `rustc_private`"
        )

    opsem_keys = {
        "schema_version",
        "omega_partition",
        "required_capture_opts",
        "overflow_checks_policy",
        "ub_checks_policy",
        "panic_strategies",
        "admitted_target_triples",
    }
    if set(opsem.keys()) != opsem_keys:
        errors.append(
            "trusted/locks/rustc-opsem-manifest.json: key set mismatch "
            f"(got {sorted(opsem.keys())})"
        )
    if not _is_exact_int(opsem.get("schema_version"), 1):
        errors.append(
            "trusted/locks/rustc-opsem-manifest.json: `schema_version` must be integer 1"
        )
    if opsem.get("omega_partition") != "in":
        errors.append(
            "trusted/locks/rustc-opsem-manifest.json: `omega_partition` must be 'in'"
        )
    cap_opts = opsem.get("required_capture_opts")
    if (
        not isinstance(cap_opts, dict)
        or set(cap_opts.keys()) != {"opt_level", "mir_opt_level", "mir_preserve_ub"}
        or not _is_exact_int(cap_opts.get("opt_level"), 0)
        or not _is_exact_int(cap_opts.get("mir_opt_level"), 0)
        or cap_opts.get("mir_preserve_ub") is not True
    ):
        errors.append(
            "trusted/locks/rustc-opsem-manifest.json: `required_capture_opts` "
            "must enforce opt_level=0, mir_opt_level=0, mir_preserve_ub=true"
        )
    if opsem.get("overflow_checks_policy") != EXPECTED_OVERFLOW_CHECKS_POLICY:
        errors.append(
            "trusted/locks/rustc-opsem-manifest.json: `overflow_checks_policy` "
            f"must be {EXPECTED_OVERFLOW_CHECKS_POLICY!r}"
        )
    if opsem.get("ub_checks_policy") != EXPECTED_UB_CHECKS_POLICY:
        errors.append(
            "trusted/locks/rustc-opsem-manifest.json: `ub_checks_policy` "
            f"must be {EXPECTED_UB_CHECKS_POLICY!r}"
        )
    if opsem.get("panic_strategies") != ["abort", "unwind"]:
        errors.append(
            "trusted/locks/rustc-opsem-manifest.json: `panic_strategies` must "
            "be ['abort', 'unwind']"
        )
    triples = opsem.get("admitted_target_triples")
    if (
        not isinstance(triples, list)
        or not triples
        or not all(isinstance(t, str) and t for t in triples)
        or len(triples) != len(set(triples))
    ):
        errors.append(
            "trusted/locks/rustc-opsem-manifest.json: `admitted_target_triples` "
            "must be a non-empty unique list of target triples"
        )
    else:
        # Ensure every distribution architecture in `foundation-lock.json` maps
        # to an admitted Rust target triple.
        legacy_dists_map = legacy_f.get("distributions")
        dist_keys_str = (
            " ".join(str(k) for k in legacy_dists_map.keys())
            if isinstance(legacy_dists_map, dict)
            else ""
        )
        expected_triples = []
        if "x86_64-unknown-linux-gnu" in dist_keys_str:
            expected_triples.append("x86_64-unknown-linux-gnu")
        if "aarch64-unknown-linux-gnu" in dist_keys_str:
            expected_triples.append("aarch64-unknown-linux-gnu")
        if "x86_64-apple-darwin" in dist_keys_str:
            expected_triples.append("x86_64-apple-darwin")
        if "arm64-apple-darwin" in dist_keys_str:
            expected_triples.append("aarch64-apple-darwin")
        missing_triples = [t for t in expected_triples if t not in triples]
        if missing_triples:
            errors.append(
                "trusted/locks/rustc-opsem-manifest.json: missing distribution "
                f"target triple(s) {missing_triples}"
            )

    if not _is_exact_int(ledger.get("schema_version"), 1):
        errors.append(
            "trusted/locks/ring0-policy-ledger.seed.json: `schema_version` must be integer 1"
        )
    raw_admitted_tc = ledger.get("admitted_toolchains")
    if not isinstance(raw_admitted_tc, list):
        errors.append(
            "trusted/locks/ring0-policy-ledger.seed.json: `admitted_toolchains` must be a list"
        )
        rust_tc_entries = []
    else:
        rust_tc_entries = [
            t
            for t in raw_admitted_tc
            if isinstance(t, dict) and t.get("language") == "rust"
        ]
    if not any(
        t.get("commit") == epoch.get("capture_rustc_commit")
        and t.get("channel_release") == epoch.get("capture_rustc_channel")
        for t in rust_tc_entries
    ):
        errors.append(
            "trusted/locks/ring0-policy-ledger.seed.json: missing Rust "
            "`admitted_toolchains` entry matching toolchain-epoch-lock.json"
        )

    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Cross-validate two-root verdict locks against upstream pins."
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Path to the Anneal repository root.",
    )
    args = parser.parse_args(argv)
    errors = validate_verdict_locks(args.repo_root.resolve())
    if errors:
        for err in errors:
            print(f"error: {err}", file=sys.stderr)
        return 1
    print(
        f"ok: verdict locks verified ({len(EXPECTED_VERDICT_LOCK_PATHS)} "
        "sealed files aligned with upstream pins)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
