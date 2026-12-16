#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Generate and drift-check `docs/semantics/PROFILE_CARD.md`.

Mechanically extracts pinned revisions, file inventories, `Trusted.MirAst` /
`Trusted.MirModel` constructors, `TrustedBoundary.lean`-enforced Pass 2
`*Claim` definitions, MiniRust theorem lists, and anchor counts from
`trusted/audit/TrustedBoundary.lean`, `trusted/correspondence/`,
`correspondence/`, `trusted/lean/`, `trusted/cargo-anneal/src/trusted_bundle.rs`,
and upstream pin manifests (`vendor/lean-miri/UPSTREAM_PIN.json`,
`vendor/minirust/UPSTREAM_PIN.json`, `ci/miri_oracle_pin.json`).

Curated prose summaries in Sections 2, 3, 5, and 6 (fragment tables, aliasing
status, known divergences, and conservative refinement policy) are maintained
in this generator and guarded by fail-closed source checks (comment-stripped
`borrowTracker := none` verification, `max_unsound_accepts == 0`, and required
witness/bundle theorem presence checks).

Emits a deterministic canonical SHA-256 content hash (`content_sha256`) over
the card's semantic surface and rendered disclosures so downstream out-of-TCB
tools can cite an exact card revision without churning on unrelated proof-body
edits; full per-file source hashes are computed on demand in `--json`
(`source_closure_sha256`).
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

SCHEMA_ID = "anneal-semantics-profile-card/1"
DEFAULT_OUTPUT_REL = "docs/semantics/PROFILE_CARD.md"
REPO_ROOT = Path(__file__).resolve().parent.parent

REQUIRED_EDGE_SEPARATIONS = (
    "conservative_edge1_zero_offset_oob_separation",
    "conservative_edge2_null_zst_deref_separation",
    "conservative_edge3_const_to_mut_cast_separation",
)

REQUIRED_NON_EQUIV_THEOREMS = (
    "not_biFaultEquivV2_encodeProg",
)

REQUIRED_V2_BUNDLE_THEOREMS = (
    "profileV2CanaryDomain_safetyRefinement",
    "profileV2CanaryDomain_biFaultEquiv",
    "profileV2ExtendedDomain_safetyRefinement",
    "profileV2ExtendedDomain_not_biFaultEquiv",
    "profileV2_panic_abort_preserves_callerMem",
    "profileV2_entry_ref_and_provenance_isolation",
)


def _require_regular_file(path: Path, label: str, *, root: Path | None = None) -> bytes:
    """Verify ancestor directories (from `root` if given) and leaf are regular."""
    if root is not None:
        rel = path.relative_to(root)
        cur = root
        for part in rel.parent.parts:
            cur = cur / part
            try:
                pst = cur.lstat()
            except OSError as exc:
                raise ValueError(f"missing {label} parent: {cur} ({exc})") from exc
            if stat.S_ISLNK(pst.st_mode) or not stat.S_ISDIR(pst.st_mode):
                raise ValueError(f"{label} parent must be a regular directory: {cur}")
    try:
        st = path.lstat()
    except OSError as exc:
        raise ValueError(f"missing {label}: {path} ({exc})") from exc
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
        raise ValueError(f"{label} must be a regular file: {path}")
    return path.read_bytes()


def _walk_regular_tree(root: Path, prefix: str, suffix: str | None = None) -> dict[str, str]:
    """Walk `root` without following symlinks and hash matching regular files."""
    try:
        root_st = root.lstat()
    except OSError as exc:
        raise ValueError(f"missing directory {prefix}: {root} ({exc})") from exc
    if stat.S_ISLNK(root_st.st_mode) or not stat.S_ISDIR(root_st.st_mode):
        raise ValueError(f"directory {prefix} must be a regular directory: {root}")

    def _raise_walk_error(err: OSError) -> None:
        raise ValueError(f"cannot traverse directory under {prefix}: {err}") from err

    hashes: dict[str, str] = {}
    for dirpath, dirnames, filenames in os.walk(
        root, followlinks=False, onerror=_raise_walk_error
    ):
        dirnames.sort()
        filenames.sort()
        base = Path(dirpath)
        for name in dirnames:
            entry = base / name
            st = entry.lstat()
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"symlink or non-directory forbidden under {prefix}: {entry}")
        for name in filenames:
            entry = base / name
            st = entry.lstat()
            if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
                raise ValueError(f"symlink or non-regular file forbidden under {prefix}: {entry}")
            rel = f"{prefix}/{entry.relative_to(root).as_posix()}"
            if suffix is None or rel.endswith(suffix):
                hashes[rel] = hashlib.sha256(entry.read_bytes()).hexdigest()
    return dict(sorted(hashes.items()))


def _no_duplicate_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj: dict[str, object] = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate JSON key: {k!r}")
        obj[k] = v
    return obj


def _is_sha256_hex(value: object) -> bool:
    return (
        isinstance(value, str)
        and len(value) == 64
        and all(c in "0123456789abcdefABCDEF" for c in value)
    )


def _extract_string_array(rust_src: str, const_name: str) -> list[str]:
    pattern = re.compile(
        rf"pub const {re.escape(const_name)}:\s*&\[&str\]\s*=\s*&\[(.*?)\];",
        re.DOTALL,
    )
    match = pattern.search(rust_src)
    if match is None:
        raise ValueError(f"could not locate {const_name} in trusted_bundle.rs")
    return re.findall(r'"([^"]+)"', match.group(1))


def _extract_rust_string_const(rust_src: str, const_name: str) -> str:
    pattern = re.compile(
        rf'pub const {re.escape(const_name)}:\s*&str\s*=\s*"((?:[^"\\]|\\.)*)";',
        re.DOTALL,
    )
    match = pattern.search(rust_src)
    if match is None:
        raise ValueError(f"could not locate {const_name} in trusted_bundle.rs")
    return match.group(1)


def _extract_inductive_constructors(lean_src: str, type_name: str) -> list[str]:
    """Extract constructor names declared under `inductive <type_name> where`."""
    lines = _strip_lean_comments(lean_src).splitlines()
    header_re = re.compile(rf"^inductive\s+{re.escape(type_name)}\b.*\bwhere\s*$")
    start_idx: int | None = None
    for idx, line in enumerate(lines):
        if header_re.match(line):
            start_idx = idx + 1
            break
    if start_idx is None:
        raise ValueError(f"could not locate inductive {type_name}")

    ctors: list[str] = []
    for line in lines[start_idx:]:
        stripped = line.strip()
        if not stripped or stripped.startswith("--"):
            continue
        if line[0] != " ":
            if line[0].isspace():
                raise ValueError(
                    f"inductive {type_name}: non-space indentation in constructor block: {line!r}"
                )
            break
        if stripped.startswith("|"):
            # Handle inline multi-constructor lines like `| i8 | i16 | i32`.
            parts = stripped.split("|")[1:]
            for part in parts:
                tok = part.strip().split()[0] if part.strip() else ""
                if not tok or not re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", tok):
                    raise ValueError(
                        f"inductive {type_name}: unparseable constructor entry in {line!r}"
                    )
                ctors.append(tok)
    if not ctors:
        raise ValueError(f"inductive {type_name} declared zero constructors")
    return ctors


_LEAN_DECL_PREFIX = (
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|scoped|local|meta|partial|unsafe)\s+)*"
)
_LEAN_IDENT_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.?!]*)(?:\s|:|\(|\[|\{|$)")


def _extract_lean_decl_names(lean_src: str, keywords: str) -> list[str]:
    """Extract Lean declaration names (supporting dotted and indented headers)."""
    code = _strip_lean_comments(lean_src)
    hdr_re = re.compile(rf"{_LEAN_DECL_PREFIX}(?:{keywords})\s+(.*)$")
    names: list[str] = []
    for line in code.splitlines():
        m = hdr_re.match(line)
        if not m:
            continue
        rest = m.group(1).strip()
        im = _LEAN_IDENT_RE.match(rest)
        if not im:
            raise ValueError(f"could not parse Lean declaration name in line: {line!r}")
        names.append(im.group(1))
    return names


def _extract_lean_defs(lean_src: str, suffix: str) -> list[str]:
    return [n for n in _extract_lean_decl_names(lean_src, "def|abbrev") if n.endswith(suffix)]


def _extract_lean_theorems(lean_src: str) -> list[str]:
    return _extract_lean_decl_names(lean_src, "theorem|lemma")


def _strip_lean_comments(lean_src: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(lean_src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = lean_src[i]
        nxt = lean_src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            else:
                if ch == '"':
                    in_string = False
                i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "'" and i + 2 < n:
            # Skip Lean char literals (`'a'`, `'"'`, `'\n'`) so `'"'` does not
            # open a string literal, without consuming identifier primes (`x'`).
            if nxt == "\\" and i + 3 < n and lean_src[i + 3] == "'":
                out.append(lean_src[i : i + 4])
                i += 4
            elif nxt != "'" and lean_src[i + 2] == "'":
                out.append(lean_src[i : i + 3])
                i += 3
            else:
                out.append(ch)
                i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and lean_src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _extract_lean_def_block(stripped_src: str, def_name: str) -> str:
    """Return the source slice from `def <def_name>` until the next top-level decl."""
    start_re = re.compile(
        rf"{_LEAN_DECL_PREFIX}(?:def|abbrev)\s+{re.escape(def_name)}\b",
        re.M,
    )
    match = start_re.search(stripped_src)
    if not match:
        raise ValueError(f"could not locate Lean def `{def_name}`")
    next_decl_re = re.compile(
        r"^(?:@\[|"
        r"(?:(?:private|protected|public|noncomputable|scoped|local|meta|partial|unsafe)\s+)*"
        r"(?:def|theorem|lemma|structure|inductive|abbrev|instance|class|axiom|opaque|"
        r"namespace|end|section|set_option|open|variable|universe|attribute)\b)",
        re.M,
    )
    end_match = next_decl_re.search(stripped_src, match.end())
    end = end_match.start() if end_match else len(stripped_src)
    return stripped_src[match.start() : end]


def _extract_enforced_correspondence_claims(boundary_src: str) -> list[str]:
    """Extract `Trusted.Correspondence.*` claims enforced by `verifyCorrespondenceClaims`.

    Parses the comment-stripped `verifyCorrespondenceClaims` block in
    `trusted/audit/TrustedBoundary.lean` and extracts every claim passed to
    `requireCorrClaimProof` (both direct calls and `for` tuple entries). Fails
    closed if `requireCorrClaimProof` is absent, called with an unrecognized
    claim argument, or lists duplicate claims.
    """
    stripped = _strip_lean_comments(boundary_src)
    block = _extract_lean_def_block(stripped, "verifyCorrespondenceClaims")
    call_args = re.findall(
        r"\brequireCorrClaimProof\s+env\s+corrLocals\s+([^\s]+)",
        block,
    )
    if not call_args:
        raise ValueError(
            "no `requireCorrClaimProof` calls found in `verifyCorrespondenceClaims` "
            "(trusted/audit/TrustedBoundary.lean)"
        )
    for arg in call_args:
        if arg != "claimName" and not arg.startswith("`Trusted.Correspondence."):
            raise ValueError(
                "unrecognized `requireCorrClaimProof` claim argument in "
                f"`verifyCorrespondenceClaims`: {arg!r}"
            )
    pair_re = re.compile(
        r"`Trusted\.Correspondence\.([A-Za-z_][A-Za-z0-9_'.?!]*)\s*,?\s*"
        r"`Anneal\.MirCorrespondenceProof\.([A-Za-z_][A-Za-z0-9_'.?!]*)"
    )
    claims = [m.group(1) for m in pair_re.finditer(block)]
    if not claims:
        raise ValueError(
            "no enforced `Trusted.Correspondence.*` claims found in "
            "`verifyCorrespondenceClaims` (trusted/audit/TrustedBoundary.lean)"
        )
    seen: set[str] = set()
    dups: list[str] = []
    for c in claims:
        if c in seen:
            dups.append(c)
        seen.add(c)
    if dups:
        raise ValueError(
            "duplicate enforced correspondence claims in "
            f"`verifyCorrespondenceClaims`: {sorted(set(dups))}"
        )
    return sorted(seen)


def _verify_borrow_tracker_disabled(state_src: str, v2_ref_src: str) -> None:
    """Verify in Lean code (not comments) that the reference machine disables borrowTracker."""
    state_code = _strip_lean_comments(state_src)
    v2_code = _strip_lean_comments(v2_ref_src)

    bt_assign_re = re.compile(r"\bborrowTracker\s*:=\s*([^\s,}\)]+)")
    for label, code in (
        ("Trusted/Correspondence/State.lean", state_code),
        ("ProfileV2RefMachine.lean", v2_code),
    ):
        for val in bt_assign_re.findall(code):
            if val not in ("none", "Option.none"):
                raise ValueError(
                    f"expected borrowTracker := none in {label}, found `borrowTracker := {val}`"
                )

    for fn_name in ("mkRefMiriFrame", "mkRefMiriCallFrame", "mkRefMiriStackState"):
        block = _extract_lean_def_block(state_code, fn_name)
        vals = bt_assign_re.findall(block)
        if not vals or any(v not in ("none", "Option.none") for v in vals):
            raise ValueError(
                f"expected `borrowTracker := none` in {fn_name} "
                "(Trusted/Correspondence/State.lean)"
            )

    mk_state_block = _extract_lean_def_block(state_code, "mkRefMiriState")
    if "mkRefMiriStackState" not in mk_state_block:
        raise ValueError(
            "expected `mkRefMiriState` to delegate to `mkRefMiriStackState` "
            "(Trusted/Correspondence/State.lean)"
        )

    init_v2_block = _extract_lean_def_block(v2_code, "initRefStateV2")
    if "mkRefMiriState" not in init_v2_block or "mkRefMiriFrameV2" not in init_v2_block:
        raise ValueError(
            "expected `initRefStateV2` to initialize via `mkRefMiriFrameV2` and `mkRefMiriState` "
            "(ProfileV2RefMachine.lean)"
        )

    frame_v2_block = _extract_lean_def_block(v2_code, "mkRefMiriFrameV2")
    if "mkRefMiriFrame" not in frame_v2_block:
        raise ValueError(
            "expected `mkRefMiriFrameV2` to extend `mkRefMiriFrame` (ProfileV2RefMachine.lean)"
        )
    if re.search(r"\bextra\s*:=", frame_v2_block):
        raise ValueError(
            "`mkRefMiriFrameV2` overrides `extra :=`; update profile card aliasing audit"
        )


def _load_json_object(path: Path, label: str, *, root: Path) -> tuple[dict[str, object], str]:
    raw = _require_regular_file(path, label, root=root)
    digest = hashlib.sha256(raw).hexdigest()
    parsed = json.loads(raw.decode("utf-8"), object_pairs_hook=_no_duplicate_keys)
    if not isinstance(parsed, dict):
        raise ValueError(f"expected JSON object in {label}")
    return parsed, digest


CANDIDATE_LEAN_PATH_RE = re.compile(
    r"^trusted/lean/Trusted/(?!Vetted/|Vetted\.lean$)(?:[A-Za-z][A-Za-z0-9_]*/)*"
    r"[A-Za-z][A-Za-z0-9_]*\.lean$"
)


def _load_candidate_lean_manifest(repo_root: Path, trusted_sources: list[str]) -> list[str]:
    manifest_obj, _ = _load_json_object(
        repo_root / "trusted/lean/candidate-manifest.json",
        "trusted/lean/candidate-manifest.json",
        root=repo_root,
    )
    extra_keys = sorted(set(manifest_obj.keys()) - {"schema_version", "modules"})
    if extra_keys:
        raise ValueError(
            f"unexpected keys in trusted/lean/candidate-manifest.json: {', '.join(extra_keys)}"
        )
    sv = manifest_obj.get("schema_version")
    if isinstance(sv, bool) or sv != 1:
        raise ValueError(
            f"unsupported schema_version in trusted/lean/candidate-manifest.json: {sv!r}"
        )
    raw_modules = manifest_obj.get("modules")
    if not isinstance(raw_modules, list):
        raise ValueError("missing `modules` array in trusted/lean/candidate-manifest.json")
    ring0_set = set(trusted_sources)
    seen: set[str] = set()
    prev: str | None = None
    out: list[str] = []
    for entry in raw_modules:
        if not isinstance(entry, str) or not CANDIDATE_LEAN_PATH_RE.fullmatch(entry):
            raise ValueError(
                f"invalid candidate Lean path in trusted/lean/candidate-manifest.json: {entry!r}"
            )
        if entry in seen:
            raise ValueError(
                f"duplicate candidate Lean path in trusted/lean/candidate-manifest.json: {entry}"
            )
        if prev is not None and entry < prev:
            raise ValueError(
                f"unsorted candidate Lean entry in trusted/lean/candidate-manifest.json: "
                f"{entry} precedes {prev}"
            )
        if entry in ring0_set:
            raise ValueError(
                f"candidate Lean entry overlaps TRUSTED_BUNDLE_SOURCES: {entry}"
            )
        seen.add(entry)
        prev = entry
        out.append(entry)
    return out


def collect_profile_card_data(repo_root: Path) -> dict[str, object]:
    """Read, validate, and hash all semantics profile card inputs."""
    repo_root = repo_root.resolve()

    bundle_src = _require_regular_file(
        repo_root / "trusted/cargo-anneal/src/trusted_bundle.rs",
        "trusted_bundle.rs",
        root=repo_root,
    ).decode("utf-8")
    sysroot_sha = _extract_rust_string_const(
        bundle_src, "LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256"
    )
    if not _is_sha256_hex(sysroot_sha):
        raise ValueError(f"invalid sysroot manifest sha256: {sysroot_sha!r}")

    trusted_sources = _extract_string_array(bundle_src, "TRUSTED_BUNDLE_SOURCES")
    candidate_modules = _load_candidate_lean_manifest(repo_root, trusted_sources)
    expected_trusted_lean = sorted(
        [p for p in trusted_sources if p.startswith("trusted/lean/")] + candidate_modules
    )
    expected_adapters = sorted(_extract_string_array(bundle_src, "CORRESPONDENCE_ADAPTER_PATHS"))
    expected_proofs = sorted(_extract_string_array(bundle_src, "CORRESPONDENCE_PROOF_PATHS"))

    lean_toolchain = _require_regular_file(
        repo_root / "trusted/lean/lean-toolchain",
        "trusted/lean/lean-toolchain",
        root=repo_root,
    ).decode("utf-8").strip()
    if not lean_toolchain:
        raise ValueError("trusted/lean/lean-toolchain must be non-empty")

    # Hash and verify correspondence trees and canonical trusted/lean inventory.
    adapters = _walk_regular_tree(
        repo_root / "trusted/correspondence", "trusted/correspondence", suffix=".lean"
    )
    if list(adapters.keys()) != expected_adapters:
        raise ValueError(
            "correspondence adapter inventory mismatch: "
            f"expected {expected_adapters}, found {list(adapters.keys())}"
        )

    proofs = _walk_regular_tree(repo_root / "correspondence", "correspondence", suffix=".lean")
    if list(proofs.keys()) != expected_proofs:
        raise ValueError(
            "correspondence proof inventory mismatch: "
            f"expected {expected_proofs}, found {list(proofs.keys())}"
        )

    trusted_lean_all = _walk_regular_tree(repo_root / "trusted/lean", "trusted/lean")
    trusted_lean: dict[str, str] = {}
    for rel in expected_trusted_lean:
        if rel not in trusted_lean_all:
            raise ValueError(f"missing canonical trusted/lean source: {rel}")
        trusted_lean[rel] = trusted_lean_all[rel]

    # Validate upstream pin manifests.
    lean_miri_pin, lean_miri_pin_sha = _load_json_object(
        repo_root / "vendor/lean-miri/UPSTREAM_PIN.json",
        "vendor/lean-miri/UPSTREAM_PIN.json",
        root=repo_root,
    )
    for field in ("repository", "commit", "upstream_lean_toolchain", "build_lean_toolchain"):
        if not isinstance(lean_miri_pin.get(field), str) or not lean_miri_pin[field]:
            raise ValueError(f"missing/empty {field} in vendor/lean-miri/UPSTREAM_PIN.json")
    em_closure = lean_miri_pin.get("execution_machine_closure")
    if not isinstance(em_closure, list) or not em_closure:
        raise ValueError("missing execution_machine_closure in vendor/lean-miri/UPSTREAM_PIN.json")
    raw_patched = lean_miri_pin.get("patched_files")
    if not isinstance(raw_patched, list):
        raise ValueError("missing patched_files in vendor/lean-miri/UPSTREAM_PIN.json")
    patched_paths = sorted(
        e["path"]
        for e in raw_patched
        if isinstance(e, dict) and isinstance(e.get("path"), str) and e["path"]
    )
    if len(patched_paths) != len(raw_patched):
        raise ValueError("malformed patched_files in vendor/lean-miri/UPSTREAM_PIN.json")

    minirust_pin, minirust_pin_sha = _load_json_object(
        repo_root / "vendor/minirust/UPSTREAM_PIN.json",
        "vendor/minirust/UPSTREAM_PIN.json",
        root=repo_root,
    )
    for field in ("upstream_repo", "commit", "commit_date"):
        if not isinstance(minirust_pin.get(field), str) or not minirust_pin[field]:
            raise ValueError(f"missing/empty {field} in vendor/minirust/UPSTREAM_PIN.json")
    for sha_field in ("tarball_sha256", "manifest_sha256"):
        if not _is_sha256_hex(minirust_pin.get(sha_field)):
            raise ValueError(f"invalid {sha_field} in vendor/minirust/UPSTREAM_PIN.json")
    mr_file_count = minirust_pin.get("file_count")
    if isinstance(mr_file_count, bool) or not isinstance(mr_file_count, int) or mr_file_count <= 0:
        raise ValueError("invalid file_count in vendor/minirust/UPSTREAM_PIN.json")

    miri_oracle_pin, miri_oracle_pin_sha = _load_json_object(
        repo_root / "ci/miri_oracle_pin.json",
        "ci/miri_oracle_pin.json",
        root=repo_root,
    )
    for field in ("upstream_repo", "miri_commit", "rustc_toolchain_channel", "rustc_commit", "target"):
        if not isinstance(miri_oracle_pin.get(field), str) or not miri_oracle_pin[field]:
            raise ValueError(f"missing/empty {field} in ci/miri_oracle_pin.json")
    for int_field in (
        "expected_file_count",
        "expected_unit_count",
        "max_unsound_accepts",
        "min_caught_ub",
    ):
        val = miri_oracle_pin.get(int_field)
        if isinstance(val, bool) or not isinstance(val, int) or val < 0:
            raise ValueError(f"invalid {int_field} in ci/miri_oracle_pin.json")
    tier_b_counts = miri_oracle_pin.get("tier_b_min_counts")
    if not isinstance(tier_b_counts, dict) or not tier_b_counts:
        raise ValueError("missing tier_b_min_counts in ci/miri_oracle_pin.json")
    for k, v in tier_b_counts.items():
        if not isinstance(k, str) or not k or isinstance(v, bool) or not isinstance(v, int) or v < 0:
            raise ValueError(
                f"invalid tier_b_min_counts entry {k!r}: {v!r} in ci/miri_oracle_pin.json"
            )

    # Extract correspondence claims and cross-check against the Pass-2 lock
    # list enforced in `trusted/audit/TrustedBoundary.lean` so draft or helper
    # `*Claim` definitions cannot be misreported as locked.
    corr_src = _require_regular_file(
        repo_root / "trusted/correspondence/Trusted/Correspondence.lean",
        "Trusted/Correspondence.lean",
        root=repo_root,
    ).decode("utf-8")
    defined_claims = _extract_lean_defs(corr_src, "Claim")
    if not defined_claims:
        raise ValueError("no *Claim definitions found in Trusted/Correspondence.lean")

    boundary_bytes = _require_regular_file(
        repo_root / "trusted/audit/TrustedBoundary.lean",
        "trusted/audit/TrustedBoundary.lean",
        root=repo_root,
    )
    boundary_hasher = hashlib.sha256()
    boundary_hasher.update(boundary_bytes)
    boundary_texts = [boundary_bytes.decode("utf-8")]
    tb_sub_dir = repo_root / "trusted/audit/TrustedBoundary"
    has_tb_const = "pub const TRUSTED_BOUNDARY_SUBMODULES" in bundle_src
    expected_tb_subs = (
        sorted(_extract_string_array(bundle_src, "TRUSTED_BOUNDARY_SUBMODULES"))
        if has_tb_const
        else []
    )
    if tb_sub_dir.is_symlink():
        raise ValueError("trusted/audit/TrustedBoundary must not be a symlink")
    if tb_sub_dir.exists() and not tb_sub_dir.is_dir():
        raise ValueError("trusted/audit/TrustedBoundary must be a regular directory")
    if tb_sub_dir.is_dir() or expected_tb_subs:
        if not tb_sub_dir.is_dir():
            raise ValueError(
                "trusted/audit/TrustedBoundary directory missing for TRUSTED_BOUNDARY_SUBMODULES"
            )
        if not has_tb_const:
            raise ValueError(
                "trusted/audit/TrustedBoundary exists without "
                "TRUSTED_BOUNDARY_SUBMODULES in trusted_bundle.rs"
            )
        actual_tb_subs: list[str] = []
        for entry in sorted(tb_sub_dir.iterdir()):
            rel_sub = entry.relative_to(repo_root).as_posix()
            if entry.is_symlink() or not entry.is_file():
                raise ValueError(f"non-regular or symlinked inspector submodule: {rel_sub}")
            actual_tb_subs.append(rel_sub)
        if actual_tb_subs != expected_tb_subs:
            raise ValueError(
                "TrustedBoundary submodule inventory mismatch: "
                f"expected {expected_tb_subs}, found {actual_tb_subs}"
            )
        for rel_sub in expected_tb_subs:
            sub_bytes = _require_regular_file(repo_root / rel_sub, rel_sub, root=repo_root)
            boundary_hasher.update(rel_sub.encode("utf-8"))
            boundary_hasher.update(b"\0")
            boundary_hasher.update(sub_bytes)
            boundary_texts.append(sub_bytes.decode("utf-8"))
    boundary_sha = boundary_hasher.hexdigest()
    enforced_claims = _extract_enforced_correspondence_claims("\n".join(boundary_texts))
    unlocked_claims = sorted(set(defined_claims) - set(enforced_claims))
    missing_claim_defs = sorted(set(enforced_claims) - set(defined_claims))
    if unlocked_claims or missing_claim_defs:
        raise ValueError(
            "mismatch between Trusted/Correspondence.lean *Claim defs and "
            "trusted/audit/TrustedBoundary.lean `verifyCorrespondenceClaims`: "
            f"unlocked *Claim defs={unlocked_claims}, "
            f"enforced claims missing from Trusted/Correspondence.lean={missing_claim_defs}"
        )
    locked_claims = enforced_claims

    minirust_proof_src = _require_regular_file(
        repo_root / "correspondence/Anneal/MiniRustProof.lean",
        "correspondence/Anneal/MiniRustProof.lean",
        root=repo_root,
    ).decode("utf-8")
    minirust_theorems = _extract_lean_theorems(minirust_proof_src)
    required_minirust = (
        "minirust_forward_sim_holds",
        "minirust_bi_fault_equiv_holds",
        "minirust_spec_anchors_count",
    )
    missing_minirust = [t for t in required_minirust if t not in minirust_theorems]
    if missing_minirust:
        raise ValueError(
            f"missing expected MiniRust proof theorems in MiniRustProof.lean: {missing_minirust}"
        )
    anchor_match = re.search(
        r"theorem\s+minirust_spec_anchors_count\s*:\s*specAnchors\.length\s*=\s*(\d+)",
        _strip_lean_comments(minirust_proof_src),
    )
    if anchor_match is None:
        raise ValueError("could not locate minirust_spec_anchors_count in MiniRustProof.lean")
    minirust_anchor_count = int(anchor_match.group(1))

    v2_edges_src = _require_regular_file(
        repo_root / "correspondence/Anneal/MirCorrespondence/ProfileV2EdgeWitnesses.lean",
        "ProfileV2EdgeWitnesses.lean",
        root=repo_root,
    ).decode("utf-8")
    v2_edge_theorems = _extract_lean_theorems(v2_edges_src)
    required_v2_edge_file_theorems = REQUIRED_EDGE_SEPARATIONS + REQUIRED_NON_EQUIV_THEOREMS
    missing_edges = [t for t in required_v2_edge_file_theorems if t not in v2_edge_theorems]
    if missing_edges:
        raise ValueError(
            f"missing expected Profile v2 edge witness theorems: {missing_edges}"
        )

    v2_bundles_src = _require_regular_file(
        repo_root / "correspondence/Anneal/MirCorrespondence/ProfileV2C3AndBundles.lean",
        "ProfileV2C3AndBundles.lean",
        root=repo_root,
    ).decode("utf-8")
    v2_bundle_theorems = _extract_lean_theorems(v2_bundles_src)
    missing_bundles = [t for t in REQUIRED_V2_BUNDLE_THEOREMS if t not in v2_bundle_theorems]
    if missing_bundles:
        raise ValueError(
            f"missing expected Profile v2 bundle theorems: {missing_bundles}"
        )

    state_src = _require_regular_file(
        repo_root / "trusted/correspondence/Trusted/Correspondence/State.lean",
        "Trusted/Correspondence/State.lean",
        root=repo_root,
    ).decode("utf-8")
    v2_ref_src = _require_regular_file(
        repo_root / "correspondence/Anneal/MirCorrespondence/ProfileV2RefMachine.lean",
        "ProfileV2RefMachine.lean",
        root=repo_root,
    ).decode("utf-8")
    _verify_borrow_tracker_disabled(state_src, v2_ref_src)

    if miri_oracle_pin.get("max_unsound_accepts") != 0:
        raise ValueError(
            "ci/miri_oracle_pin.json: expected max_unsound_accepts == 0 "
            f"(update Section 5 disclosure if relaxed), got {miri_oracle_pin.get('max_unsound_accepts')!r}"
        )

    # Extract MIR AST constructors directly from trusted/lean/Trusted/MirAst/.
    types_src = _require_regular_file(
        repo_root / "trusted/lean/Trusted/MirAst/Types.lean",
        "Trusted/MirAst/Types.lean",
        root=repo_root,
    ).decode("utf-8")
    rvalues_src = _require_regular_file(
        repo_root / "trusted/lean/Trusted/MirAst/Rvalues.lean",
        "Trusted/MirAst/Rvalues.lean",
        root=repo_root,
    ).decode("utf-8")
    stmts_src = _require_regular_file(
        repo_root / "trusted/lean/Trusted/MirAst/Statements.lean",
        "Trusted/MirAst/Statements.lean",
        root=repo_root,
    ).decode("utf-8")
    terms_src = _require_regular_file(
        repo_root / "trusted/lean/Trusted/MirAst/Terminators.lean",
        "Trusted/MirAst/Terminators.lean",
        root=repo_root,
    ).decode("utf-8")
    model_src = _require_regular_file(
        repo_root / "trusted/lean/Trusted/MirModel.lean",
        "Trusted/MirModel.lean",
        root=repo_root,
    ).decode("utf-8")

    mir_ast = {
        "IntWidth": _extract_inductive_constructors(types_src, "IntWidth"),
        "MirTy": _extract_inductive_constructors(types_src, "MirTy"),
        "BinOp": _extract_inductive_constructors(rvalues_src, "BinOp"),
        "UnOp": _extract_inductive_constructors(rvalues_src, "UnOp"),
        "CastKind": _extract_inductive_constructors(rvalues_src, "CastKind"),
        "Rvalue": _extract_inductive_constructors(rvalues_src, "Rvalue"),
        "StatementKind": _extract_inductive_constructors(stmts_src, "StatementKind"),
        "AssertKind": _extract_inductive_constructors(terms_src, "AssertKind"),
        "CoreCallOp": _extract_inductive_constructors(terms_src, "CoreCallOp"),
        "TerminatorKind": _extract_inductive_constructors(terms_src, "TerminatorKind"),
        "FaultKind": _extract_inductive_constructors(model_src, "FaultKind"),
        "AllocByte": _extract_inductive_constructors(model_src, "AllocByte"),
    }

    canonical_payload = {
        "schema": SCHEMA_ID,
        "lean_toolchain": lean_toolchain,
        "sysroot_foundation_manifest_sha256": sysroot_sha,
        "pins": {
            "lean_miri": {
                "repository": lean_miri_pin["repository"],
                "commit": lean_miri_pin["commit"],
                "upstream_lean_toolchain": lean_miri_pin["upstream_lean_toolchain"],
                "build_lean_toolchain": lean_miri_pin["build_lean_toolchain"],
                "upstream_pin_sha256": lean_miri_pin_sha,
                "execution_machine_closure_count": len(em_closure),
                "patched_files": patched_paths,
            },
            "minirust": {
                "upstream_repo": minirust_pin["upstream_repo"],
                "commit": minirust_pin["commit"],
                "commit_date": minirust_pin["commit_date"],
                "tarball_sha256": minirust_pin["tarball_sha256"],
                "manifest_sha256": minirust_pin["manifest_sha256"],
                "file_count": mr_file_count,
                "upstream_pin_sha256": minirust_pin_sha,
                "spec_anchor_count": minirust_anchor_count,
            },
            "miri_ub_oracle": {
                "upstream_repo": miri_oracle_pin["upstream_repo"],
                "miri_commit": miri_oracle_pin["miri_commit"],
                "rustc_toolchain_channel": miri_oracle_pin["rustc_toolchain_channel"],
                "rustc_commit": miri_oracle_pin["rustc_commit"],
                "target": miri_oracle_pin["target"],
                "expected_file_count": miri_oracle_pin["expected_file_count"],
                "expected_unit_count": miri_oracle_pin["expected_unit_count"],
                "max_unsound_accepts": miri_oracle_pin["max_unsound_accepts"],
                "min_caught_ub": miri_oracle_pin["min_caught_ub"],
                "tier_b_min_counts": dict(sorted(tier_b_counts.items())),
                "pin_sha256": miri_oracle_pin_sha,
            },
        },
        "profiles": {
            "mir-profile-v1": {
                "mir_profile_version": 1,
                "correspondence_status": "locked-full-gate",
                "aliasing_model": "not-applicable-pointer-free-scalars",
                "locked_claim_count": len(locked_claims),
                "minirust_theorem_count": len(minirust_theorems),
            },
            "mir-profile-v2": {
                "mir_profile_version": 2,
                "correspondence_status": "experimental-domain-relativized",
                "aliasing_model": "none-no-tree-borrows-yet",
                "conservative_edge_witness_count": len(REQUIRED_EDGE_SEPARATIONS),
                "bundle_theorem_count": len(REQUIRED_V2_BUNDLE_THEOREMS),
            },
        },
        "locked_claims": locked_claims,
        "minirust_theorems": minirust_theorems,
        "profile_v2_edge_separations": list(REQUIRED_EDGE_SEPARATIONS),
        "profile_v2_non_equiv_theorems": list(REQUIRED_NON_EQUIV_THEOREMS),
        "profile_v2_bundle_theorems": list(REQUIRED_V2_BUNDLE_THEOREMS),
        "mir_ast_constructors": mir_ast,
        "trusted_lean_paths": sorted(trusted_lean),
        "correspondence_adapter_paths": sorted(adapters),
        "correspondence_proof_paths": sorted(proofs),
    }

    canonical_payload["rendered_card_template_sha256"] = hashlib.sha256(
        _render_profile_card_markdown_with_hash(
            canonical_payload, CONTENT_SHA256_PLACEHOLDER
        ).encode("utf-8")
    ).hexdigest()

    canonical_bytes = json.dumps(
        canonical_payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    content_sha256 = hashlib.sha256(canonical_bytes).hexdigest()

    source_closure = {
        "trusted_boundary_sha256": boundary_sha,
        "trusted_lean_sha256": trusted_lean,
        "correspondence_adapters_sha256": adapters,
        "correspondence_proofs_sha256": proofs,
    }
    source_closure_bytes = json.dumps(
        source_closure, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    source_closure_sha256 = hashlib.sha256(source_closure_bytes).hexdigest()

    return {
        "schema": SCHEMA_ID,
        "content_sha256": content_sha256,
        "source_closure_sha256": source_closure_sha256,
        "payload": canonical_payload,
        "source_closure": source_closure,
    }


CONTENT_SHA256_PLACEHOLDER = "<canonical-content-sha256-placeholder>"


def _short_sha(digest: str) -> str:
    return digest[:12]


def _wrap_bullet_items(items: list[str], *, indent: str = "  ", width: int = 80) -> list[str]:
    """Wrap comma-separated inline items onto lines <= `width` columns."""
    out: list[str] = []
    cur = indent
    for idx, item in enumerate(items):
        suffix = "." if idx == len(items) - 1 else ","
        token = f"{item}{suffix}"
        if cur == indent:
            cur = f"{indent}{token}"
        elif len(cur) + 1 + len(token) <= width:
            cur = f"{cur} {token}"
        else:
            out.append(cur)
            cur = f"{indent}{token}"
    if cur != indent:
        out.append(cur)
    return out


def render_profile_card_markdown(data: dict[str, object]) -> str:
    """Render deterministic `docs/semantics/PROFILE_CARD.md` from collected data."""
    content_sha256 = str(data["content_sha256"])
    payload = data["payload"]
    assert isinstance(payload, dict)
    return _render_profile_card_markdown_with_hash(payload, content_sha256)


def _render_profile_card_markdown_with_hash(
    payload: dict[str, object], content_sha256: str
) -> str:
    """Render `docs/semantics/PROFILE_CARD.md` with a caller-supplied hash token."""

    lean_toolchain = str(payload["lean_toolchain"])
    sysroot_sha = str(payload["sysroot_foundation_manifest_sha256"])
    pins = payload["pins"]
    assert isinstance(pins, dict)
    lm = pins["lean_miri"]
    mr = pins["minirust"]
    mo = pins["miri_ub_oracle"]
    assert isinstance(lm, dict) and isinstance(mr, dict) and isinstance(mo, dict)

    locked_claims = payload["locked_claims"]
    minirust_theorems = payload["minirust_theorems"]
    mir_ast = payload["mir_ast_constructors"]
    trusted_lean_paths = payload["trusted_lean_paths"]
    adapter_paths = payload["correspondence_adapter_paths"]
    proof_paths = payload["correspondence_proof_paths"]
    assert (
        isinstance(locked_claims, list)
        and isinstance(minirust_theorems, list)
        and isinstance(mir_ast, dict)
        and isinstance(trusted_lean_paths, list)
        and isinstance(adapter_paths, list)
        and isinstance(proof_paths, list)
    )

    mir_lean_files = [p for p in trusted_lean_paths if p.startswith("trusted/lean/Trusted/Mir")]
    tier_b = mo["tier_b_min_counts"]
    assert isinstance(tier_b, dict)

    lines: list[str] = [
        "<!-- Copyright 2026 The Fuchsia Authors",
        "",
        "Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0",
        "<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT",
        "license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.",
        "This file may not be copied, modified, or distributed except according to",
        "those terms. -->",
        "",
        "<!-- GENERATED FILE — DO NOT EDIT BY HAND.",
        "     Regenerate with:",
        "       python3 -I -B ci/generate_semantics_profile_card.py --write",
        f"     Schema: {SCHEMA_ID}",
        "     Canonical-Content-SHA256:",
        f"       {content_sha256} -->",
        "",
        "# Anneal Semantics Profile Card",
        "",
        "Every theorem Anneal checks depends on the operational semantics of Rust",
        "Mid-level Intermediate Representation (MIR) formalized in `Trusted.MirAst`",
        "and `Trusted.MirSemantics`. This profile card pins and discloses that",
        "semantic dependency: what Rust fragment Profile v1 and Profile v2 model,",
        "how memory and provenance work, where Anneal deliberately diverges from",
        "Miri and MiniRust, and what mechanized correspondence and oracle tests",
        "certify each profile.",
        "",
        "Downstream out-of-TCB tools can cite the canonical content hash below to",
        "pin a specific card revision covering the rendered card text (including",
        "curated disclosures), extracted `Trusted.MirAst` / `Trusted.MirModel`",
        "constructors, claim/theorem and file inventories, and upstream reference",
        "pins summarized here (as an unbound reference unless explicitly committed",
        "by a verification receipt). Volatile per-file Lean proof/source byte",
        "digests are intentionally omitted from this committed card to avoid",
        "merge-conflict churn across concurrent proof PRs; run `--json` for the",
        "exact `source_closure_sha256` and per-file SHA-256 map, and use receipt",
        "`model_manifest_sha256` / `correspondence_provenance_sha256` to pin a",
        "specific verification run.",
        "",
        "## 1. Profile Identifiers & Canonical Content Hash",
        "",
        "| Field | Value |",
        "| :--- | :--- |",
        f"| Schema | `{SCHEMA_ID}` |",
        f"| Canonical Content Hash (`SHA-256`) | `{content_sha256}` |",
        f"| Lean Toolchain (`trusted/lean/lean-toolchain`) | `{lean_toolchain}` |",
        f"| Sysroot Foundation Manifest (`SHA-256`) | `{sysroot_sha}` |",
        "| Profile v1 Identifier | `mir-profile-v1` (`mirProfileVersion = 1`, locked Pass 2 correspondence) |",
        "| Profile v2 Identifier | `mir-profile-v2` (`mirProfileVersion = 2`, experimental, domain-relativized correspondence) |",
        f"| Tracked Semantic Sources | `{len(trusted_lean_paths)}` `trusted/lean/` files (`{len(mir_lean_files)}` `Trusted/Mir*`), `{len(adapter_paths)}` `trusted/correspondence/` adapters, `{len(proof_paths)}` `correspondence/` proof modules (per-file SHA-256 digests emitted on demand via `--json`) |",
        "",
        "Recompute the canonical content hash locally:",
        "",
        "```sh",
        "python3 -I -B ci/generate_semantics_profile_card.py --print-hash",
        "```",
        "",
        "Check that this card is synchronized with the repository:",
        "",
        "```sh",
        "python3 -I -B ci/generate_semantics_profile_card.py --check",
        "```",
        "",
        "## 2. Modeled Rust Fragment (Profile v1 & Profile v2)",
        "",
        "Capture (`trusted/rustc-capture`) extracts `Runtime(PostCleanup)` MIR with",
        "`-Zmir-preserve-ub` and `-Zmir-opt-level=0`, selecting Profile v1",
        "(`mirProfileVersion = 1`) for pointer-free scalar programs and promoting",
        "the whole captured program to Profile v2 (`mirProfileVersion = 2`) whenever",
        "any captured body uses a Profile v2 construct. Any unsupported construct",
        "fails closed at capture time or faults with `FaultKind.unsupported` at",
        "evaluation time. See [`docs/alpha.md`](../alpha.md) for the full",
        "construct-by-construct support tables.",
        "",
        "| Dimension | Profile v1 (`mir-profile-v1`) | Profile v2 (`mir-profile-v2`, experimental) |",
        "| :--- | :--- | :--- |",
        "| **Top-level theorem roots** | `Trusted.UnitTheorem`, `Trusted.CrateTheorem` | `Trusted.UnitTheoremV2`, `Trusted.CrateTheoremV2`, envelope roots |",
        "| **Target ABI** | 64-bit little-endian scalar model (`pointerWidthBits = 64`) | 64-bit little-endian natural-alignment ABI (`1, 2, 4, 8, 16` for `i8`..`i128`, `8` for `isize`/ptrs; `rustc` struct layouts) |",
        "| **Types** | `bool`, `char`, `i8`..`i128`, `u8`..`u128`, `isize`, `usize`, `()`, `!`, `core::cmp::Ordering`, `(T, bool)` overflow pairs, non-generic inhabited fieldless enums | Adds single-level `&T`/`&mut T`/`*const T`/`*mut T`, `&str`, `[T]` slices, fixed arrays `[T; N]`, structs (incl. recursive via `Box`/`Vec`), payload enums, `core::num::NonZero<Int>` (primitive integer payloads only, excluding `NonZero<char>`), `Option`, `Result`, `Range*`, tuples, `Vec<T>`, `Box<P>`, bounded intra-body `&&T`/`& &mut T` |",
        "| **Memory & aliasing** | Value-level scalar locals + caller return allocation id reservation (no user pointers/refs) | Byte-level `CallerMemory` + stack/heap allocations, per-byte `Option AllocId` provenance, **no Tree Borrows or Stacked Borrows aliasing model yet** (refuses bodies mixing refs and non-`FakeForPtrMetadata` raw pointers) |",
        "| **Calls & stdlib contracts** | Non-generic intra-crate direct calls; closed `core::num` `wrapping_*`/`unchecked_*` `sysrootCall`s | Adds `CoreCallOp` (`" + str(len(mir_ast["CoreCallOp"])) + "` closed `core`/`alloc` contracts), `AllocContracts` (`Vec`/`Box` with infallible `Global` allocator), `Drop` glue, `--panic abort` safe aborts |",
        f"| **Correspondence status** | **Locked in Pass 2:** `{len(locked_claims)}` locked `lean-miri` claims; **kernel-replayed (unlocked statements):** `{len(minirust_theorems)}` MiniRust theorems (`{mr['spec_anchor_count']}` spec anchors) | **Unlocked / domain-relativized:** `SafetyRefinementV2On` over canary & extended (conservative-edge) domains; `BiFaultEquivV2On` over canary domain only (provably false on the extended domain); no universal locked claim yet |",
        "",
        "### Extracted `Trusted.MirAst` & `Trusted.MirModel` Surface",
        "",
        "Counts and constructors extracted directly from `trusted/lean/Trusted/MirAst/`",
        "and `trusted/lean/Trusted/MirModel.lean`:",
        "",
        "| Inductive | Count | Constructors |",
        "| :--- | ---: | :--- |",
    ]

    for name in (
        "IntWidth",
        "FaultKind",
        "AllocByte",
        "MirTy",
        "UnOp",
        "BinOp",
        "CastKind",
        "Rvalue",
        "StatementKind",
        "AssertKind",
        "TerminatorKind",
        "CoreCallOp",
    ):
        ctors = mir_ast[name]
        assert isinstance(ctors, list)
        ctor_preview = ", ".join(f"`{c}`" for c in ctors)
        lines.append(f"| `{name}` | {len(ctors)} | {ctor_preview} |")

    lines.extend(
        [
            "",
            "## 3. Memory Model, Provenance, and Aliasing Status",
            "",
            "Anneal's byte-level memory model is defined in",
            "[`Trusted.MirModel`](../../trusted/lean/Trusted/MirModel.lean) and",
            "[`Trusted.MirSemantics.Memory`](../../trusted/lean/Trusted/MirSemantics/Memory.lean):",
            "",
            "- **Abstract bytes (`AllocByte`):** Every allocation stores a list of",
            "  abstract bytes (`AllocByte.uninit` or `AllocByte.init byte prov`),",
            "  recording both initialization state and optional per-byte allocation",
            "  provenance (`Option AllocId`). Multi-byte integers encode little-endian",
            "  (`TargetEndian.little`); byte codec equivalence with `lean-miri`'s",
            "  `Allocation.{writeScalar,readScalar,writeUninit}` is proved by",
            "  `BytesCodecMatchesMiriClaim`.",
            "- **Allocations and lifetimes (`MemoryState`, `CallerMemory`):**",
            "  Allocation IDs start at `1` (reserving `1` for the caller return place,",
            "  matching `rustc`'s `AllocId(NonZero<u64>)`) and increase monotonically",
            "  without reuse. Freed stack/heap allocations remain recorded with",
            "  `live = false`, so stale accesses fault with `FaultKind.undefined`.",
            "  Read-only constants allocate immutable (`.shared`) memory blocks.",
            "- **Provenance (`PtrVal`):** Pointers carry `allocId : Option AllocId`,",
            "  `offsetBytes : UInt64`, and `width : IntWidth`. Dereferences and",
            "  pointer offsets check allocation liveness, bounds, alignment, and",
            "  mutability. Integer-to-pointer casts (`.cast .intToPtr` from `usize`)",
            "  always produce provenance-less pointers (`allocId = none`) and",
            "  otherwise fault.",
            "- **Explicit Aliasing Status — No Tree Borrows Model Yet:** Profile v2",
            "  **does not yet implement Tree Borrows (or Stacked Borrows)**.",
            "  In `Trusted/Correspondence/State.lean` (`mkRefMiriStackState` /",
            "  `mkRefMiriFrame`) and `ProfileV2RefMachine.lean` (`initRefStateV2`),",
            "  the reference machine initializes with `borrowTracker := none`, and",
            "  `Trusted.MirSemantics` tracks allocation mutability rather than",
            "  per-tag borrow-tree permissions. To remain conservative without an",
            "  aliasing state machine:",
            "  1. Profile v2 refuses bodies whose locals mix references (`&T`/`&mut T`,",
            "     including `Box<P>`) and non-`FakeForPtrMetadata` raw pointers.",
            "  2. Entry hypotheses (`ValidEntryArgsV2`) enforce live, aligned,",
            "     initialized, recursively valid (`ownedValidInMem`) reference",
            "     arguments and pairwise-disjoint top-level mutable reference/owned",
            "     buffer spans.",
            "  3. Raw-pointer arguments carry no aliasing permission tracking;",
            "     callers must pass raw pointers whose provenance permits the",
            "     function's accesses, and receipts disclose",
            "     `callerRawPtrAliasing` and `callerMemoryThreadIsolation`",
            "     assumptions explicitly.",
            "- **Profile v3 Nested-Reference Caller Aliasing:** Profile v3 Tree",
            "  Borrows (`mir_profile_v3_tb`) keeps entry spans and `FnEntry` retags",
            "  shallow on `&StructWithRef` (matching Miri) and stamps references stored",
            "  inside caller pointees with their target allocation's root tag, so",
            "  bodies whose return or argument locals hold a reference behind another",
            "  pointer disclose `callerNestedRefAliasing` in receipts.",
            "- **Global Allocator Assumption:** `Vec`/`Box` operations in",
            "  `AllocContracts.lean` assume infallible allocation (the OOM",
            "  `handle_alloc_error` path is not modeled and is disclosed in receipts).",
            "",
            "## 4. Pinned Reference Models & Differential Oracles",
            "",
            "| Reference / Oracle | Pinned Revision | Pin Manifest Digest (`SHA-256`) | Scope & Evidence |",
            "| :--- | :--- | :--- | :--- |",
            (
                f"| **`lean-miri`** (`{lm['repository']}`) | `{lm['commit']}` "
                f"(upstream `{lm['upstream_lean_toolchain']}`, build `{lm['build_lean_toolchain']}`) | "
                f"`{lm['upstream_pin_sha256']}` | "
                f"`{lm['execution_machine_closure_count']}` closure modules, "
                f"`{len(lm['patched_files'])}` audited local patches, "
                f"`{len(locked_claims)}` locked Pass 2 claims |"
            ),
            (
                f"| **MiniRust** (`{mr['upstream_repo']}`) | `{mr['commit']}` "
                f"(`{mr['commit_date']}`) | `{mr['upstream_pin_sha256']}` | "
                f"`{mr['file_count']}` pinned upstream files (manifest `{_short_sha(str(mr['manifest_sha256']))}`), "
                f"`{mr['spec_anchor_count']}` anchored spec laws, "
                f"`{len(minirust_theorems)}` theorems in `Anneal.MiniRustProof` |"
            ),
            (
                f"| **Miri UB Oracle** (`{mo['upstream_repo']}`) | `{mo['miri_commit']}` "
                f"(`rustc {mo['rustc_toolchain_channel']}` `{_short_sha(str(mo['rustc_commit']))}`, `{mo['target']}`) | "
                f"`{mo['pin_sha256']}` | "
                f"`{mo['expected_file_count']}` upstream fail files / `{mo['expected_unit_count']}` units, "
                f"`max_unsound_accepts = {mo['max_unsound_accepts']}`, `min_caught_ub = {mo['min_caught_ub']}`, "
                f"Tier-B mins: {', '.join(f'`{k}={v}`' for k, v in sorted(tier_b.items()))} |"
            ),
            "",
            "## 5. Known Divergences from Miri & MiniRust (with Evidence)",
            "",
            "Every known semantic divergence is either a **conservative rejection**",
            "(Anneal faults `.unsupported` or `.undefined` where Miri/MiniRust may",
            "succeed, preserving soundness) or an **explicitly disclosed modeling",
            "boundary** recorded in receipts:",
            "",
            "| # | Divergence / Boundary | Direction vs. Miri / MiniRust | Evidence in Repository |",
            "| :--- | :--- | :--- | :--- |",
            (
                "| 1 | **Zero-offset `BinOp.offset` on OOB provenance pointer** (`ptr.offset(0)` when offset exceeds allocation size) | "
                "Conservative (Anneal faults; `lean-miri` accepts zero-byte offset) | "
                "[`ProfileV2EdgeWitnesses.lean`](../../correspondence/Anneal/MirCorrespondence/ProfileV2EdgeWitnesses.lean): "
                "`conservative_edge1_zero_offset_oob_separation`, `not_biFaultEquivV2_encodeProg` |"
            ),
            (
                "| 2 | **Provenance-less null ZST dereference** (`*(0 as *const ())`) | "
                "Conservative (Anneal faults; `lean-miri` accepts zero-sized read) | "
                "[`ProfileV2EdgeWitnesses.lean`](../../correspondence/Anneal/MirCorrespondence/ProfileV2EdgeWitnesses.lean): "
                "`conservative_edge2_null_zst_deref_separation` |"
            ),
            (
                "| 3 | **Mutability-upgrading raw-pointer cast** (`*const T as *mut T`) | "
                "Conservative (Anneal refuses; Miri permits cast under provenance rules) | "
                "[`ProfileV2EdgeWitnesses.lean`](../../correspondence/Anneal/MirCorrespondence/ProfileV2EdgeWitnesses.lean): "
                "`conservative_edge3_const_to_mut_cast_separation` |"
            ),
            (
                "| 4 | **No Tree Borrows / Stacked Borrows aliasing tracker in Profile v2** (`borrowTracker = none`) | "
                "Disclosed boundary + conservative body filter (refuses mixed ref/raw-ptr bodies; raw-ptr caller aliasing disclosed in receipts) | "
                "[`State.lean`](../../trusted/correspondence/Trusted/Correspondence/State.lean) (`borrowTracker := none`), "
                "[`ProfileV2RefMachine.lean`](../../correspondence/Anneal/MirCorrespondence/ProfileV2RefMachine.lean) (`initRefStateV2`), "
                "[`ProfileV2C3AndBundles.lean`](../../correspondence/Anneal/MirCorrespondence/ProfileV2C3AndBundles.lean) "
                "(`profileV2_entry_ref_and_provenance_isolation`), [`docs/alpha.md`](../alpha.md) |"
            ),
            (
                "| 5 | **Profile v2 universal correspondence gap** (newer extensions: fixed-array aggregate/repeat, rodata, `constantIndex`, `unsize`, `intToLeBytes`, `arrayEq`, arbitrary `--panic abort`) | "
                "Unlocked / domain-relativized (`SafetyRefinementV2On` proved on canary & extended domains; universal `SafetyRefinementV2Bundle` uninstantiated) | "
                "[`ProfileV2Correspondence.lean`](../../correspondence/Anneal/MirCorrespondence/ProfileV2Correspondence.lean), "
                "[`ProfileV2C3AndBundles.lean`](../../correspondence/Anneal/MirCorrespondence/ProfileV2C3AndBundles.lean) "
                "(`profileV2CanaryDomain_safetyRefinement`, `profileV2ExtendedDomain_safetyRefinement`, "
                "`profileV2ExtendedDomain_not_biFaultEquiv`, `profileV2_panic_abort_preserves_callerMem`) |"
            ),
            (
                "| 6 | **Single-threaded caller memory & infallible `Global` allocator** (no concurrency/atomics; OOM `handle_alloc_error` not modeled) | "
                "Disclosed boundary (recorded in receipt assumptions; concurrent/atomic constructs fail closed) | "
                "[`docs/alpha.md`](../alpha.md), "
                "[`Trusted.MirSemantics.AllocContracts`](../../trusted/lean/Trusted/MirSemantics/AllocContracts.lean) |"
            ),
            (
                "| 7 | **Differential Miri UB oracle coverage** (upstream `tests/fail` corpus) | "
                f"Zero unsound accepts enforced (`max_unsound_accepts = {mo['max_unsound_accepts']}`; unmodeled UB tests fail closed rather than passing) | "
                "[`ci/miri_oracle_pin.json`](../../ci/miri_oracle_pin.json), "
                "[`ci/run_miri_ub_oracle.py`](../../ci/run_miri_ub_oracle.py) |"
            ),
            "",
            "## 6. Conservative Refinement Policy",
            "",
            "Anneal does **not** fork Rust semantics as an alternative language",
            "specification. Instead, Anneal enforces a **conservative semantic",
            "refinement** policy (see",
            "[`docs/mir-correspondence-strategy.md`](../mir-correspondence-strategy.md)):",
            "",
            "1. **Fail-closed two-fault split:** Every execution in $M_{\\text{anneal}}$",
            "   distinguishes `FaultKind.undefined` (modeled Rust UB) from",
            "   `FaultKind.unsupported` (unmodeled construct or stricter conservative",
            "   guard). Both faults falsify `WellFormed` / `WellFormedV2`, so a",
            "   verified program can never reach either fault.",
            "2. **UB transfer and behavioral inclusion (scoped by profile):** The",
            "   target refinement invariant requires that for every well-formed",
            "   program-query pair $(p, q)$ in $M_{\\text{anneal}}$, the reference",
            "   machine $M_{\\text{ref}}$ (`lean-miri` or MiniRust) is also",
            "   well-formed (UB-free) and satisfies",
            "   $\\mathsf{Behavior}_{\\text{ref}}(p, q) \\subseteq \\mathsf{Behavior}_{\\text{anneal}}(p, q)$.",
            "   Today, unconditional transfer to `lean-miri` is locked in Pass 2 for",
            f"   Profile v1 via the `{len(locked_claims)}` claims in Section 7;",
            "   Profile v2 transfer is proved only over the canary and extended",
            "   domains (`SafetyRefinementV2On`, unlocked); and MiniRust",
            "   correspondence (`Anneal.MiniRustProof`) is kernel-replayed with",
            "   unlocked statements.",
            "3. **Conservative asymmetry permitted; unsound relaxation forbidden:**",
            "   Anneal may conservatively reject valid Rust edge cases (such as",
            "   Edges 1–3 above, where `BiFaultEquivV2Bundle` is provably false while",
            "   `SafetyRefinementV2On` holds), but must **never** silently admit an",
            "   execution that exhibits UB in Miri or MiniRust.",
            "4. **Pinned, auditable disclosure:** Every change to extracted",
            "   `Trusted.MirAst` / `Trusted.MirModel` constructors, locked `*Claim`",
            "   or MiniRust theorem inventories, tracked file inventories, pinned",
            "   upstream manifests, or curated disclosures in this card alters the",
            "   canonical content hash in Section 1 and fails the required,",
            "   path-filtered `semantics-profile-card-sync` check in `ci/checks.toml`",
            "   until this card is regenerated and reviewed. Per-file Lean",
            "   proof/source byte digests are emitted on demand via `--json`",
            "   (`source_closure_sha256`) rather than committed here, and",
            "   capture-side profile selection in `trusted/rustc-capture/` is pinned",
            "   per run by `capture_binary_sha256` in receipts.",
            "",
            "## 7. Correspondence Inventory",
            "",
            f"- **Locked Pass 2 `lean-miri` claims** (`{len(locked_claims)}` in",
            "  [`Trusted/Correspondence.lean`](../../trusted/correspondence/Trusted/Correspondence.lean)):",
            *_wrap_bullet_items([f"`{c}`" for c in locked_claims]),
            f"- **MiniRust proof exports** (`{len(minirust_theorems)}`",
            "  kernel-replayed theorems with unlocked statements in",
            "  [`MiniRustProof.lean`](../../correspondence/Anneal/MiniRustProof.lean);",
            "  CI `anneal-audit` permits `{propext, Classical.choice, Quot.sound}`",
            "  while the stricter `{propext, Quot.sound}` purity check",
            "  `ci/check_minirust_pin.py --check-axioms` is local/manual):",
            "  `minirust_forward_sim_holds`, `minirust_bi_fault_equiv_holds`,",
            f"  `minirust_spec_anchors_count` (`{mr['spec_anchor_count']}` anchors),",
            f"  plus `{max(0, len(minirust_theorems) - 3)}` supporting lemmas and",
            "  non-vacuity witnesses.",
            f"- **Pass 2 correspondence adapters** (`{len(adapter_paths)}` files in",
            "  `trusted/correspondence/`):",
            *_wrap_bullet_items([f"`{Path(p).name}`" for p in adapter_paths]),
            f"- **Correspondence proof modules** (`{len(proof_paths)}` files in",
            "  `correspondence/`): exact per-file SHA-256 digests are emitted on",
            "  demand via `python3 -I -B ci/generate_semantics_profile_card.py --json`",
            "  (`source_closure_sha256`).",
            "",
        ]
    )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=REPO_ROOT,
        help="Path to the Anneal repository root.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=None,
        help=f"Output Markdown path (default: <repo-root>/{DEFAULT_OUTPUT_REL}).",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--write",
        action="store_true",
        help="Write the generated Markdown profile card to disk (default if no mode flag).",
    )
    mode.add_argument(
        "--check",
        action="store_true",
        help="Fail with exit code 1 if the on-disk profile card differs from generated output.",
    )
    mode.add_argument(
        "--print-hash",
        action="store_true",
        help="Print the deterministic 64-hex canonical content SHA-256 and exit.",
    )
    mode.add_argument(
        "--json",
        action="store_true",
        help="Print the structured canonical profile card JSON to stdout and exit.",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    output_path = (
        args.output.resolve() if args.output is not None else (repo_root / DEFAULT_OUTPUT_REL)
    )

    try:
        data = collect_profile_card_data(repo_root)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    if args.print_hash:
        print(data["content_sha256"])
        return 0

    if args.json:
        print(json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False))
        return 0

    rendered = render_profile_card_markdown(data)

    if args.check:
        try:
            existing = _require_regular_file(output_path, str(output_path)).decode("utf-8")
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 1
        if existing != rendered:
            diff = "".join(
                difflib.unified_diff(
                    existing.splitlines(keepends=True),
                    rendered.splitlines(keepends=True),
                    fromfile=str(output_path),
                    tofile="generated",
                    n=2,
                )
            )
            print(
                f"ERROR: {output_path} is out of date with semantic sources.\n"
                "Regenerate with: python3 -I -B ci/generate_semantics_profile_card.py --write\n"
                f"{diff}",
                file=sys.stderr,
            )
            return 1
        print(
            f"OK: {output_path.relative_to(repo_root) if output_path.is_relative_to(repo_root) else output_path} "
            f"(content_sha256={data['content_sha256']})"
        )
        return 0

    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(rendered, encoding="utf-8")
    print(f"Wrote {output_path} (content_sha256={data['content_sha256']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
