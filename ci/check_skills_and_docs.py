#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Deterministic, fail-closed skill and documentation drift linter.

Checks companion skills (`skills/`, `trusted/cargo-anneal/skills/`, and
`trusted/cargo-anneal/assets/skills/`) and documentation (`docs/`) against the
standalone `google/anneal` repository layout:

1. `.agents/skills.json` manifest integrity (valid JSON, no duplicate keys,
   regular non-symlink paths resolving inside the repo to populated skill
   roots, no duplicate resolved roots).
2. `SKILL.md` file and YAML frontmatter integrity (`name` matches parent
   directory name, non-empty `description`, no symlinks, no duplicate skill
   names across `.agents/skills.json` roots).
3. Byte-for-byte mirror parity between bundled companion skills under
   `trusted/cargo-anneal/assets/skills/<name>/SKILL.md` and canonical
   `skills/<name>/SKILL.md`.
4. `skills/README.md` catalog sync against `skills/*/SKILL.md` and
   `trusted/cargo-anneal/skills/*/SKILL.md`.
5. Relative Markdown links across `skills/`, `trusted/cargo-anneal/skills/`,
   `trusted/cargo-anneal/assets/skills/`, and `docs/` (reusing the CommonMark
   prose-block and reference-link parser in `ci/check_fast_docs_path_sync.py`).
6. Post-split stale `anneal/` prefix drift (including bare `anneal/` workflow
   references and `zerocopy/anneal/` paths) and per-occurrence
   `google/zerocopy` URL/reference hygiene (rejecting `..` path traversal and
   redirects to repo-local skills). Skills are checked with zero legacy
   exemptions; pre-existing legacy `docs/` sites are locked to a monotonic
   per-file ratchet unless `--strict-docs` is requested.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Mapping
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

CI_DIR = Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import check_fast_docs_path_sync as docs_sync  # noqa: E402

SKIP_DIRS = frozenset({
    ".git",
    ".lake",
    "target",
    "vendor",
    "node_modules",
    "__pycache__",
    "experimental",
})

# Canonical skill roots that `.agents/skills.json` must always declare.
REQUIRED_MANIFEST_SKILL_ROOTS = (
    "skills",
    "trusted/cargo-anneal/skills",
)

# Monotonic legacy site-fingerprint baselines for pre-split `docs/` files that
# still contain historical `anneal/` paths or `google/zerocopy` references.
# Each entry pins exact `(kind, token, stripped_line)` 16-hex SHA-256 digests:
# any new or swapped site fails immediately, and removing a legacy site fails
# until its resolved fingerprint is removed from the baseline.
LEGACY_DOCS_STALE_ANNEAL: dict[str, tuple[str, ...]] = {}

LEGACY_DOCS_ZEROCOPY_REFS: dict[str, tuple[str, ...]] = {}

# Non-monorepo relative tokens that legitimately begin with `anneal/`.
NON_MONOREPO_ANNEAL_PREFIXES = (
    "anneal/records.jsonl",
    "anneal/proof-units.json",
    "anneal/semantics-detail.jsonl",
    "anneal/toolchain",
)

BARE_ANNEAL_DIR_RE = re.compile(r"(?<![\w.-])(?:\.\.?/)*anneal/(?![\w./*-])")
GENERAL_ANNEAL_PATH_RE = re.compile(r"(?<![\w.-])(?:\.\.?/)*anneal/(?=[\w./*-])")
STALE_ZEROCOPY_ANNEAL_RE = re.compile(
    r"(?<![\w.-])(?:\.\.?/)*(?i:(?:google/)?zerocopy)/anneal/"
)
UNSLASHED_MAIN_ZC_ANNEAL_RE = re.compile(
    r"(?i:https?://github\.com/google/zerocopy/(?:blob|tree)/main/anneal)"
    r"(?![\w/*-])(?!\.\w)"
)
SANCTIONED_ANNEAL_PREFIX_RE = re.compile(
    r"(?:"
    r"(?<![\w.-])(?:share|\.cache|\.local/state|dashboard|bench)/"
    r"|(?:\$XDG_CACHE_HOME|\$\{XDG_CACHE_HOME\}|\$XDG_CONFIG_HOME|\$\{XDG_CONFIG_HOME\}"
    r"|\$XDG_STATE_HOME|\$\{XDG_STATE_HOME\})/"
    r"|(?<![\w.-])(?i:github\.com/google|google\.github\.io)/"
    r")$"
)
PINNED_ZC_ANNEAL_URL_RE = re.compile(
    r"(?i:https://github\.com/google/zerocopy/(?:blob|tree)/"
    r"(?:anneal-v(?:[A-Za-z0-9._-]+|<[A-Za-z0-9._-]+>)|[0-9a-f]{7,40})/$)"
)
REMOVEPREFIX_ANNEAL_RE = re.compile(r'\.removeprefix\(\s*["\']anneal/["\']\s*\)')
WORKSPACE_TREE_ANNEAL_RE = re.compile(r"[├└]── anneal/(?![\w./*-])")

ZEROCOPY_TOKEN_RE = re.compile(r"(?i:google/zerocopy)")
# Match full `https://github.com/google/zerocopy/...` URLs (case-insensitive
# on scheme/host/owner/repo) while preserving angle-bracket tag placeholders
# such as `anneal-v<version>`.
ZEROCOPY_URL_RE = re.compile(
    r"(?i:https?://github\.com/google/zerocopy)/"
    r"(?:[^\s\x60)\"'<>\]|]|<[^>\s]+>)*"
)
ZC_URL_PREFIX_RE = re.compile(r"^(?i:https://github\.com/google/zerocopy)/")
ZC_RULE1_URL_RE = re.compile(
    r"^https://github\.com/google/zerocopy/blob/(?:main|reference)/"
    r"(?:skills/(?:README\.md(?:#[a-z0-9-]+)?|vendor-lock\.json"
    r"|([a-z0-9-]+)/SKILL\.md)"
    r"|AGENTS\.md(?:#[a-z0-9-]+)?|ci/README\.md(?:#[a-z0-9-]+)?)$"
)
ZC_RULE2_PINNED_URL_RE = re.compile(
    r"^https://github\.com/google/zerocopy/(?:tree|blob)/"
    r"(?:[0-9a-f]{7,40}|anneal-v(?:[A-Za-z0-9._-]+|<[A-Za-z0-9._-]+>))/"
)
ZC_LOCAL_SKILL_IN_URL_RE = re.compile(
    r"/(?:anneal/)?skills/([a-z0-9-]+)(?:/[^#?]*)?(?:[#?]|$)"
)
ZC_RULE3_TRACKER_URL_RE = re.compile(
    r"^https://github\.com/google/zerocopy/(?:issues|discussions|pull)/\d+"
    r"(?:#[^\s\x60)\"']*)?$"
)
ZC_RULE6_PROOFS_URL_RE = re.compile(
    r"^https://github\.com/google/zerocopy/blob/main/zerocopy/proofs/"
)
ZC_SHA_CITE_RE = re.compile(r"^@[0-9a-f]{7,40}\b")
ZC_GH_SKILL_AFTER_RE = re.compile(r"^\s+skills/([a-z0-9-]+)/SKILL\.md\b")
ZC_PROVENANCE_INLINE_AFTER_RE = re.compile(
    r"^(?:\x60?'s\s+Contributing Guide\b|\x60?\s+\x60reference\x60 branch\b)"
)
ZC_PROVENANCE_EOL_POSSESSIVE_RE = re.compile(r"^\x60?'s\s*$")
ZC_PROVENANCE_NEXT_LINE_RE = re.compile(
    r"^(?:Contributing Guide\b|\x60skills/(?:|README\.md|vendor-lock\.json)\x60\]\()"
)


def _reject_duplicate_json_keys(
    pairs: list[tuple[str, object]],
) -> dict[str, object]:
    out: dict[str, object] = {}
    for key, val in pairs:
        if key in out:
            raise ValueError(f"duplicate JSON key `{key}`")
        out[key] = val
    return out


def _has_symlink_component(path: Path, stop_at: Path) -> bool:
    """Return True if `path` or any ancestor below `stop_at` is a symlink."""
    cur = path
    while True:
        if cur.is_symlink():
            return True
        if cur == stop_at or cur.parent == cur:
            return False
        cur = cur.parent


def _parse_frontmatter(text: str) -> tuple[dict[str, str] | None, str | None]:
    """Parse leading YAML frontmatter into top-level scalar fields.

    Supports single-line scalars, indented block scalars (`>`, `>-`, `>+`, `|`,
    `|-`, `|+`), and ignores indented sub-structures (nested maps or lists)
    under keys other than `name` and `description`. Uses only the Python
    standard library and returns `(fields, error)`.
    """
    lines = text.splitlines()
    if not lines or lines[0].rstrip() != "---":
        return None, "missing leading YAML frontmatter delimiter `---`"
    end_idx: int | None = None
    for idx in range(1, len(lines)):
        if lines[idx].rstrip() == "---":
            end_idx = idx
            break
    if end_idx is None:
        return None, "unclosed YAML frontmatter (missing closing `---`)"

    fields: dict[str, str] = {}
    fm_lines = lines[1:end_idx]
    i = 0
    while i < len(fm_lines):
        raw = fm_lines[i]
        if not raw.strip() or raw.lstrip().startswith("#"):
            i += 1
            continue
        if raw[0].isspace():
            return None, f"unexpected indentation in frontmatter line {i + 2}"
        if ":" not in raw:
            return None, f"malformed frontmatter line {i + 2}: `{raw.strip()}`"
        key, rest = raw.split(":", 1)
        key = key.strip()
        if not key:
            return None, f"empty frontmatter key on line {i + 2}"
        if key in fields:
            return None, f"duplicate frontmatter key `{key}`"
        val = rest.strip()
        if val in (">", ">-", ">+", "|", "|-", "|+"):
            block: list[str] = []
            i += 1
            while i < len(fm_lines):
                nxt = fm_lines[i]
                if not nxt.strip():
                    block.append("")
                    i += 1
                elif nxt[0].isspace():
                    block.append(nxt.strip())
                    i += 1
                else:
                    break
            fields[key] = " ".join(part for part in block if part).strip()
            continue
        if not val and key not in ("name", "description"):
            # Skip indented nested YAML map/list lines for auxiliary keys.
            i += 1
            while i < len(fm_lines):
                nxt = fm_lines[i]
                if not nxt.strip() or nxt[0].isspace() or nxt.startswith("-"):
                    i += 1
                else:
                    break
            fields[key] = ""
            continue
        if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
            val = val[1:-1]
        fields[key] = val.strip()
        i += 1
    return fields, None


def _collect_md_under(
    repo_root: Path, rel_root: str, errors: list[str]
) -> list[Path]:
    """Collect regular `*.md` files under `repo_root/rel_root`, failing closed
    on symlinks.

    Uses `git ls-files -z` when inside a git worktree so untracked scratch
    files and ignored build outputs are skipped (matching
    `ci/check_fast_docs_path_sync.py`); falls back to a pruned `os.walk`
    when `.git` is absent (such as hermetic tempdirs).
    """
    base = repo_root / rel_root
    if _has_symlink_component(base, repo_root):
        errors.append(f"{rel_root}: symlinked directory is forbidden")
        return []
    if not base.exists():
        return []
    if not base.is_dir():
        errors.append(f"{rel_root}: expected directory, found non-directory")
        return []

    if (repo_root / ".git").exists():
        try:
            git_env = {
                k: v for k, v in os.environ.items() if not k.startswith("GIT_")
            }
            proc = subprocess.run(
                ["git", "ls-files", "-z", "--", rel_root],
                cwd=repo_root,
                env=git_env,
                capture_output=True,
                check=False,
                timeout=15,
            )
            if proc.returncode == 0:
                files: list[Path] = []
                for raw in proc.stdout.split(b"\x00"):
                    if not raw:
                        continue
                    rel = raw.decode("utf-8", errors="surrogateescape")
                    fpath = repo_root / rel
                    rel_parts = Path(rel).parts
                    if any(part in SKIP_DIRS for part in rel_parts[:-1]):
                        continue
                    if _has_symlink_component(fpath, repo_root):
                        kind = (
                            "Markdown file"
                            if rel.endswith(".md")
                            else "entry"
                        )
                        errors.append(
                            f"{rel}: symlinked {kind} is forbidden"
                        )
                        continue
                    if not rel.endswith(".md"):
                        continue
                    if not fpath.exists():
                        continue
                    if not fpath.is_file():
                        errors.append(f"{rel}: non-regular Markdown entry")
                        continue
                    files.append(fpath)
                return sorted(files)
        except (OSError, subprocess.TimeoutExpired):
            pass

    files = []
    for dirpath, dirnames, filenames in os.walk(base, followlinks=False):
        dpath = Path(dirpath)
        kept_dirs: list[str] = []
        for dname in sorted(dirnames):
            if dname in SKIP_DIRS:
                continue
            cand = dpath / dname
            if cand.is_symlink():
                rel = cand.relative_to(repo_root).as_posix()
                errors.append(f"{rel}: symlinked directory is forbidden")
                continue
            kept_dirs.append(dname)
        dirnames[:] = kept_dirs
        for fname in sorted(filenames):
            if not fname.endswith(".md"):
                continue
            fpath = dpath / fname
            rel = fpath.relative_to(repo_root).as_posix()
            if fpath.is_symlink():
                errors.append(f"{rel}: symlinked Markdown file is forbidden")
                continue
            if not fpath.is_file():
                errors.append(f"{rel}: non-regular Markdown entry")
                continue
            files.append(fpath)
    return sorted(files)


def _check_agents_skills_manifest(
    repo_root: Path, errors: list[str]
) -> list[Path]:
    """Validate `.agents/skills.json` and return resolved skill root dirs."""
    manifest = repo_root / ".agents" / "skills.json"
    repo_abs = repo_root.resolve()
    if _has_symlink_component(manifest, repo_root):
        errors.append(".agents/skills.json: symlinked path is forbidden")
        return []
    if not manifest.is_file():
        errors.append(".agents/skills.json: missing skill discovery manifest")
        return []
    try:
        data = json.loads(
            manifest.read_text(encoding="utf-8"),
            object_pairs_hook=_reject_duplicate_json_keys,
        )
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        errors.append(f".agents/skills.json: invalid manifest JSON: {exc}")
        return []
    if not isinstance(data, dict):
        errors.append(".agents/skills.json: root value must be a JSON object")
        return []
    entries = data.get("entries")
    if not isinstance(entries, list) or not entries:
        errors.append(
            ".agents/skills.json: `entries` must be a non-empty array"
        )
        return []

    roots: list[Path] = []
    seen_roots: set[Path] = set()
    for idx, entry in enumerate(entries):
        if not isinstance(entry, dict):
            errors.append(
                f".agents/skills.json: entries[{idx}] must be an object"
            )
            continue
        raw_path = entry.get("path")
        if not isinstance(raw_path, str) or not raw_path.strip():
            errors.append(
                f".agents/skills.json: entries[{idx}].path must be non-empty"
            )
            continue
        # Walk `raw_path` step-by-step from `.agents/` without lexical
        # `normpath` collapse, so `../link/../skills` and
        # `../nonexistent/../skills` fail closed at the offending segment.
        if os.path.isabs(raw_path) or raw_path.startswith("/") or "\\" in raw_path:
            errors.append(
                f".agents/skills.json: entries[{idx}].path escapes repo root: "
                f"`{raw_path}`"
            )
            continue
        cur = repo_abs / ".agents"
        step_err: str | None = None
        for seg in raw_path.split("/"):
            if seg in ("", "."):
                continue
            if seg == "..":
                if cur.is_symlink():
                    step_err = (
                        f".agents/skills.json: entries[{idx}].path resolves "
                        f"through a symlink: `{raw_path}`"
                    )
                    break
                if not cur.is_dir():
                    step_err = (
                        f".agents/skills.json: entries[{idx}].path does not "
                        f"exist or is not a directory: `{raw_path}`"
                    )
                    break
                if cur == repo_abs:
                    step_err = (
                        f".agents/skills.json: entries[{idx}].path escapes "
                        f"repo root: `{raw_path}`"
                    )
                    break
                cur = cur.parent
            else:
                cur = cur / seg
                if cur.is_symlink():
                    step_err = (
                        f".agents/skills.json: entries[{idx}].path resolves "
                        f"through a symlink: `{raw_path}`"
                    )
                    break
                if not cur.is_dir():
                    step_err = (
                        f".agents/skills.json: entries[{idx}].path does not "
                        f"exist or is not a directory: `{raw_path}`"
                    )
                    break
        if step_err is not None:
            errors.append(step_err)
            continue
        if cur == repo_abs:
            errors.append(
                f".agents/skills.json: entries[{idx}].path escapes repo root: "
                f"`{raw_path}`"
            )
            continue
        if _has_symlink_component(cur, repo_abs):
            errors.append(
                f".agents/skills.json: entries[{idx}].path resolves through a "
                f"symlink: `{raw_path}`"
            )
            continue
        try:
            resolved = cur.resolve()
            resolved.relative_to(repo_abs)
        except Exception:
            errors.append(
                f".agents/skills.json: entries[{idx}].path escapes repo root: "
                f"`{raw_path}`"
            )
            continue
        if not resolved.is_dir():
            errors.append(
                f".agents/skills.json: entries[{idx}].path does not exist or "
                f"is not a directory: `{raw_path}`"
            )
            continue
        if resolved in seen_roots:
            errors.append(
                f".agents/skills.json: duplicate skill root `{raw_path}`"
            )
            continue
        seen_roots.add(resolved)
        skill_mds = [
            p
            for p in sorted(resolved.iterdir())
            if not p.is_symlink()
            and p.is_dir()
            and (p / "SKILL.md").exists()
        ]
        if not skill_mds:
            rel_dir = resolved.relative_to(repo_abs).as_posix()
            errors.append(
                f".agents/skills.json: skill root `{rel_dir}` contains no "
                "`<skill>/SKILL.md` entries"
            )
            continue
        roots.append(resolved)

    for req_rel in REQUIRED_MANIFEST_SKILL_ROOTS:
        req_dir = repo_abs / req_rel
        if _has_symlink_component(req_dir, repo_abs):
            errors.append(
                f".agents/skills.json: required canonical skill root "
                f"`{req_rel}` resolves through a symlink"
            )
            continue
        if req_dir.resolve() not in seen_roots:
            errors.append(
                f".agents/skills.json: missing required canonical skill root "
                f"`{req_rel}`"
            )
    return roots


def _check_skill_files_and_frontmatter(
    repo_root: Path,
    manifest_roots: list[Path],
    errors: list[str],
) -> tuple[set[str], dict[str, Path]]:
    """Validate `SKILL.md` frontmatter and uniqueness; return `(local_skills,
    canonical_skills_map)`."""
    repo_abs = repo_root.resolve()
    # Check manifest-declared roots, canonical roots, and bundled assets/skills.
    all_roots: list[Path] = list(manifest_roots)
    for req_rel in REQUIRED_MANIFEST_SKILL_ROOTS:
        req_dir = repo_abs / req_rel
        if not _has_symlink_component(req_dir, repo_abs) and req_dir.is_dir():
            req_abs = req_dir.resolve()
            if req_abs not in all_roots:
                all_roots.append(req_abs)
    assets_skills = (
        repo_abs / "trusted" / "cargo-anneal" / "assets" / "skills"
    )
    if _has_symlink_component(assets_skills, repo_abs):
        pass
    elif assets_skills.is_dir():
        if assets_skills not in all_roots:
            all_roots.append(assets_skills)
    elif assets_skills.exists():
        errors.append(
            "trusted/cargo-anneal/assets/skills: expected directory, found "
            "non-directory"
        )

    local_skills: set[str] = set()
    manifest_seen_names: dict[str, str] = {}
    canonical_skills: dict[str, Path] = {}
    manifest_root_set = set(manifest_roots)

    for root_dir in all_roots:
        for child in sorted(root_dir.iterdir()):
            if child.name in SKIP_DIRS:
                continue
            if child.is_symlink():
                rel = child.relative_to(repo_abs).as_posix()
                errors.append(f"{rel}: symlinked skill entry is forbidden")
                continue
            if not child.is_dir():
                continue
            skill_md = child / "SKILL.md"
            if not skill_md.exists() and not skill_md.is_symlink():
                continue
            rel = skill_md.relative_to(repo_abs).as_posix()
            if skill_md.is_symlink() or not skill_md.is_file():
                errors.append(f"{rel}: SKILL.md must be a regular file")
                continue
            try:
                text = skill_md.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError) as exc:
                errors.append(f"{rel}: unreadable UTF-8 SKILL.md: {exc}")
                continue
            fields, fm_err = _parse_frontmatter(text)
            if fm_err is not None or fields is None:
                errors.append(f"{rel}: {fm_err}")
                continue
            name = fields.get("name", "")
            desc = fields.get("description", "")
            if not name:
                errors.append(f"{rel}: missing frontmatter `name`")
                continue
            if name != child.name:
                errors.append(
                    f"{rel}: frontmatter `name` (`{name}`) does not match "
                    f"directory `{child.name}`"
                )
            if not desc:
                errors.append(f"{rel}: missing frontmatter `description`")
            local_skills.add(name)
            if root_dir in manifest_root_set:
                if name in manifest_seen_names:
                    errors.append(
                        f"{rel}: duplicate skill name `{name}` (already "
                        f"defined in `{manifest_seen_names[name]}`)"
                    )
                else:
                    manifest_seen_names[name] = rel
            if root_dir == (repo_abs / "skills"):
                canonical_skills[name] = skill_md

    return local_skills, canonical_skills


def _check_bundled_skill_mirror_parity(
    repo_root: Path,
    canonical_skills: dict[str, Path],
    errors: list[str],
) -> None:
    """Ensure every bundled skill in `trusted/cargo-anneal/assets/skills/`
    matches `skills/<name>/SKILL.md` byte-for-byte."""
    assets_root = repo_root / "trusted" / "cargo-anneal" / "assets" / "skills"
    if _has_symlink_component(assets_root, repo_root):
        errors.append(
            "trusted/cargo-anneal/assets/skills: symlinked dir is forbidden"
        )
        return
    if not assets_root.is_dir():
        return
    for child in sorted(assets_root.iterdir()):
        if child.is_symlink() or not child.is_dir():
            continue
        bundled = child / "SKILL.md"
        if not bundled.exists() or bundled.is_symlink():
            continue
        name = child.name
        canonical = canonical_skills.get(name)
        rel_b = bundled.relative_to(repo_root).as_posix()
        if canonical is None or not canonical.is_file():
            errors.append(
                f"{rel_b}: bundled companion skill has no canonical "
                f"`skills/{name}/SKILL.md`"
            )
            continue
        try:
            if bundled.read_bytes() != canonical.read_bytes():
                errors.append(
                    f"{rel_b}: bundled companion skill drifted from "
                    f"`skills/{name}/SKILL.md`"
                )
        except OSError as exc:
            errors.append(f"{rel_b}: failed reading mirror bytes: {exc}")


def _check_skills_readme_catalog(
    repo_root: Path,
    manifest_roots: list[Path],
    errors: list[str],
) -> None:
    """Verify `skills/README.md` indexes every skill declared in manifest
    roots."""
    repo_abs = repo_root.resolve()
    readme = repo_abs / "skills" / "README.md"
    if _has_symlink_component(readme, repo_abs) or not readme.is_file():
        errors.append("skills/README.md: missing or non-regular skill catalog")
        return
    try:
        text = readme.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        errors.append(f"skills/README.md: unreadable UTF-8: {exc}")
        return

    linked_skills: set[Path] = set()
    for block in docs_sync._extract_prose_blocks(text):
        for _ln, target in docs_sync._iter_block_targets(block):
            if (
                not target
                or target.startswith(("#", "//"))
                or docs_sync.URI_SCHEME_RE.match(target)
                or "<" in target
                or ">" in target
            ):
                continue
            path_part = unquote(target.split("#", 1)[0].split("?", 1)[0])
            if not path_part.endswith("SKILL.md"):
                continue
            resolved = (
                (repo_abs / path_part.lstrip("/"))
                if path_part.startswith("/")
                else (readme.parent / path_part)
            )
            try:
                resolved_abs = resolved.resolve()
                resolved_abs.relative_to(repo_abs)
            except Exception:
                continue
            if resolved_abs.is_file():
                linked_skills.add(resolved_abs)

    for root_dir in manifest_roots:
        for child in sorted(root_dir.iterdir()):
            if child.is_symlink() or not child.is_dir():
                continue
            raw_skill = child / "SKILL.md"
            if raw_skill.is_symlink() or not raw_skill.is_file():
                continue
            skill_md = raw_skill.resolve()
            try:
                rel = skill_md.relative_to(repo_abs).as_posix()
            except ValueError:
                continue
            if skill_md not in linked_skills:
                errors.append(
                    f"skills/README.md: missing catalog link to `{rel}`"
                )


def _check_relative_links_for_files(
    repo_root: Path, files: list[Path], errors: list[str]
) -> None:
    """Validate relative inline and reference Markdown links in `files`."""
    repo_abs = repo_root.resolve()
    for doc in files:
        rel_doc = doc.relative_to(repo_root).as_posix()
        try:
            text = doc.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            errors.append(f"{rel_doc}: unreadable UTF-8: {exc}")
            continue
        for block in docs_sync._extract_prose_blocks(text):
            for line_no, target in docs_sync._iter_block_targets(block):
                if (
                    not target
                    or target.startswith(("#", "//"))
                    or docs_sync.URI_SCHEME_RE.match(target)
                    or "<" in target
                    or ">" in target
                ):
                    continue
                path_part = unquote(target.split("#", 1)[0].split("?", 1)[0])
                if not path_part:
                    continue
                resolved = (
                    (repo_root / path_part.lstrip("/"))
                    if path_part.startswith("/")
                    else (doc.parent / path_part)
                )
                try:
                    resolved_abs = resolved.resolve()
                    resolved_abs.relative_to(repo_abs)
                except Exception:
                    errors.append(
                        f"{rel_doc}:{line_no}: relative link escapes repo "
                        f"root: `{target}`"
                    )
                    continue
                if not resolved_abs.exists():
                    missing_rel = resolved_abs.relative_to(repo_abs).as_posix()
                    errors.append(
                        f"{rel_doc}:{line_no}: broken relative link "
                        f"`{target}` (missing `{missing_rel}`)"
                    )


def _url_has_traversal(url: str) -> bool:
    low = url.lower()
    if "\\" in url or "%2e%2e" in low or "..%2f" in low or "%2f.." in low:
        return True
    path_only = url.split("#", 1)[0].split("?", 1)[0]
    return (
        ".." in path_only.split("/")
        or ".." in unquote(path_only).split("/")
    )


def _is_span_inside(
    start: int, end: int, ranges: list[tuple[int, int]]
) -> bool:
    return any(r_start <= start and end <= r_end for r_start, r_end in ranges)


def _is_sanctioned_anneal_prefix(
    line: str,
    start: int,
) -> bool:
    """Return True when the slash-preceded `anneal/` span at `start` has an
    explicitly sanctioned install/cache/dashboard/URL prefix."""
    prefix = line[:start]
    if SANCTIONED_ANNEAL_PREFIX_RE.search(prefix):
        return True
    tok_start = (
        max((line.rfind(ch, 0, start) for ch in " \t(\x60'\"[|"), default=-1)
        + 1
    )
    return bool(PINNED_ZC_ANNEAL_URL_RE.match(line[tok_start:start].lstrip("<")))


def _stale_anneal_spans_on_line(
    rel_path: str,
    line: str,
) -> list[tuple[int, int, str]]:
    """Return non-excluded stale `anneal/` match spans `(start, end, kind)`."""
    excluded: list[tuple[int, int]] = []
    if rel_path == "skills/source-control/SKILL.md":
        for rm in REMOVEPREFIX_ANNEAL_RE.finditer(line):
            excluded.append((rm.start(), rm.end()))
    bare_excluded: list[tuple[int, int]] = []
    if rel_path == "docs/workspace-composition.md":
        for wm in WORKSPACE_TREE_ANNEAL_RE.finditer(line):
            bare_excluded.append((wm.start(), wm.end()))

    raw_hits: list[tuple[int, int, str]] = []
    for pat, kind, check_prefix in (
        (STALE_ZEROCOPY_ANNEAL_RE, "stale-zerocopy-anneal-prefix", False),
        (UNSLASHED_MAIN_ZC_ANNEAL_RE, "stale-bare-dir", False),
        (GENERAL_ANNEAL_PATH_RE, "stale-path-prefix", True),
        (BARE_ANNEAL_DIR_RE, "stale-bare-dir", True),
    ):
        for m in pat.finditer(line):
            start, end = m.start(), m.end()
            if _is_span_inside(start, end, excluded):
                continue
            if kind == "stale-bare-dir" and _is_span_inside(
                start, end, bare_excluded
            ):
                continue
            if check_prefix and _is_sanctioned_anneal_prefix(line, start):
                continue
            if kind == "stale-path-prefix":
                tail = line[start:]
                if any(
                    tail.startswith(tok)
                    and (
                        len(tail) == len(tok)
                        or not (
                            tail[len(tok)].isalnum()
                            or tail[len(tok)] in "_-."
                        )
                    )
                    for tok in NON_MONOREPO_ANNEAL_PREFIXES
                ):
                    continue
            raw_hits.append((start, end, kind))

    raw_hits.sort(key=lambda item: (item[0], -(item[1] - item[0])))
    deduped: list[tuple[int, int, str]] = []
    for start, end, kind in raw_hits:
        if deduped and start < deduped[-1][1]:
            continue
        deduped.append((start, end, kind))
    return deduped


def _check_zerocopy_span(
    rel_path: str,
    line: str,
    next_line: str,
    start: int,
    end: int,
    local_skills: set[str],
) -> str | None:
    """Return an error reason if the `google/zerocopy` occurrence at
    `[start:end]` violates the durable cross-repo rules, or None if allowed."""
    for um in ZEROCOPY_URL_RE.finditer(line):
        if um.start() <= start and end <= um.end():
            raw_url = um.group(0).rstrip(",;:*")
            if _url_has_traversal(raw_url):
                return f"path traversal in `google/zerocopy` URL: `{raw_url}`"
            url = (
                raw_url[:-1]
                if raw_url.endswith(".") and not raw_url.endswith("/..")
                else raw_url
            )
            norm_url = ZC_URL_PREFIX_RE.sub(
                "https://github.com/google/zerocopy/", url, count=1
            )
            raw_path_only = unquote(
                norm_url.split("#", 1)[0].split("?", 1)[0]
            )
            url_path_norm = "/" + "/".join(
                seg
                for seg in raw_path_only.removeprefix(
                    "https://github.com/google/zerocopy"
                ).split("/")
                if seg not in ("", ".")
            )
            m_local = ZC_LOCAL_SKILL_IN_URL_RE.search(url_path_norm)
            if m_local and m_local.group(1) in local_skills:
                return (
                    f"repo-local skill `{m_local.group(1)}` must link "
                    f"locally, not to `google/zerocopy`: `{url}`"
                )
            if ZC_RULE1_URL_RE.match(norm_url):
                return None
            if ZC_RULE2_PINNED_URL_RE.match(norm_url):
                return None
            if ZC_RULE3_TRACKER_URL_RE.match(norm_url):
                return None
            if ZC_RULE6_PROOFS_URL_RE.match(norm_url):
                return None
            return f"stale or unallowlisted `google/zerocopy` URL: `{url}`"

    ctx_before = line[max(0, start - 40) : start]
    ctx_after = line[end : min(len(line), end + 60)]
    if ZC_SHA_CITE_RE.match(ctx_after):
        return None
    if rel_path == "docs/alpha.md" and "published from `" in ctx_before:
        return None
    if "gh skill install " in ctx_before:
        m_cli = ZC_GH_SKILL_AFTER_RE.match(ctx_after)
        if m_cli:
            if m_cli.group(1) in local_skills:
                return (
                    f"repo-local skill `{m_cli.group(1)}` must not install "
                    "from `google/zerocopy`"
                )
            return None
    if ZC_PROVENANCE_INLINE_AFTER_RE.match(ctx_after):
        return None
    if ZC_PROVENANCE_EOL_POSSESSIVE_RE.match(
        ctx_after
    ) and ZC_PROVENANCE_NEXT_LINE_RE.match(next_line.lstrip()):
        return None
    if rel_path == "skills/README.md" and "pushing to `" in ctx_before:
        return None
    return (
        "stale or unallowlisted `google/zerocopy` reference: "
        f"`{line.strip()[:100]}`"
    )


def _site_fingerprint(kind: str, token: str, line: str) -> str:
    """Return a deterministic 16-hex fingerprint for one drift site."""
    payload = f"{kind}\0{token}\0{line.strip()}".encode("utf-8")
    return hashlib.sha256(payload).hexdigest()[:16]


def _scan_file_drift(
    rel_path: str,
    text: str,
    local_skills: set[str],
) -> tuple[list[tuple[int, str, str]], list[tuple[int, str, str]]]:
    """Scan one Markdown file for stale `anneal/` and `google/zerocopy` drift.

    Returns `(anneal_findings, zc_findings)` where each entry is
    `(line_no, site_fingerprint, message)`.
    """
    anneal_hits: list[tuple[int, str, str]] = []
    zc_hits: list[tuple[int, str, str]] = []

    lines = text.splitlines()
    for idx, line in enumerate(lines):
        line_no = idx + 1
        next_line = lines[idx + 1] if idx + 1 < len(lines) else ""

        for start, end, kind in _stale_anneal_spans_on_line(rel_path, line):
            snippet = line[start:end]
            fp = _site_fingerprint(kind, snippet, line)
            anneal_hits.append(
                (
                    line_no,
                    fp,
                    f"{rel_path}:{line_no}: {kind} `{snippet}`",
                )
            )

        for zm in ZEROCOPY_TOKEN_RE.finditer(line):
            reason = _check_zerocopy_span(
                rel_path, line, next_line, zm.start(), zm.end(), local_skills
            )
            if reason is not None:
                fp = _site_fingerprint(
                    "zerocopy-ref", line[zm.start() : zm.end()], line
                )
                zc_hits.append((line_no, fp, f"{rel_path}:{line_no}: {reason}"))

    return anneal_hits, zc_hits


def _apply_docs_ratchet(
    label: str,
    repo_root: Path,
    findings_by_file: dict[str, list[tuple[int, str, str]]],
    legacy_sites: Mapping[str, tuple[str, ...]],
    errors: list[str],
) -> None:
    """Enforce zero drift outside `legacy_sites` and lock each legacy file to
    its exact multiset of pre-existing site fingerprints."""
    for rel, hits in sorted(findings_by_file.items()):
        if not hits:
            continue
        if rel not in legacy_sites:
            for _ln, _fp, msg in hits:
                errors.append(msg)
            continue
        remaining = Counter(legacy_sites[rel])
        for _ln, fp, msg in hits:
            if remaining[fp] > 0:
                remaining[fp] -= 1
            else:
                errors.append(f"{msg} (new {label} site `{fp}` not in baseline)")

    for rel, expected_fps in sorted(legacy_sites.items()):
        if not (repo_root / rel).is_file():
            errors.append(
                f"{rel}: listed in {label} legacy baseline but file does not "
                "exist (remove stale entry)"
            )
            continue
        actual_counts = Counter(fp for _ln, fp, _msg in findings_by_file.get(rel, []))
        expected_counts = Counter(expected_fps)
        stale = expected_counts - actual_counts
        if stale:
            removed = ", ".join(sorted(stale.elements()))
            errors.append(
                f"{rel}: {label} legacy baseline has resolved site(s) that "
                f"must be removed: {removed}"
            )


def check_repo(
    repo_root: Path,
    *,
    strict_docs: bool = False,
    legacy_stale_anneal: Mapping[str, tuple[str, ...]] | None = None,
    legacy_zerocopy_refs: Mapping[str, tuple[str, ...]] | None = None,
) -> list[str]:
    """Run all skill and documentation drift checks against `repo_root`."""
    repo_root = repo_root.resolve()
    errors: list[str] = []

    manifest_roots = _check_agents_skills_manifest(repo_root, errors)
    local_skills, canonical_skills = _check_skill_files_and_frontmatter(
        repo_root, manifest_roots, errors
    )
    _check_bundled_skill_mirror_parity(repo_root, canonical_skills, errors)
    _check_skills_readme_catalog(repo_root, manifest_roots, errors)

    skill_rel_dirs: list[str] = [
        *REQUIRED_MANIFEST_SKILL_ROOTS,
        "trusted/cargo-anneal/assets/skills",
    ]
    for mroot in manifest_roots:
        mrel = mroot.relative_to(repo_root).as_posix()
        if mrel not in skill_rel_dirs:
            skill_rel_dirs.append(mrel)
    skill_md_files: list[Path] = []
    for rel_dir in skill_rel_dirs:
        skill_md_files.extend(_collect_md_under(repo_root, rel_dir, errors))
    skill_md_files = sorted(set(skill_md_files))
    doc_md_files = _collect_md_under(repo_root, "docs", errors)

    _check_relative_links_for_files(
        repo_root, sorted(set(skill_md_files + doc_md_files)), errors
    )

    # Skills are checked with zero legacy exemptions.
    for md in skill_md_files:
        rel = md.relative_to(repo_root).as_posix()
        try:
            text = md.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        a_hits, z_hits = _scan_file_drift(rel, text, local_skills)
        errors.extend(msg for _ln, _fp, msg in a_hits)
        errors.extend(msg for _ln, _fp, msg in z_hits)

    # Docs are checked strictly outside legacy site baselines (or strictly
    # everywhere when `strict_docs=True`).
    docs_anneal_by_file: dict[str, list[tuple[int, str, str]]] = {}
    docs_zc_by_file: dict[str, list[tuple[int, str, str]]] = {}
    for md in doc_md_files:
        rel = md.relative_to(repo_root).as_posix()
        try:
            text = md.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue
        a_hits, z_hits = _scan_file_drift(rel, text, local_skills)
        if a_hits:
            docs_anneal_by_file[rel] = a_hits
        if z_hits:
            docs_zc_by_file[rel] = z_hits

    eff_anneal = (
        {}
        if strict_docs
        else (
            LEGACY_DOCS_STALE_ANNEAL
            if legacy_stale_anneal is None
            else legacy_stale_anneal
        )
    )
    eff_zc = (
        {}
        if strict_docs
        else (
            LEGACY_DOCS_ZEROCOPY_REFS
            if legacy_zerocopy_refs is None
            else legacy_zerocopy_refs
        )
    )
    _apply_docs_ratchet(
        "stale-anneal", repo_root, docs_anneal_by_file, eff_anneal, errors
    )
    _apply_docs_ratchet(
        "zerocopy-ref", repo_root, docs_zc_by_file, eff_zc, errors
    )
    return errors


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Check companion skills and docs for post-split drift and broken "
            "references"
        )
    )
    ap.add_argument("--repo-root", default=str(REPO_ROOT))
    ap.add_argument(
        "--strict-docs",
        action="store_true",
        help="Fail on all legacy docs/ stale-path and zerocopy-ref sites",
    )
    args = ap.parse_args(argv)
    errs = check_repo(
        Path(args.repo_root).resolve(),
        strict_docs=args.strict_docs,
    )
    if errs:
        for err in errs:
            print(f"ERROR: {err}", file=sys.stderr)
        return 1
    print("check_skills_and_docs: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
