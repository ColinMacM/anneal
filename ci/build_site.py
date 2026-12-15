#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage `site/`, `ACKNOWLEDGMENTS.md`, and agent entrypoints, then run Zola.

Anneal forbids symlinks repository-wide and keeps `ACKNOWLEDGMENTS.md`,
`README.md`, `docs/`, and bundled user `SKILL.md` files at their canonical
repository locations as single sources of truth. This script copies `site/`
into a temporary directory, converts `ACKNOWLEDGMENTS.md` into a template-safe
Zola page at `site/content/acknowledgments.md`, generates machine-readable agent
entrypoints (`llms.txt`, `llms-full.txt`, `robots.txt`, `skills/*/SKILL.md`,
`.well-known/agent-skills/index.json`, and `.well-known/security.txt`), and
invokes `zola check`, `zola build`, or `zola serve`.
"""

from __future__ import annotations

import argparse
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib

DEFAULT_BASE_URL = "https://anneal.rs"
GITHUB_REPO_URL = "https://github.com/google/anneal"
GITHUB_RAW_URL = "https://raw.githubusercontent.com/google/anneal/main"
AGENT_SKILLS_SCHEMA_URL = (
    "https://schemas.agentskills.io/discovery/0.2.0/schema.json"
)
SECURITY_TXT_EXPIRES = "2027-12-08T00:00:00Z"
LLMS_FULL_MAX_BYTES = 150 * 1024  # 153,600 bytes

# Explicit allowlist of user-facing skills published on anneal.rs.
# Contributor-only skills (`change-review`, `source-control`, `trust-review`)
# are intentionally excluded.
USER_SKILLS: tuple[tuple[str, str], ...] = (
    ("cargo-anneal", "trusted/cargo-anneal/skills/cargo-anneal/SKILL.md"),
    ("spec-authoring", "trusted/cargo-anneal/assets/skills/spec-authoring/SKILL.md"),
    ("proof-scaling", "trusted/cargo-anneal/assets/skills/proof-scaling/SKILL.md"),
    ("boundary-audit", "trusted/cargo-anneal/assets/skills/boundary-audit/SKILL.md"),
    ("report-upstream", "trusted/cargo-anneal/assets/skills/report-upstream/SKILL.md"),
)

CORE_DOCS: tuple[tuple[str, str, str], ...] = (
    ("README", "README.md",
     "Project overview, trust model summary, and documentation map."),
    ("Alpha Guide", "docs/alpha.md",
     "Installation, CLI flags, supported Rust subset (Profile v1 and "
     "experimental Profile v2), and Receipt v3 inspection."),
    ("MIR Coverage Matrix", "docs/generated/mir_coverage.md",
     "Auto-generated matrix of Rust MIR constructs captured and modeled in "
     "Lean 4."),
    ("How Anneal Earns Your Trust", "docs/how-anneal-earns-trust.md",
     "Assurance model, trusted computing base components, formal grounding, "
     "and continuous checking."),
    ("Out-of-Tree Extensibility Quickstart", "docs/extensibility-quickstart.md",
     "Using out-of-tree `--spec-file` and `--proof-file` modules outside "
     "`trusted/`."),
)

OPTIONAL_DOCS: tuple[tuple[str, str, str], ...] = (
    ("Project Principles", "PRINCIPLES.md",
     "Mission, conditional correctness promise, and design priorities."),
    ("Threat Model", "THREAT_MODEL.md",
     "Adversarial assumptions, bounded human review surface, and explicit "
     "boundaries."),
    ("Semantics Profile Card", "docs/semantics/PROFILE_CARD.md",
     "Detailed specification of Anneal's MIR semantics profiles and "
     "assumptions."),
)

FRONTMATTER = (
    '+++\n'
    'title = "Acknowledgments"\n'
    'template = "acknowledgments.html"\n'
    'path = "acknowledgments"\n'
    '+++\n\n'
)
FENCE_RE = re.compile(r"^\s*(`{3,}|~{3,})(.*)$")
# Match CommonMark inline links, including optional inner whitespace,
# angle-bracketed destinations (`<path>`), and optional link titles (`"..."`,
# `'...'`, or `(...)`).
INLINE_LINK_RE = re.compile(
    r"(\]\(\s*)(?:<([^>\n]+)>|([^)\s]+))"
    r"(\s*(?:(?:\"[^\"\\]*(?:\\.[^\"\\]*)*\""
    r"|'[^'\\]*(?:\\.[^'\\]*)*'"
    r"|\([^)\\]*(?:\\.[^)\\]*)*\))\s*)?\))"
)
# Exclude GFM footnote definitions (`[^1]: ...`) via `(?!\^)`.
REFDEF_RE = re.compile(
    r"^(\s{0,3}\[(?!\^)[^\]]+\]:\s*)(?:<([^>\n]+)>|(\S+))(.*)$"
)
CODE_SPAN_RE = re.compile(r"`+[^`]*`+")
DISPLAY_MATH_RE = re.compile(r"\$\$.+?\$\$")
# Exact pandoc `tex_math_dollars` inline math grammar: opening `$` is not
# escaped and not followed by whitespace; closing `$` is not escaped, not
# preceded by whitespace, and not immediately followed by an ASCII digit (so
# currency phrases like `$5 or $10` pass while `$\mathbb{F}_2$` and `$x+1$`
# fail closed).
INLINE_MATH_RE = re.compile(
    r"(?<!\\)\$(?=\S)(?:[^$\\]|\\.)*?(?<=[^\s\\])\$(?![0-9])"
)
# Zola evaluates Tera delimiters across page Markdown before rendering, even
# inside code spans and fences; rejecting `{%` also prevents `{% endraw %}`
# breakout from the defense-in-depth `{% raw %}` wrapper.
TERA_RE = re.compile(r"\{\{|\{%|\{#")


class BuildError(Exception):
    """Raised when staged site inputs or agent entrypoints fail validation."""


@dataclass(frozen=True)
class StagedSkill:
    """Validated user-facing `SKILL.md` prepared for site publication."""

    name: str
    source_rel: str
    description: str
    raw_bytes: bytes
    digest: str
    body: str


def normalize_base_url(base_url: str) -> str:
    """Normalize a site base URL by stripping whitespace and trailing `/`."""
    normalized = base_url.strip().rstrip("/")
    if not normalized.startswith(("http://", "https://")):
        raise BuildError(f"base URL must use http:// or https://: {base_url!r}")
    _, _, rest = normalized.partition("://")
    if not rest or rest.startswith("/"):
        raise BuildError(f"base URL is missing a host: {base_url!r}")
    return normalized


def _has_symlink_component(path: Path, root: Path) -> bool:
    """Return True if `path` or any ancestor under `root` is a symlink."""
    cur = root
    for part in path.relative_to(root).parts:
        cur = cur / part
        if cur.is_symlink():
            return True
    return False


def _require_repo_file(repo_root: Path, rel_path: str) -> Path:
    """Verify `rel_path` is a non-symlink regular file inside `repo_root`."""
    if os.path.isabs(rel_path):
        raise BuildError(f"repository path must be relative: {rel_path}")
    candidate = repo_root / rel_path
    try:
        candidate.relative_to(repo_root)
    except ValueError as e:
        raise BuildError(f"path escapes repository root: {rel_path}") from e
    if _has_symlink_component(candidate, repo_root):
        raise BuildError(f"symlinked path is forbidden: {rel_path}")
    if not candidate.is_file():
        raise BuildError(f"missing required repository file: {rel_path}")
    try:
        candidate.resolve().relative_to(repo_root.resolve())
    except ValueError as e:
        raise BuildError(f"path escapes repository root: {rel_path}") from e
    return candidate


def _fence(line: str) -> str | None:
    """Return the fence delimiter char if `line` opens/closes a code fence."""
    m = FENCE_RE.match(line)
    if not m or (m.group(1)[0] == "`" and "`" in m.group(2)):
        return None
    return m.group(1)[0]


def _resolve_link(
    target: str, repo_root: Path, source_dir: Path | None = None
) -> str:
    """Resolve a Markdown link target, rewriting verified repo-relative paths."""
    if target.startswith(("http://", "https://", "mailto:", "#")):
        return target
    path_part, _, fragment = target.partition("#")
    if not path_part:
        return target
    if os.path.isabs(path_part):
        raise BuildError(f"relative link escapes repository root: {target}")
    base_dir = (source_dir if source_dir is not None else repo_root).resolve()
    full = (base_dir / path_part).resolve()
    try:
        rel_posix = full.relative_to(repo_root.resolve()).as_posix()
    except ValueError as e:
        raise BuildError(
            f"relative link escapes repository root: {target}"
        ) from e
    if not full.exists():
        raise BuildError(f"relative link target does not exist: {target}")
    if rel_posix == ".":
        url = GITHUB_REPO_URL
    else:
        kind = "tree" if full.is_dir() else "blob"
        url = f"{GITHUB_REPO_URL}/{kind}/main/{rel_posix}"
    return f"{url}#{fragment}" if fragment else url


def _replace_link_match(
    m: re.Match[str], repo_root: Path, source_dir: Path | None = None
) -> str:
    """Resolve group 2 (`<dest>`) or group 3 (`dest`) preserving wrappers."""
    if m.group(2) is not None:
        resolved = _resolve_link(m.group(2), repo_root, source_dir)
        return f"{m.group(1)}<{resolved}>{m.group(4)}"
    resolved = _resolve_link(m.group(3), repo_root, source_dir)
    return f"{m.group(1)}{resolved}{m.group(4)}"


def _rewrite_inline_links(
    line: str, repo_root: Path, source_dir: Path | None = None
) -> str:
    """Rewrite inline links outside backtick code spans on a single line."""
    parts: list[str] = []
    pos = 0
    sub = lambda s: INLINE_LINK_RE.sub(
        lambda m: _replace_link_match(m, repo_root, source_dir), s
    )
    for code_match in CODE_SPAN_RE.finditer(line):
        parts.append(sub(line[pos:code_match.start()]))
        parts.append(code_match.group(0))
        pos = code_match.end()
    parts.append(sub(line[pos:]))
    return "".join(parts)


def _strip_leading_html_comments(lines: list[str]) -> int:
    """Return index of first non-blank, non-HTML-comment line."""
    i = 0
    while i < len(lines):
        if not lines[i].strip():
            i += 1
            continue
        if lines[i].lstrip().startswith("<!--"):
            while "-->" not in lines[i]:
                i += 1
                if i >= len(lines):
                    raise BuildError("unterminated leading HTML comment")
            i += 1
            continue
        break
    return i


def _rewrite_markdown_links(
    lines: list[str], repo_root: Path, source_dir: Path | None = None
) -> list[str]:
    """Rewrite repo-relative Markdown links outside code fences."""
    out: list[str] = []
    in_fence: str | None = None
    for line in lines:
        tok = _fence(line)
        if tok is not None:
            in_fence = tok if in_fence is None else (
                None if in_fence == tok else in_fence
            )
            out.append(line)
            continue
        if in_fence is not None:
            out.append(line)
            continue
        ref_match = REFDEF_RE.match(line)
        out.append(
            _replace_link_match(ref_match, repo_root, source_dir)
            if ref_match
            else _rewrite_inline_links(line, repo_root, source_dir)
        )
    return out


def parse_skill_frontmatter(text: str, rel_path: str) -> tuple[str, str, str]:
    """Parse leading YAML frontmatter into `(name, description, body)`."""
    lines = text.splitlines()
    if not lines or lines[0].rstrip() != "---":
        raise BuildError(f"{rel_path}: missing leading YAML frontmatter `---`")
    end_idx = next(
        (idx for idx in range(1, len(lines)) if lines[idx].rstrip() == "---"),
        None,
    )
    if end_idx is None:
        raise BuildError(f"{rel_path}: unclosed YAML frontmatter")

    fields: dict[str, str] = {}
    fm_lines = lines[1:end_idx]
    i = 0
    while i < len(fm_lines):
        raw = fm_lines[i]
        if not raw.strip() or raw.lstrip().startswith("#"):
            i += 1
            continue
        if raw[0].isspace() or ":" not in raw:
            raise BuildError(f"{rel_path}: malformed frontmatter line {i + 2}")
        key, rest = (part.strip() for part in raw.split(":", 1))
        if not key or key in fields:
            raise BuildError(
                f"{rel_path}: empty or duplicate frontmatter key `{key}`"
            )
        if rest in (">", ">-", ">+", "|", "|-", "|+"):
            block: list[str] = []
            i += 1
            while i < len(fm_lines) and (
                not fm_lines[i].strip() or fm_lines[i][0].isspace()
            ):
                if fm_lines[i].strip():
                    block.append(fm_lines[i].strip())
                i += 1
            fields[key] = " ".join(block).strip()
            continue
        if not rest and key not in ("name", "description"):
            i += 1
            while i < len(fm_lines) and (
                not fm_lines[i].strip()
                or fm_lines[i][0].isspace()
                or fm_lines[i].startswith("-")
            ):
                i += 1
            fields[key] = ""
            continue
        if len(rest) >= 2 and rest[0] == rest[-1] and rest[0] in ("'", '"'):
            rest = rest[1:-1]
        fields[key] = rest.strip()
        i += 1

    name = fields.get("name", "").strip()
    description = " ".join(fields.get("description", "").split())
    if not name:
        raise BuildError(f"{rel_path}: missing frontmatter `name`")
    if not description:
        raise BuildError(f"{rel_path}: missing frontmatter `description`")
    return name, description, "\n".join(lines[end_idx + 1:]).strip("\n")


def load_user_skills(repo_root: Path) -> list[StagedSkill]:
    """Load and validate the exact user-facing `SKILL.md` allowlist."""
    staged: list[StagedSkill] = []
    for expected_name, rel_path in USER_SKILLS:
        raw_bytes = _require_repo_file(repo_root, rel_path).read_bytes()
        try:
            text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError as e:
            raise BuildError(f"{rel_path}: invalid UTF-8") from e
        parsed_name, description, body = parse_skill_frontmatter(text, rel_path)
        if parsed_name != expected_name:
            raise BuildError(
                f"{rel_path}: frontmatter `name` {parsed_name!r} does not "
                f"match expected {expected_name!r}"
            )
        digest = f"sha256:{hashlib.sha256(raw_bytes).hexdigest()}"
        staged.append(
            StagedSkill(expected_name, rel_path, description, raw_bytes,
                        digest, body)
        )
    return staged


def render_llms_txt(
    repo_root: Path, base_url: str, skills: Sequence[StagedSkill]
) -> bytes:
    """Render `llms.txt` following the `llmstxt.org` specification."""
    base = normalize_base_url(base_url)
    for _, rel_path, _ in CORE_DOCS + OPTIONAL_DOCS:
        _require_repo_file(repo_root, rel_path)
    _require_repo_file(repo_root, "SECURITY.md")

    lines = [
        "# Anneal",
        "",
        ("> Formal verification for Rust programs in Lean 4 (alpha software "
         "— soundness not yet promised or independently audited). Prove "
         "`unsafe` Rust code is free of undefined behavior and obeys explicit "
         "contracts via `cargo anneal verify`."),
        "",
        ("Anneal checks a Rust program against an explicit Lean 4 "
         "specification and proof, emitting a Receipt Schema v3 audit record "
         "of what was proven, assumed, or rejected. Today's default profile "
         "verifies a pointer-free scalar subset of Rust, while an "
         "experimental second profile adds borrowed slices and raw pointers "
         "without a pointer aliasing model."),
        "",
        "- **Platform:** x86-64 Linux (glibc).",
        f"- **Repository:** `{GITHUB_REPO_URL}`.",
        ("- **Install:** `cargo install --locked cargo-anneal@<version>` "
         "(prerelease from crates.io), then `cargo anneal setup`."),
        ("- **Quickstart:** `cargo anneal init --standalone` followed by "
         "`cargo anneal verify`."),
        ("- **Agent skills CLI:** Run `cargo anneal skill` (or `cargo anneal "
         "skill list`) to print bundled user skills directly from the "
         "installed binary."),
        (f"- **Skill discovery index:** "
         f"`{base}/.well-known/agent-skills/index.json` (Agent Skills "
         "Discovery v0.2.0 with SHA-256 digests)."),
        ("- **Alpha caveat:** Fail-closed on unsupported Rust constructs; "
         "receipts stamp `capture_alpha`; do not treat alpha runs as a "
         "production soundness guarantee."),
        (f"- **Security reporting:** `https://g.co/vulnz` "
         f"(see `{base}/.well-known/security.txt`)."),
        "",
        "## Agent Skills",
        "",
        "User-facing skills for verifying downstream Rust crates with Anneal:",
        "",
        *(
            f"- [{s.name}]({base}/skills/{s.name}/SKILL.md): {s.description}"
            for s in skills
        ),
        "",
        "## Core Documentation",
        "",
        *(
            f"- [{title}]({GITHUB_RAW_URL}/{rel}): {desc}"
            for title, rel, desc in CORE_DOCS
        ),
        "",
        "## Optional",
        "",
        *(
            f"- [{title}]({GITHUB_RAW_URL}/{rel}): {desc}"
            for title, rel, desc in OPTIONAL_DOCS
        ),
        (f"- [Acknowledgments]({base}/acknowledgments/): External papers, "
         "tools, and libraries that shaped Anneal."),
        (f"- [Blog]({base}/blog/): Technical notes and updates "
         f"(Atom: `{base}/blog/atom.xml`, RSS: `{base}/blog/rss.xml`)."),
        f"- [Benchmarks]({base}/bench/): Verification performance dashboards.",
        (f"- [Full Concise User Bundle]({base}/llms-full.txt): Single-file "
         "Markdown bundle combining README, the `cargo-anneal` skill, and "
         "the MIR coverage matrix."),
    ]
    return ("\n".join(lines) + "\n").encode("utf-8")


def _prepare_bundled_markdown(repo_root: Path, rel_path: str) -> str:
    """Read a repo Markdown doc, strip leading HTML comments, rewrite links."""
    path = _require_repo_file(repo_root, rel_path)
    lines = path.read_text(encoding="utf-8").splitlines()
    start = _strip_leading_html_comments(lines)
    rewritten = _rewrite_markdown_links(
        lines[start:], repo_root, source_dir=path.parent
    )
    return "\n".join(rewritten).strip("\n")


def render_llms_full_txt(
    repo_root: Path,
    base_url: str,
    skills: Sequence[StagedSkill],
    max_bytes: int = LLMS_FULL_MAX_BYTES,
) -> bytes:
    """Render concise single-file `llms-full.txt` user bundle with size cap."""
    base = normalize_base_url(base_url)
    primary = next((s for s in skills if s.name == "cargo-anneal"), None)
    if primary is None:
        raise BuildError("missing primary `cargo-anneal` skill for llms-full")

    readme_body = _prepare_bundled_markdown(repo_root, "README.md")
    mir_cov_body = _prepare_bundled_markdown(
        repo_root, "docs/generated/mir_coverage.md"
    )
    skill_body = "\n".join(
        _rewrite_markdown_links(
            primary.body.splitlines(),
            repo_root,
            source_dir=(repo_root / primary.source_rel).parent,
        )
    ).strip("\n")

    header = (
        "# Anneal — Full Concise User Documentation Bundle\n\n"
        f"> Index: {base}/llms.txt\n"
        "> Alpha software — soundness not yet promised or independently "
        "audited. Do not treat alpha runs as a production soundness "
        "guarantee.\n\n"
        "This file bundles Anneal's concise user-facing documentation: "
        "`README.md`, the `cargo-anneal` user skill "
        "(`trusted/cargo-anneal/skills/cargo-anneal/SKILL.md`), and the "
        "auto-generated MIR coverage matrix (`docs/generated/mir_coverage.md`)."
    )
    payload = (
        f"{header}\n\n---\n\n{readme_body}\n\n"
        f"---\n\n{skill_body}\n\n---\n\n{mir_cov_body}\n"
    ).encode("utf-8")
    if len(payload) > max_bytes:
        raise BuildError(
            f"llms-full.txt size {len(payload)} bytes exceeds cap of "
            f"{max_bytes} bytes"
        )
    return payload


def render_agent_skills_index(
    base_url: str, skills: Sequence[StagedSkill]
) -> bytes:
    """Render `.well-known/agent-skills/index.json` (agentskills.io v0.2.0)."""
    base = normalize_base_url(base_url)
    payload = {
        "$schema": AGENT_SKILLS_SCHEMA_URL,
        "skills": [
            {
                "name": s.name,
                "type": "skill-md",
                "description": s.description,
                "url": f"{base}/skills/{s.name}/SKILL.md",
                "digest": s.digest,
            }
            for s in skills
        ],
    }
    return (json.dumps(payload, indent=2) + "\n").encode("utf-8")


def render_security_txt(repo_root: Path, base_url: str) -> bytes:
    """Render RFC 9116 `.well-known/security.txt`."""
    base = normalize_base_url(base_url)
    _require_repo_file(repo_root, "SECURITY.md")
    lines = [
        "Contact: https://g.co/vulnz",
        f"Policy: {GITHUB_REPO_URL}/blob/main/SECURITY.md",
        f"Canonical: {base}/.well-known/security.txt",
        "Preferred-Languages: en",
        f"Expires: {SECURITY_TXT_EXPIRES}",
    ]
    return ("\n".join(lines) + "\n").encode("utf-8")


def render_robots_txt(repo_root: Path, base_url: str) -> bytes:
    """Render `robots.txt`, including `Sitemap:` when Zola generates one."""
    base = normalize_base_url(base_url)
    zola_toml = _require_repo_file(repo_root, "site/zola.toml")
    try:
        config = tomllib.loads(zola_toml.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as e:
        raise BuildError(f"invalid site/zola.toml: {e}") from e
    lines = ["User-agent: *", "Allow: /"]
    if config.get("generate_sitemap", True):
        lines.append(f"Sitemap: {base}/sitemap.xml")
    return ("\n".join(lines) + "\n").encode("utf-8")


def build_agent_entrypoints(
    repo_root: Path,
    base_url: str = DEFAULT_BASE_URL,
    *,
    llms_full_max_bytes: int = LLMS_FULL_MAX_BYTES,
) -> dict[str, bytes]:
    """Generate all site agent-discovery files as relative-path -> bytes."""
    base = normalize_base_url(base_url)
    skills = load_user_skills(repo_root)
    files: dict[str, bytes] = {
        "llms.txt": render_llms_txt(repo_root, base, skills),
        "llms-full.txt": render_llms_full_txt(
            repo_root, base, skills, max_bytes=llms_full_max_bytes
        ),
        "robots.txt": render_robots_txt(repo_root, base),
        ".well-known/security.txt": render_security_txt(repo_root, base),
        ".well-known/agent-skills/index.json": render_agent_skills_index(
            base, skills
        ),
    }
    for skill in skills:
        files[f"skills/{skill.name}/SKILL.md"] = skill.raw_bytes
    return files


def write_agent_entrypoints(
    dest_root: Path, files: Mapping[str, bytes]
) -> None:
    """Write generated entrypoint files safely under `dest_root`."""
    dest_abs = dest_root.resolve()
    dest_root.mkdir(parents=True, exist_ok=True)
    for rel_path, content in files.items():
        if os.path.isabs(rel_path):
            raise BuildError(f"entrypoint path must be relative: {rel_path}")
        target = dest_root / rel_path
        try:
            target.resolve().relative_to(dest_abs)
        except ValueError as e:
            raise BuildError(
                f"entrypoint path escapes output directory: {rel_path}"
            ) from e
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.is_symlink():
            raise BuildError(f"refusing to overwrite symlink: {target}")
        target.write_bytes(content)


def transform_acknowledgments(text: str, repo_root: Path) -> str:
    """Validate and convert root `ACKNOWLEDGMENTS.md` to a Zola page."""
    lines = text.splitlines()
    i = _strip_leading_html_comments(lines)
    if i >= len(lines) or lines[i].strip() != "# Acknowledgments":
        raise BuildError(
            "ACKNOWLEDGMENTS.md must start with '# Acknowledgments' after "
            "leading HTML comments"
        )

    body = lines[i + 1:]
    for line_no, line in enumerate(body, i + 2):
        if TERA_RE.search(line):
            raise BuildError(
                f"ACKNOWLEDGMENTS.md:{line_no}: Tera delimiter ({{{{, {{%, "
                "or {#) is not allowed; Zola evaluates page content as Tera"
            )

    out: list[str] = []
    in_fence: str | None = None
    for line_no, line in enumerate(body, i + 2):
        tok = _fence(line)
        if tok is not None:
            in_fence = tok if in_fence is None else (
                None if in_fence == tok else in_fence
            )
            out.append(line)
            continue
        if in_fence is not None:
            out.append(line)
            continue
        visible = CODE_SPAN_RE.sub("", line)
        if DISPLAY_MATH_RE.search(visible) or INLINE_MATH_RE.search(visible):
            raise BuildError(
                f"ACKNOWLEDGMENTS.md:{line_no}: GFM $...$ math does not "
                "render in Zola; use Unicode such as 𝔽₂"
            )
        ref_match = REFDEF_RE.match(line)
        out.append(
            _replace_link_match(ref_match, repo_root)
            if ref_match
            else _rewrite_inline_links(line, repo_root)
        )

    rendered_body = "\n".join(out).strip("\n")
    return f"{FRONTMATTER}{{% raw %}}\n{rendered_body}\n{{% endraw %}}\n"


def _make_tree_owner_writable(root: Path) -> None:
    """Ensure staged copies from read-only source trees are writable."""
    for dirpath, _, filenames in os.walk(root):
        dpath = Path(dirpath)
        os.chmod(dpath, stat.S_IMODE(dpath.stat().st_mode) | stat.S_IRWXU)
        for name in filenames:
            fpath = dpath / name
            fmode = stat.S_IMODE(fpath.stat().st_mode)
            os.chmod(fpath, fmode | stat.S_IRUSR | stat.S_IWUSR)


def stage_site(
    repo_root: Path,
    temp_dir: Path,
    base_url: str = DEFAULT_BASE_URL,
    *,
    entrypoints: Mapping[str, bytes] | None = None,
) -> Path:
    """Copy `site/` into `temp_dir` and generate derived site files."""
    site_src = repo_root / "site"
    ack_src = repo_root / "ACKNOWLEDGMENTS.md"
    if not site_src.is_dir():
        raise BuildError(f"missing site directory: {site_src}")
    if not ack_src.is_file():
        raise BuildError(f"missing root acknowledgments file: {ack_src}")
    if entrypoints is None:
        entrypoints = build_agent_entrypoints(repo_root, base_url)
    staged = temp_dir / "site"
    shutil.copytree(site_src, staged, symlinks=False)
    _make_tree_owner_writable(staged)
    ack_text = ack_src.read_text(encoding="utf-8")
    (staged / "content" / "acknowledgments.md").write_text(
        transform_acknowledgments(ack_text, repo_root), encoding="utf-8"
    )
    write_agent_entrypoints(staged / "static", entrypoints)
    return staged


def main(argv: list[str] | None = None) -> int:
    default_root = str(Path(__file__).resolve().parents[1])
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
    sub = parser.add_subparsers(dest="cmd", required=True)

    build_p = sub.add_parser("build", help="check and/or build the site")
    build_p.add_argument(
        "--base-url", default=DEFAULT_BASE_URL,
        help=f"base URL for `zola build` (default: {DEFAULT_BASE_URL})",
    )
    build_p.add_argument("--output-dir", required=True,
                         help="output directory for `zola build`")
    build_p.add_argument("--check", action="store_true",
                         help="run `zola check --skip-external-links` first")
    build_p.add_argument("--repo-root", default=default_root,
                         help="repository root (default: script parent dir)")

    serve_p = sub.add_parser("serve", help="preview the site locally")
    serve_p.add_argument("--port", default="1111", help="local server port")
    serve_p.add_argument("--interface", default="127.0.0.1",
                         help="bind interface")
    serve_p.add_argument("--repo-root", default=default_root,
                         help="repository root (default: script parent dir)")

    args = parser.parse_args(argv)
    repo_root = Path(args.repo_root).resolve()
    zola = os.environ.get("ZOLA", "zola")

    try:
        with tempfile.TemporaryDirectory(prefix="anneal-site-stage-") as td:
            if args.cmd == "build":
                base_url = normalize_base_url(args.base_url)
                entrypoints = build_agent_entrypoints(repo_root, base_url)
                staged = stage_site(
                    repo_root, Path(td), base_url=base_url,
                    entrypoints=entrypoints,
                )
                out_dir = Path(args.output_dir).resolve()
                if args.check:
                    subprocess.run(
                        [zola, "check", "--skip-external-links"],
                        cwd=staged, check=True,
                    )
                subprocess.run(
                    [zola, "build", "--base-url", base_url,
                     "--output-dir", str(out_dir)],
                    cwd=staged, check=True,
                )
                # Emit generated entrypoints directly into `output_dir` after
                # `zola build` so leading-dot directories (`.well-known/`) are
                # guaranteed present regardless of Zola's dotfile handling.
                write_agent_entrypoints(out_dir, entrypoints)
            else:
                serve_base_url = normalize_base_url(
                    f"http://{args.interface}:{args.port}"
                )
                staged = stage_site(repo_root, Path(td), base_url=serve_base_url)
                print(
                    "note: staged into a temporary directory; re-run after "
                    "editing ACKNOWLEDGMENTS.md, site/, or agent entrypoint "
                    "sources.",
                    file=sys.stderr,
                )
                subprocess.run(
                    [zola, "serve", "--port", args.port,
                     "--interface", args.interface],
                    cwd=staged, check=True,
                )
    except (BuildError, FileNotFoundError) as e:
        print(f"build_site: error: {e}", file=sys.stderr)
        return 2
    except subprocess.CalledProcessError as e:
        return e.returncode or 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
