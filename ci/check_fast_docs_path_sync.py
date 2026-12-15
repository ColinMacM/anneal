#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Fast check validating relative Markdown links and post-split path hygiene."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parent.parent
# Match inline links with optional nested brackets, angle-bracket or balanced-
# paren targets, and double-quoted, single-quoted, or parenthesized titles.
MD_LINK_RE = re.compile(
    r"(?<!!)\[(?:[^\[\]]|\[[^\[\]]*\])+\]"
    r"\((?:<([^>]+)>|((?:[^()\s]|\([^()\s]*\))+))"
    r"(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^)]*\)))?\)"
)
REF_DEF_RE = re.compile(
    r"^ {0,3}\[(?!\^)[^\]]+\]:\s*(?:<([^>]+)>|([^\s]+))"
    r"(?:\s+(?:\"[^\"]*\"|'[^']*'|\([^)]*\)))?\s*$"
)
LIST_ITEM_RE = re.compile(r"^\s*(?:[-*+]|\d+[.)])\s")
ATX_HEADING_RE = re.compile(r"^ {0,3}#{1,6}(?:[ \t]|$)")
PRE_OPEN_RE = re.compile(r"^ {0,3}<pre(?:\s|>|$)", re.IGNORECASE)
PRE_CLOSE_RE = re.compile(r"</pre>", re.IGNORECASE)
FENCE_OPEN_RE = re.compile(r"^([ \t]*)(`{3,}|~{3,})(.*)$")
FENCE_CLOSE_RE = re.compile(r"^([ \t]*)(`{3,}|~{3,})\s*$")
URI_SCHEME_RE = re.compile(r"^[A-Za-z][A-Za-z0-9+.-]*:")


def _indent_cols(ws: str) -> int:
    cols = 0
    for ch in ws:
        cols += 4 if ch == "\t" else 1
    return cols


def _find_exact_backtick_run(text: str, start: int, tick_len: int) -> int:
    """Return index of the next backtick run of exact length `tick_len`, or -1."""
    n = len(text)
    pos = start
    while pos < n:
        idx = text.find("`", pos)
        if idx == -1:
            return -1
        end = idx
        while end < n and text[end] == "`":
            end += 1
        if end - idx == tick_len:
            return idx
        pos = end
    return -1


def _find_html_comment_end(text: str, start: int) -> int:
    """Return exclusive end index of an HTML comment at `start`, or -1.

    Supports HTML5/CommonMark self-closed comments (`<!-->` and `<!--->`) as
    well as standard `<!-- ... -->` comments.
    """
    if text.startswith("<!-->", start):
        return start + 5
    if text.startswith("<!--->", start):
        return start + 6
    end = text.find("-->", start + 4)
    return (end + 3) if end != -1 else -1


def _neutralize_inline_code_and_html_comments(text: str) -> str:
    """Neutralize inline code spans and HTML comments left-to-right.

    Running a single left-to-right pass ensures:
    - Backtick-quoted HTML comments (such as `` `<!-- foo -->` ``) are
      consumed as inline code rather than stripped as comments;
    - Unmatched backtick runs emit literally and continue scanning rather than
      aborting neutralization for the rest of the paragraph;
    - Non-newline characters inside inline code become `'x'` so links whose
      entire label is inline code (``[`path`](path)``) stay non-empty and are
      still validated by `MD_LINK_RE`;
    - Real HTML comments outside inline code (including `<!-->` and `<!--->`)
      become spaces while preserving every newline.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] == "`":
            j = i
            while j < n and text[j] == "`":
                j += 1
            tick_len = j - i
            end = _find_exact_backtick_run(text, j, tick_len)
            if end == -1:
                out.append(text[i:j])
                i = j
                continue
            span = text[i : end + tick_len]
            out.append("".join("\n" if ch == "\n" else "x" for ch in span))
            i = end + tick_len
        elif text.startswith("<!--", i):
            end = _find_html_comment_end(text, i)
            if end == -1:
                out.append("<!--")
                i += 4
                continue
            span = text[i:end]
            out.append("".join("\n" if ch == "\n" else " " for ch in span))
            i = end
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _extract_prose_blocks(text: str) -> list[list[tuple[int, str]]]:
    """Split prose into contiguous line blocks, skipping fences and code blocks.

    Parses fences, `<pre>` HTML blocks, multi-line block HTML comments, and
    CommonMark indented code blocks directly on the raw text so comments
    inside code blocks can never corrupt fence delimiters.
    """
    blocks: list[list[tuple[int, str]]] = []
    cur: list[tuple[int, str]] = []
    in_fence: tuple[str, int, int] | None = None
    in_pre_block = False
    in_html_comment = False
    in_indented_code = False
    prev_blank = True
    in_list_item = False

    def _flush() -> None:
        if cur:
            blocks.append(list(cur))
            cur.clear()

    for idx, line in enumerate(text.splitlines(), 1):
        if in_fence is not None:
            m_close = FENCE_CLOSE_RE.match(line)
            if m_close:
                close_indent = _indent_cols(m_close.group(1))
                cfence = m_close.group(2)
                if (
                    close_indent <= in_fence[2] + 3
                    and cfence[0] == in_fence[0]
                    and len(cfence) >= in_fence[1]
                ):
                    in_fence = None
                    prev_blank = True
            continue

        if in_pre_block:
            if PRE_CLOSE_RE.search(line):
                in_pre_block = False
                prev_blank = True
            continue

        if in_html_comment:
            close_idx = line.find("-->")
            if close_idx == -1:
                continue
            in_html_comment = False
            trailing = line[close_idx + 3 :]
            if not trailing.strip():
                prev_blank = True
                continue
            line = trailing

        if not line.strip():
            _flush()
            prev_blank = True
            continue

        is_indented = line.startswith("    ") or line.startswith("\t")
        if not is_indented:
            in_indented_code = False

        # Block-level `<pre>` HTML block (strictly <= 3 ASCII spaces indent).
        if not in_indented_code and PRE_OPEN_RE.match(line):
            _flush()
            if not PRE_CLOSE_RE.search(line):
                in_pre_block = True
            else:
                prev_blank = True
            continue

        # Multi-line block-level HTML comment starting at <= 3 ASCII spaces.
        stripped_lead = line.lstrip(" ")
        if (
            not in_indented_code
            and not line.startswith("\t")
            and len(line) - len(stripped_lead) <= 3
            and stripped_lead.startswith("<!--")
            and _find_html_comment_end(stripped_lead, 0) == -1
        ):
            _flush()
            in_html_comment = True
            continue

        m_open = FENCE_OPEN_RE.match(line)
        if m_open:
            open_indent = _indent_cols(m_open.group(1))
            fence = m_open.group(2)
            info = m_open.group(3)
            allowed_fence = open_indent <= 3 or (in_list_item and not in_indented_code)
            # CommonMark: backtick info strings cannot contain backticks.
            if allowed_fence and not (fence[0] == "`" and "`" in info):
                _flush()
                in_fence = (fence[0], len(fence), open_indent)
                in_indented_code = False
                if open_indent <= 3:
                    in_list_item = False
                continue

        if is_indented:
            if in_indented_code:
                prev_blank = False
                continue
            if prev_blank and not in_list_item:
                _flush()
                in_indented_code = True
                prev_blank = False
                continue
            cur.append((idx, line))
            prev_blank = False
            continue

        if ATX_HEADING_RE.match(line):
            _flush()
            in_list_item = False
            blocks.append([(idx, line)])
            # ATX headings interrupt paragraphs, so a following indented line
            # starts an indented code block per CommonMark.
            prev_blank = True
            continue

        if LIST_ITEM_RE.match(line):
            in_list_item = True
        elif not line[0].isspace():
            in_list_item = False
        cur.append((idx, line))
        prev_blank = False

    _flush()
    return blocks


SKIP_DIRS = frozenset({".git", ".lake", "target", "vendor", "node_modules", "__pycache__", "experimental"})


def _collect_doc_files(repo_root: Path) -> list[Path]:
    """Enumerate repo `*.md` files outside `SKIP_DIRS` without walking build trees.

    Uses `git ls-files -z -- '*.md'` when inside a git worktree so untracked
    scratch files and ignored build outputs are skipped; falls back to a pruned
    `os.walk` when `.git` is absent (e.g. hermetic tempdirs).
    """
    if (repo_root / ".git").exists():
        try:
            proc = subprocess.run(
                ["git", "ls-files", "-z", "--", "*.md"],
                cwd=repo_root,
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
                    p = repo_root / rel
                    if p.is_symlink() or not p.is_file():
                        continue
                    rel_parts = p.relative_to(repo_root).parts
                    if any(part in SKIP_DIRS for part in rel_parts[:-1]):
                        continue
                    files.append(p)
                return sorted(files)
        except (OSError, subprocess.TimeoutExpired):
            pass

    files = []
    for dirpath, dirnames, filenames in os.walk(repo_root):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        dpath = Path(dirpath)
        for fname in sorted(filenames):
            if not fname.endswith(".md"):
                continue
            p = dpath / fname
            if p.is_symlink() or not p.is_file():
                continue
            files.append(p)
    return sorted(files)


def _iter_block_targets(block: list[tuple[int, str]]) -> list[tuple[int, str]]:
    """Extract `(line_no, target)` pairs from a prose block after neutralization.

    Neutralizes inline code spans and HTML comments across the whole block
    first so reference-style definitions inside multi-line code spans or HTML
    comments neither trigger false positives nor split enclosing spans.
    """
    if not block:
        return []
    raw_joined = "\n".join(line for _, line in block)
    stripped = _neutralize_inline_code_and_html_comments(raw_joined)
    stripped_lines = stripped.split("\n")
    out: list[tuple[int, str]] = []
    para_lines: list[tuple[int, str]] = []

    def _flush_para() -> None:
        if not para_lines:
            return
        joined = "\n".join(line for _, line in para_lines)
        line_nos = [ln for ln, _ in para_lines]
        for m in MD_LINK_RE.finditer(joined):
            line_idx = joined.count("\n", 0, m.start())
            ln = line_nos[min(line_idx, len(line_nos) - 1)]
            out.append((ln, (m.group(1) or m.group(2) or "").strip()))
        para_lines.clear()

    for (line_no, _raw), clean_line in zip(block, stripped_lines):
        m_ref = REF_DEF_RE.match(clean_line)
        if m_ref:
            _flush_para()
            out.append((line_no, (m_ref.group(1) or m_ref.group(2) or "").strip()))
        else:
            para_lines.append((line_no, clean_line))
    _flush_para()
    return out


def check_docs_links(repo_root: Path) -> list[str]:
    errors: list[str] = []
    repo_abs = repo_root.resolve()
    for doc in _collect_doc_files(repo_root):
        rel_doc = doc.relative_to(repo_root).as_posix()
        text = doc.read_text(encoding="utf-8", errors="ignore")
        for block in _extract_prose_blocks(text):
            for line_no, target in _iter_block_targets(block):
                if (
                    not target
                    or target.startswith(("#", "//"))
                    or URI_SCHEME_RE.match(target)
                    or "<" in target
                    or ">" in target
                ):
                    continue
                path_part = unquote(target.split("#", 1)[0].split("?", 1)[0])
                if not path_part:
                    continue
                resolved = (repo_root / path_part.lstrip("/")) if path_part.startswith("/") else (doc.parent / path_part)
                try:
                    resolved_abs = resolved.resolve()
                    resolved_abs.relative_to(repo_abs)
                except Exception:
                    errors.append(f"{rel_doc}:{line_no}: relative link escapes repo root: `{target}`")
                    continue
                if not resolved_abs.exists():
                    errors.append(
                        f"{rel_doc}:{line_no}: broken relative link `{target}` "
                        f"(missing `{resolved_abs.relative_to(repo_abs).as_posix()}`)"
                    )
    return errors


# Exempted from automated post-split `anneal/` path checks:
# - docs/codex-review.md: intentionally contrasts pre-split monorepo and
#   standalone repository layouts for automated path classification.
# - docs/review-policy-design.md: policy design document with remaining legacy
#   references deferred to a focused follow-up PR.
_STALE_PATH_SKIP_DOCS = frozenset({
    "docs/codex-review.md",
    "docs/review-policy-design.md",
})
_STALE_PATH_CI_FILES = (
    "ci/anneal-lean-run",
    "ci/check_mir_differential.py",
    "ci/lean_run_tests/platform_fallbacks.py",
    "ci/pr_preflight.py",
)
_BARE_ANNEAL_DIR_RE = re.compile(r"(?<![\w.-])(?:\.\.?/)*anneal/(?![\w./*-])")
_GENERAL_STALE_ANNEAL_RE = re.compile(
    r"(?<![\w.-])(?:\.\.?/)*anneal/"
    r"(?!(?:records\.jsonl|proof-units\.json|semantics-detail\.jsonl|toolchain)(?![\w.-]))"
    r"[\w.*-]+/?"
)
_UNSLASHED_MAIN_ZC_ANNEAL_RE = re.compile(
    r"https://github\.com/google/zerocopy/(?:blob|tree)/main/anneal(?![\w./*-])"
)
_REMOVEPREFIX_ANNEAL_RE = re.compile(r'\.removeprefix\(\s*["\']anneal/["\']\s*\)')
_BOX_ANNEAL_PREFIX_RE = re.compile(r"[├└]── $")
_PINNED_ZC_ANNEAL_URL_RE = re.compile(
    r"https://github\.com/google/zerocopy/(?:blob|tree)/(?:anneal-v[^/\s`)\"']+|[0-9a-f]{7,40})/$"
)


def _is_sanctioned_anneal_span(rel: str, line: str, start: int, end: int, kind: str) -> bool:
    prefix = line[:start]
    if prefix.endswith((
        "share/",
        ".cache/",
        ".local/state/",
        "$XDG_CACHE_HOME/",
        "${XDG_CACHE_HOME}/",
        "$XDG_CONFIG_HOME/",
        "${XDG_CONFIG_HOME}/",
        "$XDG_STATE_HOME/",
        "${XDG_STATE_HOME}/",
        "github.com/google/",
        "google.github.io/",
    )):
        return True
    tok_start = max((line.rfind(ch, 0, start) for ch in " \t(`\x27\"[|"), default=-1) + 1
    if _PINNED_ZC_ANNEAL_URL_RE.match(line[tok_start:start].lstrip("<")):
        return True
    if rel == "skills/source-control/SKILL.md":
        for rm in _REMOVEPREFIX_ANNEAL_RE.finditer(line):
            if rm.start() <= start and end <= rm.end():
                return True
    if rel == "docs/workspace-composition.md" and kind == "stale-bare-dir" and _BOX_ANNEAL_PREFIX_RE.search(prefix):
        return True
    return False


def check_post_split_stale_paths(repo_root: Path) -> list[str]:
    """Flag stale pre-split `anneal/` paths across cleaned docs, skills, and CI hints."""
    errors: list[str] = []
    targets: list[Path] = []
    for doc in _collect_doc_files(repo_root):
        rel = doc.relative_to(repo_root).as_posix()
        if rel.startswith(("docs/", "skills/")) and rel not in _STALE_PATH_SKIP_DOCS:
            targets.append(doc)
    for rel in _STALE_PATH_CI_FILES:
        p = repo_root / rel
        if p.is_file() and not p.is_symlink():
            targets.append(p)

    for path in sorted(set(targets)):
        rel = path.relative_to(repo_root).as_posix()
        for line_no, line in enumerate(path.read_text(encoding="utf-8", errors="ignore").splitlines(), 1):
            seen_starts: set[int] = set()
            for kind, rx in (
                ("stale-prefix", _GENERAL_STALE_ANNEAL_RE),
                ("stale-bare-dir", _BARE_ANNEAL_DIR_RE),
                ("stale-bare-dir", _UNSLASHED_MAIN_ZC_ANNEAL_RE),
            ):
                for m in rx.finditer(line):
                    if m.start() in seen_starts:
                        continue
                    if _is_sanctioned_anneal_span(rel, line, m.start(), m.end(), kind):
                        seen_starts.add(m.start())
                        continue
                    seen_starts.add(m.start())
                    errors.append(
                        f"{rel}:{line_no}:{m.start() + 1}: [{kind}] stale pre-split path `{m.group(0)}`"
                    )
    return errors


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Fast relative Markdown link and post-split path checker")
    ap.add_argument("--repo-root", default=str(REPO_ROOT))
    args = ap.parse_args(argv)
    root = Path(args.repo_root).resolve()
    errs = check_docs_links(root) + check_post_split_stale_paths(root)
    if errs:
        for e in errs:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    print("check_fast_docs_path_sync: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
