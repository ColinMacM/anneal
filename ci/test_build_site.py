# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit and Zola-staging tests for `ci/build_site.py`."""

from __future__ import annotations

from datetime import datetime
import email.utils
import fnmatch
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
import unittest
import xml.etree.ElementTree as ET

_CI_DIR = str(Path(__file__).resolve().parent)
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)

import build_site  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = Path(__file__).resolve().parent / "build_site.py"
EXPECTED_SKILLS = [
    "cargo-anneal",
    "spec-authoring",
    "proof-scaling",
    "boundary-audit",
    "report-upstream",
]
CONTRIBUTOR_ONLY_SKILLS = (
    "change-review",
    "source-control",
    "trust-review",
)


def _populate_minimal_site_repo(
    repo: Path, *, generate_sitemap: bool | None = None
) -> None:
    """Create minimal valid repo inputs for `build_site` unit tests."""
    zola_lines = [
        'base_url = "https://anneal.rs"',
        'title = "Anneal"',
    ]
    if generate_sitemap is not None:
        val = "true" if generate_sitemap else "false"
        zola_lines.append(f"generate_sitemap = {val}")

    files: dict[str, str] = {
        "site/zola.toml": "\n".join(zola_lines) + "\n",
        "site/content/_index.md": "+++\ntitle = 'Anneal'\n+++\n",
        "ACKNOWLEDGMENTS.md": "# Acknowledgments\n\nHello.\n",
        "SECURITY.md": "# Security\n\nReport to https://g.co/vulnz.\n",
        "THIRD_PARTY_NOTICES.md": "Notices\n",
        "README.md": (
            "<!-- Copyright 2026 The Fuchsia Authors -->\n\n"
            "# Anneal\n\nSee [Security](SECURITY.md) and [Alpha](docs/alpha.md).\n"
            "Footnote[^1].\n\n[^1]: Footnote body.\n"
        ),
        "PRINCIPLES.md": "# Principles\n",
        "THREAT_MODEL.md": "# Threat Model\n",
        "docs/alpha.md": "# Alpha\n",
        "docs/how-anneal-earns-trust.md": "# Trust\n",
        "docs/extensibility-quickstart.md": "# Extensibility\n",
        "docs/semantics/PROFILE_CARD.md": "# Profile Card\n",
        "docs/generated/mir_coverage.md": (
            "<!-- Copyright 2026 The Fuchsia Authors -->\n"
            "<!-- Generated -->\n\n"
            "# MIR Coverage Matrix\n\n"
            "See [README](../../README.md).\n"
        ),
    }
    for name, rel in build_site.USER_SKILLS:
        files[rel] = (
            "---\n"
            f"name: {name}\n"
            "description: >-\n"
            f"  Description for {name} skill.\n"
            "---\n\n"
            f"# {name}\n\nBody for {name}.\n"
        )
    # Also place contributor-only skills in the synthetic repo to verify they
    # are never leaked into published entrypoints.
    for contrib in CONTRIBUTOR_ONLY_SKILLS:
        files[f"skills/{contrib}/SKILL.md"] = (
            "---\n"
            f"name: {contrib}\n"
            f"description: Internal {contrib} workflow.\n"
            "---\n\n"
            f"# {contrib}\n"
        )

    for rel, content in files.items():
        path = repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")


class TransformAcknowledgmentsTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="anneal-build-site-")
        self.repo = Path(self._tmp.name)
        (self.repo / "THIRD_PARTY_NOTICES.md").write_text("Notices\n",
                                                          encoding="utf-8")
        (self.repo / "docs").mkdir()
        (self.repo / "docs" / "alpha.md").write_text("Alpha\n",
                                                     encoding="utf-8")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_strips_leading_comments_and_h1_wraps_raw_and_rewrites_links(self):
        src = (
            "<!-- Copyright 2026 The Fuchsia Authors -->\n\n"
            "<!-- Rubric\nline 2 -->\n\n"
            "# Acknowledgments\n\n"
            "See [notices](THIRD_PARTY_NOTICES.md#vendored), "
            "[docs](docs), [alpha](docs/alpha.md), and [ref].\n"
            "Cost is $5 or $10, and inline `$x+1$` code is fine.\n\n"
            "[ref]: THIRD_PARTY_NOTICES.md\n"
            "[ext]: https://example.com/paper\n"
        )
        out = build_site.transform_acknowledgments(src, self.repo)
        self.assertTrue(out.startswith(build_site.FRONTMATTER + "{% raw %}\n"))
        self.assertTrue(out.endswith("\n{% endraw %}\n"))
        self.assertNotIn("Copyright 2026", out)
        self.assertNotIn("Rubric", out)
        self.assertNotIn("# Acknowledgments", out)
        self.assertIn(
            f"[notices]({build_site.GITHUB_REPO_URL}/blob/main/"
            "THIRD_PARTY_NOTICES.md#vendored)",
            out,
        )
        self.assertIn(
            f"[docs]({build_site.GITHUB_REPO_URL}/tree/main/docs)", out
        )
        self.assertIn(
            f"[alpha]({build_site.GITHUB_REPO_URL}/blob/main/docs/alpha.md)",
            out,
        )
        self.assertIn(
            f"[ref]: {build_site.GITHUB_REPO_URL}/blob/main/"
            "THIRD_PARTY_NOTICES.md",
            out,
        )
        self.assertIn("[ext]: https://example.com/paper", out)

    def test_rejects_missing_h1_and_unterminated_comment(self):
        with self.assertRaisesRegex(build_site.BuildError, "# Acknowledgments"):
            build_site.transform_acknowledgments("No heading\n", self.repo)
        with self.assertRaisesRegex(build_site.BuildError, "unterminated"):
            build_site.transform_acknowledgments("<!-- open only\n", self.repo)

    def test_rejects_tera_delimiters_everywhere(self):
        cases = [
            "Body {{ get_env(name='SECRET') }}\n",
            "Inline `{{ config.title }}` code span\n",
            "Breakout {% endraw %}{{ 1 + 1 }}{% raw %}\n",
            "Heading {#custom-id}\n",
            "```md\n{{ config.title }}\n```\n",
        ]
        for body in cases:
            with self.subTest(body=body):
                with self.assertRaisesRegex(build_site.BuildError, "Tera"):
                    build_site.transform_acknowledgments(
                        "# Acknowledgments\n\n" + body, self.repo
                    )

    def test_math_guard_pandoc_tex_math_dollars(self):
        for bad in (
            r"Uses $\mathbb{F}_2$ math.",
            "Inline $x+1$ math.",
            "Display $$x + y$$ math.",
        ):
            with self.subTest(bad=bad):
                with self.assertRaisesRegex(build_site.BuildError, "GFM"):
                    build_site.transform_acknowledgments(
                        "# Acknowledgments\n\n" + bad + "\n", self.repo
                    )

        for good in (
            "Costs $5 or $10 per run.",
            "Escaped \\$x\\$ stays literal.",
            "Inline code `$x+1$` and `$$a$$` are allowed.",
            "```tex\n$\\mathbb{F}_2$\n```",
            "Uses Unicode 𝔽₂ cleanly.",
        ):
            with self.subTest(good=good):
                out = build_site.transform_acknowledgments(
                    "# Acknowledgments\n\n" + good + "\n", self.repo
                )
                self.assertIn("{% raw %}", out)

    def test_rejects_broken_and_traversal_relative_links(self):
        for target in (
            "../outside.md",
            "/etc/passwd",
            "does/not/exist.md",
        ):
            with self.subTest(target=target):
                with self.assertRaises(build_site.BuildError):
                    build_site.transform_acknowledgments(
                        f"# Acknowledgments\n\nSee [bad]({target}).\n",
                        self.repo,
                    )
        # Titled, whitespace-padded, and angle-bracketed links must also be
        # rewritten and checked fail-closed.
        out = build_site.transform_acknowledgments(
            "# Acknowledgments\n\n"
            'See [Notices](THIRD_PARTY_NOTICES.md "Licenses"), '
            "[Padded]( docs/alpha.md 'Alpha' ), "
            "and [Angle](<THIRD_PARTY_NOTICES.md>).\n\n"
            "[ref-angle]: <docs/alpha.md> \"Title\"\n",
            self.repo,
        )
        self.assertIn(
            f'[Notices]({build_site.GITHUB_REPO_URL}/blob/main/'
            'THIRD_PARTY_NOTICES.md "Licenses")',
            out,
        )
        self.assertIn(
            f"[Padded]( {build_site.GITHUB_REPO_URL}/blob/main/"
            "docs/alpha.md 'Alpha' )",
            out,
        )
        self.assertIn(
            f"[Angle](<{build_site.GITHUB_REPO_URL}/blob/main/"
            "THIRD_PARTY_NOTICES.md>)",
            out,
        )
        self.assertIn(
            f"[ref-angle]: <{build_site.GITHUB_REPO_URL}/blob/main/"
            'docs/alpha.md> "Title"',
            out,
        )
        for bad_md in (
            '[bad](../outside.md "x")',
            "[bad]( does/not/exist.md )",
            "[bad](<../outside.md>)",
            "[bad-ref]: <../outside.md>",
        ):
            with self.subTest(bad_md=bad_md):
                with self.assertRaises(build_site.BuildError):
                    build_site.transform_acknowledgments(
                        f"# Acknowledgments\n\n{bad_md}\n", self.repo
                    )
        # Inline code spans are not parsed as links.
        out = build_site.transform_acknowledgments(
            "# Acknowledgments\n\nLiteral `[x](../not-a-link.md)` code.\n",
            self.repo,
        )
        self.assertIn("`[x](../not-a-link.md)`", out)

    def test_stage_site_succeeds_on_read_only_source_tree(self):
        _populate_minimal_site_repo(self.repo)
        site_dir = self.repo / "site"
        content_dir = site_dir / "content"
        index_md = content_dir / "_index.md"
        zola_toml = site_dir / "zola.toml"
        os.chmod(index_md, 0o444)
        os.chmod(zola_toml, 0o444)
        os.chmod(content_dir, 0o555)
        os.chmod(site_dir, 0o555)
        try:
            with tempfile.TemporaryDirectory(prefix="anneal-ro-stage-") as td:
                staged = build_site.stage_site(self.repo, Path(td))
                self.assertTrue(
                    (staged / "content" / "acknowledgments.md").is_file()
                )
                self.assertTrue((staged / "static" / "llms.txt").is_file())
                self.assertTrue(
                    (
                        staged
                        / "static"
                        / ".well-known"
                        / "agent-skills"
                        / "index.json"
                    ).is_file()
                )
        finally:
            os.chmod(site_dir, 0o755)
            os.chmod(content_dir, 0o755)
            os.chmod(index_md, 0o644)
            os.chmod(zola_toml, 0o644)


class AgentEntrypointsTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="anneal-entrypoints-")
        self.repo = Path(self._tmp.name)
        _populate_minimal_site_repo(self.repo)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_llms_txt_generation_and_base_url_substitution(self):
        files = build_site.build_agent_entrypoints(
            self.repo, "https://google.github.io/anneal/"
        )
        llms = files["llms.txt"].decode("utf-8")
        self.assertTrue(llms.startswith("# Anneal\n"))
        self.assertIn("alpha software", llms.lower())
        self.assertIn("capture_alpha", llms)
        self.assertIn(
            "https://google.github.io/anneal/skills/cargo-anneal/SKILL.md", llms
        )
        self.assertIn(
            "https://google.github.io/anneal/.well-known/agent-skills/index.json",
            llms,
        )
        self.assertIn("https://google.github.io/anneal/llms-full.txt", llms)
        self.assertNotIn("anneal//", llms)
        for contrib in CONTRIBUTOR_ONLY_SKILLS:
            self.assertNotIn(contrib, llms)

    def test_llms_txt_fails_closed_on_missing_referenced_doc(self):
        for rel in (
            "docs/alpha.md", "PRINCIPLES.md", "SECURITY.md",
            "docs/semantics/PROFILE_CARD.md",
        ):
            with self.subTest(missing=rel):
                with tempfile.TemporaryDirectory(prefix="anneal-miss-") as td:
                    repo = Path(td)
                    _populate_minimal_site_repo(repo)
                    (repo / rel).unlink()
                    with self.assertRaisesRegex(
                        build_site.BuildError, "missing required repository"
                    ):
                        build_site.build_agent_entrypoints(repo, "https://anneal.rs")

    def test_skill_frontmatter_fails_closed_on_missing_description_or_mismatch(self):
        skill_path = self.repo / "trusted/cargo-anneal/skills/cargo-anneal/SKILL.md"
        skill_path.write_text("---\nname: cargo-anneal\n---\n\n# Body\n",
                              encoding="utf-8")
        with self.assertRaisesRegex(build_site.BuildError, "missing frontmatter"):
            build_site.build_agent_entrypoints(self.repo, "https://anneal.rs")

        skill_path.write_text("---\nname: wrong\ndescription: x\n---\n\n# Body\n",
                              encoding="utf-8")
        with self.assertRaisesRegex(build_site.BuildError, "does not match expected"):
            build_site.build_agent_entrypoints(self.repo, "https://anneal.rs")

    def test_llms_full_rewrites_links_strips_comments_and_enforces_cap(self):
        files = build_site.build_agent_entrypoints(
            self.repo, "https://example.test/anneal/"
        )
        full = files["llms-full.txt"].decode("utf-8")
        self.assertIn("> Index: https://example.test/anneal/llms.txt", full)
        self.assertNotIn("Copyright 2026 The Fuchsia Authors", full)
        self.assertIn(
            f"[Security]({build_site.GITHUB_REPO_URL}/blob/main/SECURITY.md)", full
        )
        self.assertIn(
            f"[README]({build_site.GITHUB_REPO_URL}/blob/main/README.md)", full
        )
        self.assertIn("[^1]: Footnote body.", full)
        for contrib in CONTRIBUTOR_ONLY_SKILLS:
            self.assertNotIn(contrib, full)

        (self.repo / "docs/generated/mir_coverage.md").write_text(
            "# MIR\n\n" + ("x" * (build_site.LLMS_FULL_MAX_BYTES + 1)),
            encoding="utf-8",
        )
        with self.assertRaisesRegex(build_site.BuildError, "exceeds cap"):
            build_site.build_agent_entrypoints(self.repo, "https://anneal.rs")

    def test_agent_skills_index_schema_allowlist_and_digests(self):
        base = "https://anneal.rs"
        files = build_site.build_agent_entrypoints(self.repo, base)
        index_raw = files[".well-known/agent-skills/index.json"].decode("utf-8")
        data = json.loads(index_raw)
        self.assertEqual(data["$schema"], build_site.AGENT_SKILLS_SCHEMA_URL)
        skills = data["skills"]
        self.assertEqual([s["name"] for s in skills], EXPECTED_SKILLS)
        for entry in skills:
            name = entry["name"]
            self.assertEqual(entry["type"], "skill-md")
            self.assertTrue(entry["description"])
            self.assertEqual(entry["url"], f"{base}/skills/{name}/SKILL.md")
            served = files[f"skills/{name}/SKILL.md"]
            self.assertEqual(
                entry["digest"], "sha256:" + hashlib.sha256(served).hexdigest()
            )
        for contrib in CONTRIBUTOR_ONLY_SKILLS:
            self.assertNotIn(f"skills/{contrib}/SKILL.md", files)
            self.assertNotIn(contrib, index_raw)

    def test_security_txt_and_robots_txt(self):
        files = build_site.build_agent_entrypoints(
            self.repo, "https://preview.anneal.rs/"
        )
        sec = files[".well-known/security.txt"].decode("utf-8")
        self.assertEqual(
            sec,
            "Contact: https://g.co/vulnz\n"
            f"Policy: {build_site.GITHUB_REPO_URL}/blob/main/SECURITY.md\n"
            "Canonical: https://preview.anneal.rs/.well-known/security.txt\n"
            "Preferred-Languages: en\n"
            f"Expires: {build_site.SECURITY_TXT_EXPIRES}\n",
        )
        self.assertEqual(
            files["robots.txt"].decode("utf-8"),
            "User-agent: *\nAllow: /\n"
            "Sitemap: https://preview.anneal.rs/sitemap.xml\n",
        )
        (self.repo / "site/zola.toml").write_text(
            'base_url = "https://anneal.rs"\ntitle = "Anneal"\n'
            "generate_sitemap = false\n",
            encoding="utf-8",
        )
        no_map = build_site.build_agent_entrypoints(
            self.repo, "https://preview.anneal.rs"
        )
        self.assertEqual(no_map["robots.txt"].decode("utf-8"),
                         "User-agent: *\nAllow: /\n")

    def test_real_repo_entrypoints_budget_and_digests(self):
        files = build_site.build_agent_entrypoints(REPO_ROOT, "https://anneal.rs")
        llms = files["llms.txt"].decode("utf-8")
        self.assertGreaterEqual(len(llms.splitlines()), 35)
        self.assertLessEqual(len(llms.splitlines()), 65)
        full_bytes = files["llms-full.txt"]
        self.assertLess(len(full_bytes), 80_000)
        self.assertLessEqual(len(full_bytes), build_site.LLMS_FULL_MAX_BYTES)
        full_text = full_bytes.decode("utf-8")
        for contrib in CONTRIBUTOR_ONLY_SKILLS:
            self.assertNotIn(contrib, llms)
            self.assertNotIn(contrib, full_text)
        idx = json.loads(
            files[".well-known/agent-skills/index.json"].decode("utf-8")
        )
        self.assertEqual([s["name"] for s in idx["skills"]], EXPECTED_SKILLS)
        for entry in idx["skills"]:
            served = files[f"skills/{entry['name']}/SKILL.md"]
            self.assertEqual(
                entry["digest"], "sha256:" + hashlib.sha256(served).hexdigest()
            )

    def test_build_emits_dotfiles_even_when_zola_skips_them(self):
        # Fake `zola` that intentionally skips leading-dot directories under
        # `static/` to prove `ci/build_site.py build` writes `.well-known/`
        # directly into `output_dir` after `zola build`.
        with tempfile.TemporaryDirectory(prefix="anneal-fake-zola-") as td:
            td_path = Path(td)
            fake_zola = td_path / "fake-zola"
            fake_zola.write_text(
                f"#!{sys.executable}\n"
                "import pathlib, shutil, sys\n"
                "args = sys.argv[1:]\n"
                "if args and args[0] == 'check':\n"
                "    sys.exit(0)\n"
                "out = pathlib.Path(args[args.index('--output-dir') + 1])\n"
                "out.mkdir(parents=True, exist_ok=True)\n"
                "(out / 'index.html').write_text('<html></html>')\n"
                "static_dir = pathlib.Path('static')\n"
                "if static_dir.is_dir():\n"
                "    for entry in static_dir.iterdir():\n"
                "        if entry.name.startswith('.'):\n"
                "            continue\n"
                "        dest = out / entry.name\n"
                "        if entry.is_dir():\n"
                "            shutil.copytree(entry, dest, dirs_exist_ok=True)\n"
                "        else:\n"
                "            shutil.copy2(entry, dest)\n",
                encoding="utf-8",
            )
            os.chmod(fake_zola, stat.S_IRWXU)
            out_dir = td_path / "out"
            env = {**os.environ, "ZOLA": str(fake_zola)}
            res = subprocess.run(
                [sys.executable, "-I", "-B", str(SCRIPT), "build", "--check",
                 "--base-url", "https://anneal.rs/",
                 "--output-dir", str(out_dir), "--repo-root", str(self.repo)],
                env=env, capture_output=True, text=True, check=False,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            for rel in (
                "index.html", "llms.txt", "llms-full.txt", "robots.txt",
                ".well-known/security.txt", ".well-known/agent-skills/index.json",
                *(f"skills/{name}/SKILL.md" for name in EXPECTED_SKILLS),
            ):
                self.assertTrue((out_dir / rel).is_file(), f"missing {rel}")
            idx = json.loads(
                (out_dir / ".well-known/agent-skills/index.json").read_text(
                    encoding="utf-8"
                )
            )
            for entry in idx["skills"]:
                raw = (out_dir / f"skills/{entry['name']}/SKILL.md").read_bytes()
                self.assertEqual(
                    entry["digest"], "sha256:" + hashlib.sha256(raw).hexdigest()
                )

    def test_html_templates_declare_llms_txt_alternate_link(self):
        expected = (
            '<link rel="alternate" type="text/markdown" '
            'href="{{ get_url(path=\'llms.txt\') }}" '
            'title="LLM Documentation Index">'
        )
        for rel in ("site/templates/index.html",
                    "site/templates/base.html"):
            self.assertIn(expected, (REPO_ROOT / rel).read_text(encoding="utf-8"))
        self.assertIn(
            '{% extends "base.html" %}',
            (REPO_ROOT / "site/templates/acknowledgments.html").read_text(
                encoding="utf-8"
            ),
        )

    def test_html_templates_declare_blog_feed_autodiscovery(self):
        atom_link = (
            '<link rel="alternate" type="application/atom+xml" '
            'href="{{ get_url(path=\'blog/atom.xml\') }}" '
            'title="Anneal Blog (Atom)">'
        )
        rss_link = (
            '<link rel="alternate" type="application/rss+xml" '
            'href="{{ get_url(path=\'blog/rss.xml\') }}" '
            'title="Anneal Blog (RSS)">'
        )
        for rel in ("site/templates/index.html", "site/templates/base.html"):
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertIn(atom_link, txt)
            self.assertIn(rss_link, txt)

    def test_anneal_ci_tests_inputs_cover_build_site_repo_targets(self):
        cfg = tomllib.loads(
            (REPO_ROOT / "ci/checks.toml").read_text(encoding="utf-8")
        )
        ci_tests = next(
            c for c in cfg["checks"] if c["id"] == "anneal-ci-tests"
        )
        includes = [
            pat for inp in ci_tests["inputs"] for pat in inp.get("include", [])
        ]

        def covered(rel: str, is_dir: bool) -> bool:
            for pat in includes:
                if pat.endswith("/**"):
                    prefix = pat[:-3]
                    if rel == prefix or rel.startswith(prefix + "/"):
                        return True
                elif "/" not in pat:
                    if not is_dir and "/" not in rel and fnmatch.fnmatch(rel, pat):
                        return True
                elif rel == pat or (is_dir and pat.startswith(rel + "/")):
                    return True
            return False

        checked: set[tuple[str, bool]] = set()
        orig_resolve = build_site._resolve_link
        orig_require = build_site._require_repo_file

        def rec_resolve(target, repo_root, source_dir=None):
            res = orig_resolve(target, repo_root, source_dir)
            if not target.startswith(("http://", "https://", "mailto:", "#")):
                path_part = target.partition("#")[0]
                if path_part:
                    base = (source_dir or repo_root).resolve()
                    full = (base / path_part).resolve()
                    rel = full.relative_to(repo_root.resolve()).as_posix()
                    checked.add((rel, full.is_dir()))
            return res

        def rec_require(repo_root, rel_path):
            p = orig_require(repo_root, rel_path)
            checked.add((p.relative_to(repo_root).as_posix(), p.is_dir()))
            return p

        build_site._resolve_link = rec_resolve
        build_site._require_repo_file = rec_require
        try:
            build_site.build_agent_entrypoints(REPO_ROOT, "https://anneal.rs")
            build_site.transform_acknowledgments(
                (REPO_ROOT / "ACKNOWLEDGMENTS.md").read_text(encoding="utf-8"),
                REPO_ROOT,
            )
        finally:
            build_site._resolve_link = orig_resolve
            build_site._require_repo_file = orig_require

        missing = sorted(
            rel for rel, is_dir in checked if not covered(rel, is_dir)
        )
        self.assertEqual(
            missing,
            [],
            "anneal-ci-tests inputs in ci/checks.toml omit build_site targets",
        )


ATOM_NS = {"atom": "http://www.w3.org/2005/Atom"}
RSS_NS = {
    "atom": "http://www.w3.org/2005/Atom",
    "content": "http://purl.org/rss/1.0/modules/content/",
    "dc": "http://purl.org/dc/elements/1.1/",
}
RFC3339_RE = re.compile(
    r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:Z|[+-]\d{2}:\d{2})$"
)


class RealZolaBuildTests(unittest.TestCase):
    def _assert_valid_rfc3339(self, ts: str | None) -> None:
        self.assertIsNotNone(ts)
        assert ts is not None
        self.assertRegex(ts.strip(), RFC3339_RE)
        datetime.fromisoformat(ts.strip().replace("Z", "+00:00"))

    def _assert_valid_rfc822(self, ts: str | None) -> None:
        self.assertIsNotNone(ts)
        assert ts is not None
        parsed = email.utils.parsedate_to_datetime(ts.strip())
        self.assertIsNotNone(parsed.tzinfo)

    def _validate_blog_feeds(
        self, out_dir: Path, base_url: str, expected_entries: int
    ) -> tuple[ET.Element, ET.Element]:
        # Feeds are section-scoped to `/blog/`; root feeds must not exist.
        self.assertFalse((out_dir / "atom.xml").exists())
        self.assertFalse((out_dir / "rss.xml").exists())

        atom_path = out_dir / "blog" / "atom.xml"
        rss_path = out_dir / "blog" / "rss.xml"
        self.assertTrue(atom_path.is_file(), "missing blog/atom.xml")
        self.assertTrue(rss_path.is_file(), "missing blog/rss.xml")

        atom_raw = atom_path.read_text(encoding="utf-8")
        rss_raw = rss_path.read_text(encoding="utf-8")
        self.assertTrue(atom_raw.startswith('<?xml version="1.0"'))
        self.assertTrue(rss_raw.startswith('<?xml version="1.0"'))

        atom_root = ET.fromstring(atom_raw)
        self.assertEqual(atom_root.tag, "{http://www.w3.org/2005/Atom}feed")
        self.assertEqual(
            atom_root.findtext("atom:id", namespaces=ATOM_NS),
            f"{base_url}/blog/atom.xml",
        )
        self._assert_valid_rfc3339(
            atom_root.findtext("atom:updated", namespaces=ATOM_NS)
        )
        self.assertTrue(
            atom_root.findtext("atom:title", namespaces=ATOM_NS)
        )
        self.assertIsNotNone(
            atom_root.find("atom:author/atom:name", namespaces=ATOM_NS)
        )
        atom_self = atom_root.find(
            'atom:link[@rel="self"]', namespaces=ATOM_NS
        )
        self.assertIsNotNone(atom_self)
        assert atom_self is not None
        self.assertEqual(
            atom_self.attrib.get("href"), f"{base_url}/blog/atom.xml"
        )
        atom_alt = atom_root.find(
            'atom:link[@rel="alternate"]', namespaces=ATOM_NS
        )
        self.assertIsNotNone(atom_alt)
        assert atom_alt is not None
        self.assertEqual(atom_alt.attrib.get("href"), f"{base_url}/blog/")
        entries = atom_root.findall("atom:entry", namespaces=ATOM_NS)
        self.assertEqual(len(entries), expected_entries)

        rss_root = ET.fromstring(rss_raw)
        self.assertEqual(rss_root.tag, "rss")
        self.assertEqual(rss_root.attrib.get("version"), "2.0")
        chan = rss_root.find("channel")
        self.assertIsNotNone(chan)
        assert chan is not None
        self.assertTrue(chan.findtext("title"))
        self.assertEqual(chan.findtext("link"), f"{base_url}/blog/")
        self.assertTrue(chan.findtext("description"))
        self._assert_valid_rfc822(chan.findtext("lastBuildDate"))
        rss_self = chan.find('atom:link[@rel="self"]', namespaces=RSS_NS)
        self.assertIsNotNone(rss_self)
        assert rss_self is not None
        self.assertEqual(
            rss_self.attrib.get("href"), f"{base_url}/blog/rss.xml"
        )
        items = chan.findall("item")
        self.assertEqual(len(items), expected_entries)
        return atom_root, rss_root

    def test_build_site_on_repo_root_for_both_base_urls(self):
        if shutil.which("zola") is None:
            if os.environ.get("ANNEAL_CI_STRICT") == "1":
                self.fail("zola is required when ANNEAL_CI_STRICT=1")
            self.skipTest("zola is not installed")

        for base_url in (
            "https://google.github.io/anneal",
            "https://anneal.rs",
        ):
            with self.subTest(base_url=base_url):
                with tempfile.TemporaryDirectory(prefix="anneal-zola-") as td:
                    out_dir = Path(td) / "out"
                    res = subprocess.run(
                        [
                            sys.executable, "-I", "-B", str(SCRIPT),
                            "build", "--check",
                            "--base-url", base_url,
                            "--output-dir", str(out_dir),
                        ],
                        cwd="/tmp",
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    self.assertEqual(res.returncode, 0,
                                     res.stdout + res.stderr)
                    idx = (out_dir / "index.html").read_text(encoding="utf-8")
                    ack = (
                        out_dir / "acknowledgments" / "index.html"
                    ).read_text(encoding="utf-8")
                    blog = (
                        out_dir / "blog" / "index.html"
                    ).read_text(encoding="utf-8")
                    self.assertIn(f"{base_url}/acknowledgments/", idx)
                    self.assertIn(f"{base_url}/blog/", idx)
                    toc_match = re.search(
                        r'<nav class="toc"[^>]*>.*?</nav>', idx, re.DOTALL
                    )
                    self.assertIsNotNone(
                        toc_match, "missing TOC nav in index.html"
                    )
                    assert toc_match is not None
                    toc_html = toc_match.group(0)
                    for expected_entry in (
                        "Preface", "Field Reports", "Promise", "Guidebook"
                    ):
                        self.assertIn(expected_entry, toc_html)
                    self.assertNotIn("Blog", toc_html)
                    self.assertNotIn('href="#field-reports"', toc_html)
                    self.assertRegex(
                        toc_html,
                        rf'<a class="toc-entry" href="{re.escape(base_url)}/blog/">'
                        r'\s*<span class="toc-title">Field Reports</span>',
                    )
                    field_reports_match = re.search(
                        r'<section id="field-reports"[^>]*>.*?</section>',
                        idx,
                        re.DOTALL,
                    )
                    self.assertIsNotNone(
                        field_reports_match,
                        "missing #field-reports section in index.html",
                    )
                    assert field_reports_match is not None
                    self.assertIn(
                        f'<p><a href="{base_url}/blog/">Coming Soon</a></p>',
                        field_reports_match.group(0),
                    )
                    self.assertIn(f'href="{base_url}/blog/atom.xml"', idx)
                    self.assertIn(f'href="{base_url}/blog/rss.xml"', idx)
                    self.assertIn(f'href="{base_url}/blog/atom.xml"', blog)
                    self.assertIn(f'href="{base_url}/blog/rss.xml"', blog)
                    self.assertIn("No posts published yet", blog)
                    self._validate_blog_feeds(
                        out_dir, base_url, expected_entries=0
                    )
                    self.assertIn(f'href="{base_url}/"', ack)
                    self.assertIn(
                        f'href="{base_url}/llms.txt"', idx
                    )
                    self.assertIn(
                        f'href="{base_url}/llms.txt"', ack
                    )
                    self.assertNotIn("<script", idx)
                    self.assertEqual(ack.count("<h1>"), 1)
                    self.assertIn("𝔽₂", ack)
                    self.assertIn(
                        "https://github.com/google/anneal/blob/main/"
                        "THIRD_PARTY_NOTICES.md",
                        ack,
                    )
                    self.assertNotIn("{% raw %}", ack)
                    self.assertNotIn("{% endraw %}", ack)
                    for rel in (
                        "llms.txt",
                        "llms-full.txt",
                        "robots.txt",
                        ".well-known/security.txt",
                        ".well-known/agent-skills/index.json",
                        *(f"skills/{n}/SKILL.md" for n in EXPECTED_SKILLS),
                    ):
                        self.assertTrue(
                            (out_dir / rel).is_file(), f"missing {rel}"
                        )

    def test_blog_feeds_render_synthetic_post_end_to_end(self):
        zola_bin = shutil.which("zola")
        if zola_bin is None:
            if os.environ.get("ANNEAL_CI_STRICT") == "1":
                self.fail("zola is required when ANNEAL_CI_STRICT=1")
            self.skipTest("zola is not installed")

        base_url = "https://anneal.rs"
        with tempfile.TemporaryDirectory(prefix="anneal-blog-1post-") as td:
            td_path = Path(td)
            staged = build_site.stage_site(REPO_ROOT, td_path / "stage", base_url)
            post_path = staged / "content" / "blog" / "sample-post.md"
            post_path.write_text(
                "+++\n"
                'title = "Sample Post & Feed Check"\n'
                "date = 2026-12-15\n"
                "updated = 2026-12-16T08:30:00Z\n"
                'description = "Verifying Atom & RSS entry stability."\n'
                'authors = ["Anneal Team"]\n'
                "+++\n\n"
                "Body with **HTML**, `a < b && b > c`, and `]]>`.\n",
                encoding="utf-8",
            )
            out_dir = td_path / "out"
            res = subprocess.run(
                [
                    zola_bin,
                    "--root", str(staged),
                    "build",
                    "--base-url", base_url,
                    "--output-dir", str(out_dir),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)

            blog_idx = (out_dir / "blog" / "index.html").read_text(
                encoding="utf-8"
            )
            post_html = (
                out_dir / "blog" / "sample-post" / "index.html"
            ).read_text(encoding="utf-8")
            self.assertIn("Sample Post &amp; Feed Check", blog_idx)
            self.assertIn(f"{base_url}/blog/sample-post/", blog_idx)
            self.assertNotIn("No posts published yet", blog_idx)
            self.assertIn("Anneal Team", post_html)
            self.assertIn("<strong>HTML</strong>", post_html)

            atom_root, rss_root = self._validate_blog_feeds(
                out_dir, base_url, expected_entries=1
            )
            entry = atom_root.find("atom:entry", namespaces=ATOM_NS)
            assert entry is not None
            self.assertEqual(
                entry.findtext("atom:id", namespaces=ATOM_NS),
                f"{base_url}/blog/sample-post/",
            )
            self._assert_valid_rfc3339(
                entry.findtext("atom:published", namespaces=ATOM_NS)
            )
            self._assert_valid_rfc3339(
                entry.findtext("atom:updated", namespaces=ATOM_NS)
            )
            self.assertEqual(
                entry.findtext("atom:author/atom:name", namespaces=ATOM_NS),
                "Anneal Team",
            )
            atom_content = entry.findtext("atom:content", namespaces=ATOM_NS)
            assert atom_content is not None
            self.assertIn("<strong>HTML</strong>", atom_content)
            self.assertIn("]]&gt;", atom_content)

            item = rss_root.find("channel/item")
            assert item is not None
            guid = item.find("guid")
            assert guid is not None
            self.assertEqual(guid.attrib.get("isPermaLink"), "true")
            self.assertEqual(guid.text, f"{base_url}/blog/sample-post/")
            self._assert_valid_rfc822(item.findtext("pubDate"))
            self.assertEqual(
                item.findtext("dc:creator", namespaces=RSS_NS), "Anneal Team"
            )
            rss_content = item.findtext("content:encoded", namespaces=RSS_NS)
            assert rss_content is not None
            self.assertIn("<strong>HTML</strong>", rss_content)
            self.assertNotIn("acknowledgments", ET.tostring(atom_root, encoding="unicode"))
            self.assertNotIn("acknowledgments", ET.tostring(rss_root, encoding="unicode"))


if __name__ == "__main__":
    unittest.main()
