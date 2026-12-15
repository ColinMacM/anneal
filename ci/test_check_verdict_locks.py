#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_verdict_locks.py`."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_verdict_locks as cvl  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parent.parent

STAGE_FILES = (
    "flake.nix",
    "trusted/root-manifest.sha256",
    "trusted/core-verified/Cargo.toml",
    "trusted/mir-ir/src/lib.rs",
    "trusted/lean/Trusted/MirSemantics.lean",
    "trusted/toolchain-epoch-lock.json",
    "trusted/locks/allowed-features.json",
    "trusted/locks/rustc-opsem-manifest.json",
    "trusted/locks/lean-foundations.lock.json",
    "trusted/locks/cartridges.lock.json",
    "trusted/locks/ring0-policy-ledger.seed.json",
    "trusted/locks/verdict-locks.sha256",
    "trusted/lean/lean-toolchain",
    "trusted/lean/foundation-lock.json",
    "ci/miri_oracle_pin.json",
    "ci/docker/anneal-verify.Dockerfile",
    "vendor/minirust/UPSTREAM_PIN.json",
    "vendor/lean-miri/UPSTREAM_PIN.json",
)


def _stage_tree(dst: Path) -> None:
    for rel in STAGE_FILES:
        src = REPO_ROOT / rel
        out = dst / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, out)


def _reseal_verdict_locks(
    root: Path, paths: tuple[str, ...] | None = None
) -> None:
    targets = paths or cvl.EXPECTED_VERDICT_LOCK_PATHS
    lines = ["# sealed test manifest", ""]
    for rel in targets:
        digest = hashlib.sha256((root / rel).read_bytes()).hexdigest()
        lines.append(f"{digest}  {rel}")
    (root / "trusted/locks/verdict-locks.sha256").write_text(
        "\n".join(lines) + "\n", encoding="utf-8"
    )


class VerdictLocksTests(unittest.TestCase):
    def test_live_repo_verdict_locks_pass(self) -> None:
        self.assertEqual(cvl.validate_verdict_locks(REPO_ROOT), [])

    def test_detects_tampered_verdict_lock_digest(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            p = root / "trusted/locks/allowed-features.json"
            p.write_text(p.read_text(encoding="utf-8") + "\n", encoding="utf-8")
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("digest mismatch" in e for e in errs),
                f"expected digest mismatch error, got {errs}",
            )

    def test_detects_stale_legacy_foundation_lock_sha_and_lean_commit(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            lf = root / "trusted/locks/lean-foundations.lock.json"
            data = json.loads(lf.read_text(encoding="utf-8"))
            data["foundations"]["v4.35.0"]["legacy_foundation_lock_sha256"] = (
                "0" * 64
            )
            data["foundations"]["v4.35.0"]["lean_commit"] = "c" * 40
            lf.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
            _reseal_verdict_locks(root)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("legacy_foundation_lock_sha256" in e for e in errs), errs
            )
            self.assertTrue(any("lean_commit" in e for e in errs), errs)

    def test_detects_stale_upstream_and_semantic_pins_in_epoch_lock(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            ep = root / "trusted/toolchain-epoch-lock.json"
            data = json.loads(ep.read_text(encoding="utf-8"))
            data["minirust_commit"] = "a" * 40
            data["lean_miri_commit"] = "b" * 40
            data["lean_miri_rustc_commit"] = "d" * 40
            data["rust_reference_commit"] = "e" * 40
            data["raw_mir_wire_version"] = 99
            data["core_version"] = "9.9.9"
            ep.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
            _reseal_verdict_locks(root)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(any("minirust_commit" in e for e in errs), errs)
            self.assertTrue(any("lean_miri_commit" in e for e in errs), errs)
            self.assertTrue(
                any("lean_miri_rustc_commit" in e for e in errs), errs
            )
            self.assertTrue(
                any("rust_reference_commit" in e for e in errs), errs
            )
            self.assertTrue(
                any("raw_mir_wire_version" in e for e in errs), errs
            )
            self.assertTrue(any("core_version" in e for e in errs), errs)

    def test_detects_cartridges_reference_lean_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            cp = root / "trusted/locks/cartridges.lock.json"
            data = json.loads(cp.read_text(encoding="utf-8"))
            data["reference_lean_id"] = "v4.99.0"
            cp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
            _reseal_verdict_locks(root)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(any("reference_lean_id" in e for e in errs), errs)

    def test_rejects_sealing_policy_ledger_seed_or_ring0_source(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            _reseal_verdict_locks(
                root,
                cvl.EXPECTED_VERDICT_LOCK_PATHS
                + ("trusted/locks/ring0-policy-ledger.seed.json",),
            )
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("forbidden sealed path" in e for e in errs), errs
            )

    def test_detects_opsem_and_allowed_features_policy_violations(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            op = root / "trusted/locks/rustc-opsem-manifest.json"
            op_data = json.loads(op.read_text(encoding="utf-8"))
            op_data["required_capture_opts"]["mir_preserve_ub"] = False
            op_data["admitted_target_triples"] = ["x86_64-unknown-linux-gnu"]
            op.write_text(json.dumps(op_data, indent=2) + "\n", encoding="utf-8")

            af = root / "trusted/locks/allowed-features.json"
            af_data = json.loads(af.read_text(encoding="utf-8"))
            af_data["hard_banned_features"] = ["ergonomic_clones"]
            af.write_text(json.dumps(af_data, indent=2) + "\n", encoding="utf-8")

            _reseal_verdict_locks(root)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("required_capture_opts" in e for e in errs), errs
            )
            self.assertTrue(
                any("missing distribution target triple" in e for e in errs),
                errs,
            )
            self.assertTrue(any("rustc_private" in e for e in errs), errs)

    def test_rejects_bool_as_int_and_invalid_opsem_policy_strings(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)

            op = root / "trusted/locks/rustc-opsem-manifest.json"
            op_data = json.loads(op.read_text(encoding="utf-8"))
            op_data["schema_version"] = True
            op_data["required_capture_opts"]["opt_level"] = False
            op_data["required_capture_opts"]["mir_opt_level"] = False
            op_data["overflow_checks_policy"] = None
            op_data["ub_checks_policy"] = "disabled"
            op.write_text(json.dumps(op_data, indent=2) + "\n", encoding="utf-8")

            ep = root / "trusted/toolchain-epoch-lock.json"
            ep_data = json.loads(ep.read_text(encoding="utf-8"))
            ep_data["schema_version"] = True
            ep_data["raw_mir_wire_version"] = True
            ep.write_text(json.dumps(ep_data, indent=2) + "\n", encoding="utf-8")

            lf = root / "trusted/locks/lean-foundations.lock.json"
            lf_data = json.loads(lf.read_text(encoding="utf-8"))
            lf_data["schema_version"] = True
            lf_data["admitted_history"] = "not-a-list"
            lf_data["extra_top"] = 123
            lf_data["foundations"]["v4.35.0"]["extra_nested"] = True
            lf.write_text(json.dumps(lf_data, indent=2) + "\n", encoding="utf-8")

            af = root / "trusted/locks/allowed-features.json"
            af_data = json.loads(af.read_text(encoding="utf-8"))
            af_data["schema_version"] = True
            af.write_text(json.dumps(af_data, indent=2) + "\n", encoding="utf-8")

            lg = root / "trusted/locks/ring0-policy-ledger.seed.json"
            lg_data = json.loads(lg.read_text(encoding="utf-8"))
            lg_data["schema_version"] = True
            lg.write_text(json.dumps(lg_data, indent=2) + "\n", encoding="utf-8")

            _reseal_verdict_locks(root)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("rustc-opsem-manifest.json: `schema_version`" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any("required_capture_opts" in e for e in errs), errs
            )
            self.assertTrue(
                any("overflow_checks_policy" in e for e in errs), errs
            )
            self.assertTrue(any("ub_checks_policy" in e for e in errs), errs)
            self.assertTrue(
                any("toolchain-epoch-lock.json: `schema_version`" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any("raw_mir_wire_version" in e for e in errs), errs
            )
            self.assertTrue(
                any("lean-foundations.lock.json: `schema_version`" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any("lean-foundations.lock.json: `admitted_history`" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any("lean-foundations.lock.json: key set mismatch" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any("exact schema keys" in e for e in errs), errs
            )
            self.assertTrue(
                any("allowed-features.json: `schema_version`" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any("ring0-policy-ledger.seed.json: `schema_version`" in e for e in errs),
                errs,
            )

    def test_rejects_ancestor_symlink_unlisted_target_and_malformed_containers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo"
            outside = Path(td) / "outside"
            outside.mkdir()
            (outside / "secret.txt").write_text("secret", encoding="utf-8")
            _stage_tree(root)

            # Unlisted target in verdict-locks.sha256 rejected before hashing.
            vl = root / "trusted/locks/verdict-locks.sha256"
            vl.write_text(
                vl.read_text(encoding="utf-8")
                + f"{'0' * 64}  ../outside/secret.txt\n",
                encoding="utf-8",
            )
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("unexpected sealed path" in e for e in errs), errs
            )

            # Ancestor directory symlink rejected cleanly.
            real_locks = root / "trusted/locks_real"
            shutil.move(str(root / "trusted/locks"), str(real_locks))
            (root / "trusted/locks").symlink_to(real_locks)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(any("symlinks are forbidden" in e for e in errs), errs)

        # Malformed JSON container types inside allowed-features.json and
        # ring0-policy-ledger.seed.json must be reached and rejected cleanly
        # (kept separate from non-object root tests so early returns do not
        # mask these branches).
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            (root / "trusted/locks/allowed-features.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "default_normal_allowlist": [{"bad": 1}],
                        "admitted_operator_features": "not-a-list",
                        "hard_banned_features": 42,
                        "admitted_history": {},
                    }
                ),
                encoding="utf-8",
            )
            (root / "trusted/locks/ring0-policy-ledger.seed.json").write_text(
                json.dumps({"schema_version": 1, "admitted_toolchains": "bad"}),
                encoding="utf-8",
            )
            _reseal_verdict_locks(root)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any(
                    "allowed-features.json: `default_normal_allowlist`" in e
                    for e in errs
                ),
                errs,
            )
            self.assertTrue(
                any(
                    "allowed-features.json: `admitted_operator_features`" in e
                    for e in errs
                ),
                errs,
            )
            self.assertTrue(
                any(
                    "allowed-features.json: `hard_banned_features`" in e
                    for e in errs
                ),
                errs,
            )
            self.assertTrue(
                any(
                    "allowed-features.json: `admitted_history` must be a list"
                    in e
                    for e in errs
                ),
                errs,
            )
            self.assertTrue(
                any(
                    "ring0-policy-ledger.seed.json: `admitted_toolchains` must be a list"
                    in e
                    for e in errs
                ),
                errs,
            )

        # Non-object root JSON and non-finite JSON constants must fail closed.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            (root / "trusted/locks/lean-foundations.lock.json").write_text(
                "[]\n", encoding="utf-8"
            )
            _reseal_verdict_locks(root)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("root JSON value must be an object" in e for e in errs),
                errs,
            )

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            af = root / "trusted/locks/allowed-features.json"
            af.write_text(
                af.read_text(encoding="utf-8").replace(
                    '"admitted_history": []', '"admitted_history": [NaN]'
                ),
                encoding="utf-8",
            )
            _reseal_verdict_locks(root)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("non-finite JSON constant" in e for e in errs),
                errs,
            )

    def test_rejects_null_and_malformed_commit_or_channel_pins(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)

            # Paired null commit / channel across upstream pin & epoch lock must
            # still fail format validation (preventing None == None bypass).
            miri = root / "ci/miri_oracle_pin.json"
            miri_data = json.loads(miri.read_text(encoding="utf-8"))
            miri_data["rustc_commit"] = None
            miri_data["miri_commit"] = "not-a-sha"
            miri_data["rustc_toolchain_channel"] = None
            miri.write_text(json.dumps(miri_data, indent=2) + "\n", encoding="utf-8")

            minirust = root / "vendor/minirust/UPSTREAM_PIN.json"
            mr_data = json.loads(minirust.read_text(encoding="utf-8"))
            mr_data["commit"] = None
            minirust.write_text(
                json.dumps(mr_data, indent=2) + "\n", encoding="utf-8"
            )

            ep = root / "trusted/toolchain-epoch-lock.json"
            ep_data = json.loads(ep.read_text(encoding="utf-8"))
            ep_data["capture_rustc_commit"] = None
            ep_data["miri_oracle_commit"] = "not-a-sha"
            ep_data["capture_rustc_channel"] = None
            ep_data["minirust_commit"] = None
            ep.write_text(json.dumps(ep_data, indent=2) + "\n", encoding="utf-8")

            _reseal_verdict_locks(root)
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("`capture_rustc_commit` must be a 40-hex SHA" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any("`miri_oracle_commit` must be a 40-hex SHA" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any("`minirust_commit` must be a 40-hex SHA" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any(
                    "`capture_rustc_channel` must match `nightly-YYYY-MM-DD`"
                    in e
                    for e in errs
                ),
                errs,
            )

    def test_detects_anneal_verify_dockerfile_capture_pin_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _stage_tree(root)
            df = root / "ci/docker/anneal-verify.Dockerfile"
            src = df.read_text(encoding="utf-8")
            drifted = src.replace(
                "ARG CAPTURE_NIGHTLY=nightly-2026-05-31",
                "ARG CAPTURE_NIGHTLY=nightly-2026-01-01",
            ).replace(
                "ARG CAPTURE_RUSTC_COMMIT=f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1",
                "ARG CAPTURE_RUSTC_COMMIT=" + ("1" * 40),
            )
            self.assertNotEqual(drifted, src)
            df.write_text(drifted, encoding="utf-8")
            errs = cvl.validate_verdict_locks(root)
            self.assertTrue(
                any("anneal-verify.Dockerfile:CAPTURE_NIGHTLY" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any(
                    "anneal-verify.Dockerfile:CAPTURE_RUSTC_COMMIT" in e
                    for e in errs
                ),
                errs,
            )


if __name__ == "__main__":
    unittest.main()
