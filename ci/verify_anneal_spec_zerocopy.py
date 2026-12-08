#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Verify `anneal-spec` zerocopy proofs, negatives, and Lean compilation."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

_CI_DIR = str(Path(__file__).resolve().parent)
if _CI_DIR not in sys.path:
    sys.path.append(_CI_DIR)

import anneal_ci_lib
from verify_zerocopy import (
    SPEC_CLOSURE_FILE,
    SPEC_SPAN_MAP_FILE,
    _normalize_compilation,
    env_tool,
    expected_unit_profile,
    is_safe_relative_filename,
    specification_decl_kind,
    validate_receipt,
)


def load_strict_json(text):
    """Parse JSON, rejecting duplicate object keys like `verify_zerocopy`."""
    return json.loads(
        text, object_pairs_hook=anneal_ci_lib.reject_duplicate_json_keys
    )


# Every unit carries its span map and exactly one specification input: a
# companion `spec.rs` (`anneal::external_spec!`) or a `spec_sources.json`
# naming the crate source files whose inline `anneal::spec` attributes it
# lowers.
REQUIRED_EXTRA_FILES = frozenset({"spec_span_map.json"})
SPEC_INPUT_FILES = ("spec.rs", "spec_sources.json")
NEG_UNIT = "02_unit_pointer_metadata"
# A claim identifier, as `anneal-spec-lower` accepts one (it also rejects
# reserved names).
CLAIM_RE = re.compile(r"[A-Za-z][A-Za-z0-9_]{0,63}")
LEAN_COMPILE_FIXTURE = "tests/lean_compile"
SPEC_IMPORT_ROOT = "Trusted.MirSemantics"
HINTS_IMPORT_ROOT = "Anneal.LoopInvV2"
TRUSTED_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public[ \t]+)?import[ \t]+(Trusted(?:\.[A-Za-z0-9_]+)*)[ \t]*$",
    re.M,
)
ANNEAL_IMPORT_RE = re.compile(
    r"^[ \t]*(?:public[ \t]+)?import[ \t]+(Anneal(?:\.[A-Za-z0-9_]+)*)[ \t]*$",
    re.M,
)


def discover_spec_units(proofs_dir, src_dir):
    """Validate `proofs_dir` hygiene and return ordered `(unit_dir, req)`.

    `proofs_dir` holds `anneal-spec`'s own units. It may be absent: the
    `zerocopy` specifications it once held now live inline, verified through
    claim-bound `zerocopy/proofs` units (`discover_crate_units`).
    """
    if not proofs_dir.exists() and not proofs_dir.is_symlink():
        return []
    if not proofs_dir.is_dir() or proofs_dir.is_symlink():
        raise RuntimeError(f"invalid anneal-spec proofs directory: {proofs_dir}")
    resolved_src = src_dir.resolve(strict=True)
    if not (resolved_src / "lib.rs").is_file():
        raise RuntimeError(f"zerocopy crate root missing: {resolved_src / 'lib.rs'}")

    units = []
    for entry in sorted(proofs_dir.iterdir(), key=lambda p: p.name):
        if entry.is_symlink():
            raise RuntimeError(f"symlink disallowed in proofs tree: {entry}")
        if not entry.is_dir():
            raise RuntimeError(f"unexpected entry in proofs tree: {entry}")

        unit_files = []
        for child in sorted(entry.iterdir(), key=lambda p: p.name):
            if child.is_symlink():
                raise RuntimeError(f"symlink disallowed in proof unit: {child}")
            if not child.is_file():
                raise RuntimeError(f"unexpected non-file entry in unit: {child}")
            unit_files.append(child.name)

        req_path = entry / "request.json"
        if not req_path.is_file():
            raise RuntimeError(f"missing request.json in proof unit: {entry}")
        request = load_strict_json(req_path.read_text(encoding="utf-8"))

        compilation = request.get("compilation")
        if not isinstance(compilation, dict):
            raise RuntimeError(f"{entry.name}: missing compilation table")
        source_root = compilation.get("source_root")
        if (
            not isinstance(source_root, str)
            or not source_root
            or Path(source_root).is_absolute()
        ):
            raise RuntimeError(
                f"{entry.name}: source_root must be relative: {source_root!r}"
            )
        unit_src = (entry / source_root).resolve(strict=True)
        if unit_src != resolved_src:
            raise RuntimeError(
                f"{entry.name}: source_root {source_root!r} != {resolved_src}"
            )

        scope = request.get("scope")
        roots = scope.get("roots") if isinstance(scope, dict) else None
        if (
            not isinstance(scope, dict)
            or scope.get("kind") != "selected_unit"
            or not isinstance(roots, list)
            or not roots
            or not all(isinstance(r, str) and r for r in roots)
        ):
            raise RuntimeError(f"{entry.name}: invalid selected_unit scope")

        proof = request.get("proof")
        if not isinstance(proof, dict) or proof.get("source_root") != ".":
            raise RuntimeError(f"{entry.name}: proof.source_root must be '.'")
        sources = proof.get("sources")
        if not isinstance(sources, list) or not sources:
            raise RuntimeError(f"{entry.name}: proof.sources must be non-empty")

        declared = {"request.json"} | REQUIRED_EXTRA_FILES
        for extra in REQUIRED_EXTRA_FILES:
            if not (entry / extra).is_file():
                raise RuntimeError(f"{entry.name}: missing {extra}")
        spec_inputs = [f for f in SPEC_INPUT_FILES if (entry / f).is_file()]
        if len(spec_inputs) != 1:
            raise RuntimeError(
                f"{entry.name}: expected exactly one of "
                f"{list(SPEC_INPUT_FILES)}, found {spec_inputs}"
            )
        declared.add(spec_inputs[0])
        if "spec_closure" in proof:
            if proof["spec_closure"] != SPEC_CLOSURE_FILE:
                raise RuntimeError(
                    f"{entry.name}: proof.spec_closure must be "
                    f"{SPEC_CLOSURE_FILE!r}, got {proof['spec_closure']!r}"
                )
            if (
                SPEC_CLOSURE_FILE not in unit_files
                or not (entry / SPEC_CLOSURE_FILE).is_file()
            ):
                raise RuntimeError(
                    f"{entry.name}: missing declared {SPEC_CLOSURE_FILE}"
                )
            declared.add(SPEC_CLOSURE_FILE)
        if spec_inputs[0] == "spec_sources.json":
            load_spec_sources(entry, request, resolved_src)
        for source in sources:
            filename = source.get("path") if isinstance(source, dict) else None
            if not is_safe_relative_filename(filename) or not filename.endswith(
                ".lean"
            ):
                raise RuntimeError(f"{entry.name}: invalid source {filename!r}")
            if not (entry / filename).is_file():
                raise RuntimeError(f"{entry.name}: missing {filename}")
            declared.add(filename)

        unexpected = set(unit_files) - declared
        if unexpected:
            raise RuntimeError(
                f"{entry.name}: undeclared files: {sorted(unexpected)}"
            )
        units.append((entry, request))

    return units


def load_spec_sources(unit_dir, request, resolved_src):
    """Return the crate source files that a unit's `spec_sources.json` names.

    `anneal-spec` units lower every specification in those files; they may
    not bind a claim (see `load_spec_binding`).
    """
    files, claim = load_spec_binding(unit_dir, request, resolved_src)
    if claim is not None:
        raise RuntimeError(
            f"{unit_dir.name}: claim-bound units belong in zerocopy/proofs"
        )
    return files


def load_spec_binding(unit_dir, request, resolved_src):
    """Return `(files, claim)` from a unit's `spec_sources.json`.

    `claim` is `None` unless the file binds the unit to one claim, as
    `{"files": [...], "claim": "<C>"}`.

    Each entry is a relative path under the unit's crate source root that the
    request's `compilation.source_files` also lists, so freshness lowers
    exactly the files that the capture compiles. Lowering them from that root
    gives inline items their crate module paths.
    """
    spec_sources_path = unit_dir / "spec_sources.json"
    if spec_sources_path.is_symlink() or not spec_sources_path.is_file():
        raise RuntimeError(
            f"{unit_dir.name}: spec_sources.json must be a regular file"
        )
    spec_sources = load_strict_json(
        spec_sources_path.read_text(encoding="utf-8")
    )
    files = (
        spec_sources.get("files") if isinstance(spec_sources, dict) else None
    )
    claim = spec_sources.get("claim") if isinstance(spec_sources, dict) else None
    if (
        not isinstance(spec_sources, dict)
        or not set(spec_sources) <= {"files", "claim"}
        or not isinstance(files, list)
        or not files
        or ("claim" in spec_sources and not (
            isinstance(claim, str) and CLAIM_RE.fullmatch(claim)
        ))
    ):
        raise RuntimeError(
            f"{unit_dir.name}: spec_sources.json must be "
            '{"files": [<source file>, ...]} with an optional "claim": <id>'
        )
    compiled = request["compilation"].get("source_files")
    if not isinstance(compiled, list):
        raise RuntimeError(
            f"{unit_dir.name}: spec_sources.json requires "
            "compilation.source_files"
        )
    seen = set()
    for raw in files:
        parts = Path(raw).parts if isinstance(raw, str) and raw else ()
        if (
            not parts
            or Path(raw).is_absolute()
            or any(part in (".", "..") for part in parts)
            or "\\" in raw
            or raw.startswith("-")
            or not raw.endswith(".rs")
            or Path(*parts).as_posix() != raw
        ):
            raise RuntimeError(
                f"{unit_dir.name}: invalid spec source {raw!r}"
            )
        if raw in seen:
            raise RuntimeError(
                f"{unit_dir.name}: duplicate spec source {raw!r}"
            )
        seen.add(raw)
        if raw not in compiled:
            raise RuntimeError(
                f"{unit_dir.name}: spec source {raw!r} is not in "
                "compilation.source_files"
            )
        path = resolved_src / raw
        # `resolved_src` is canonical, so a symlink anywhere below it makes
        # the canonical path differ.
        if not path.is_file() or path.resolve(strict=True) != path:
            raise RuntimeError(
                f"{unit_dir.name}: spec source {raw!r} is not a regular "
                f"file under {resolved_src}"
            )
    return list(files), claim


DEF_ID_BINDING_RE = re.compile(r"^\s*def\s+fn\d+_defId\s*:\s*DefId\b", re.M)


def _v2_specs_uses_def_ids(spec_path):
    """Return True if a `--format v2-specs` `Spec.lean` binds `DefId`s."""
    return bool(DEF_ID_BINDING_RE.search(spec_path.read_text(encoding="utf-8")))


def _crate_unit_spec_format(unit_dir, request, crate, claim):
    """Validate and return `'v2-module'` or `'v2-specs'` for a claim-bound unit."""
    proof = request.get("proof")
    sources = proof.get("sources") if isinstance(proof, dict) else None
    if not isinstance(sources, list) or not all(isinstance(s, dict) for s in sources):
        raise RuntimeError(f"{unit_dir.name}: request.json needs proof.sources")
    spec_sources = [s for s in sources if s.get("role") == "specification"]
    module = f"Specs.{crate}.{claim}"
    expected_v2_module = {
        "module": module,
        "path": f"Specs/{crate}/{claim}.lean",
        "role": "specification",
    }
    expected_v2_specs = {
        "module": "Spec",
        "path": "Spec.lean",
        "role": "specification",
    }
    spec_closure_file = unit_dir / SPEC_CLOSURE_FILE
    span_map_file = unit_dir / SPEC_SPAN_MAP_FILE
    if (
        spec_sources == [expected_v2_module]
        and proof.get("specification") == f"{module}.specs"
    ):
        if span_map_file.exists() or span_map_file.is_symlink():
            raise RuntimeError(
                f"{unit_dir.name}: v2-module unit must not carry {SPEC_SPAN_MAP_FILE}"
            )
        if spec_closure_file.is_symlink():
            raise RuntimeError(
                f"symlink disallowed in proof unit: {spec_closure_file}"
            )
        if spec_closure_file.is_file() or "spec_closure" in proof:
            if (
                proof.get("spec_closure") != SPEC_CLOSURE_FILE
                or not spec_closure_file.is_file()
            ):
                raise RuntimeError(
                    f"{unit_dir.name}: claim-bound unit with {SPEC_CLOSURE_FILE} "
                    f"must set proof.spec_closure to {SPEC_CLOSURE_FILE!r}"
                )
        return "v2-module"
    if (
        spec_sources == [expected_v2_specs]
        and proof.get("specification", "Spec.specs") == "Spec.specs"
    ):
        if (
            "spec_closure" in proof
            or spec_closure_file.exists()
            or spec_closure_file.is_symlink()
        ):
            raise RuntimeError(
                f"{unit_dir.name}: v2-specs unit must not carry "
                f"{SPEC_CLOSURE_FILE} or proof.spec_closure"
            )
        if span_map_file.is_symlink():
            raise RuntimeError(f"symlink disallowed in proof unit: {span_map_file}")
        if not span_map_file.is_file():
            raise RuntimeError(
                f"{unit_dir.name}: v2-specs unit requires {SPEC_SPAN_MAP_FILE}"
            )
        anneal_ci_lib.load_strict_json_object(
            span_map_file, f"{unit_dir.name}/{SPEC_SPAN_MAP_FILE}"
        )
        spec_lean = unit_dir / "Spec.lean"
        if spec_lean.is_symlink() or not spec_lean.is_file():
            raise RuntimeError(f"{unit_dir.name}: v2-specs unit missing Spec.lean")
        if (
            expected_unit_profile(unit_dir, request) != 2
            or specification_decl_kind(unit_dir, request) != "SpecsV2"
        ):
            raise RuntimeError(
                f"{unit_dir.name}: v2-specs Spec.lean must declare SpecsV2"
            )
        return "v2-specs"
    raise RuntimeError(
        f"{unit_dir.name}: a unit bound to claim {claim!r} must have exactly "
        f"the specification source {expected_v2_module} and proof.specification "
        f"{module}.specs, or {expected_v2_specs} and proof.specification "
        "'Spec.specs'"
    )


def _run_capture_for_v2_specs(
    arguments, unit_dir, request, cap_out_dir, *, src_dir=None
):
    """Capture `request` into `cap_out_dir/capture.json` for DefId-bound checks."""
    capture_bin = getattr(arguments, "capture", None)
    sysroot = getattr(arguments, "sysroot", None)
    if capture_bin is None or sysroot is None or request is None:
        raise RuntimeError(
            f"{unit_dir.name}: DefId-bound v2-specs check requires --capture, "
            "--sysroot, and request.json"
        )
    comp = _normalize_compilation(request["compilation"], request_defaults=True)
    resolved_src = Path(
        src_dir if src_dir is not None else arguments.src_dir
    ).resolve(strict=True)
    resolved_sysroot = Path(sysroot).resolve(strict=True)
    child_env = {"PATH": "/usr/bin:/bin"}
    lib_key = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
    child_env[lib_key] = str(resolved_sysroot / "lib")
    cmd = [
        str(capture_bin),
        "capture",
        "--source-root",
        str(resolved_src),
        "--crate-root",
        str(resolved_src / comp["crate_root"]),
        "--crate-name",
        comp["crate_name"],
        "--crate-type",
        comp["crate_type"],
        "--panic",
        comp["panic"],
        "--edition",
        comp["edition"],
        "--target",
        comp["target"],
        "--sysroot",
        str(resolved_sysroot),
        "--out-dir",
        str(cap_out_dir),
    ]
    if comp.get("overflow_checks"):
        cmd.append("--overflow-checks")
    for cfg_item in comp["cfg"]:
        cmd.append(f"--cfg={cfg_item}")
    for k, v in sorted(comp["env"].items()):
        cmd.append(f"--env={k}={v}")
    for rel in comp["source_files"]:
        cmd.extend(["--source-file", str(resolved_src / rel)])
    scope = request.get("scope") or {}
    for root in scope.get("roots", []):
        cmd.extend(["--select", root])
    for inst in scope.get("instantiations", []):
        cmd.extend([
            "--instantiate",
            json.dumps({"path": inst["path"], "args": list(inst["args"])}),
        ])
    for stub in scope.get("assumed_stubs", []):
        cmd.append(f"--assume-stub={stub}")
    proc = subprocess.run(
        cmd,
        cwd=resolved_src,
        env=child_env,
        capture_output=True,
        text=True,
        timeout=arguments.timeout,
        check=False,
    )
    cap_json = cap_out_dir / "capture.json"
    if proc.returncode != 0 or not cap_json.is_file():
        raise RuntimeError(
            f"{unit_dir.name}: anneal-rustc-capture failed for v2-specs "
            f"(exit {proc.returncode}): {proc.stdout}{proc.stderr}"
        )
    return cap_json


def discover_crate_units(zerocopy_proofs_dir, src_dir):
    """Return `(unit_dir, request, files, claim, crate)` for each unit under
    `zerocopy/proofs` whose specification is generated from inline
    specifications: one with a `spec_sources.json` that binds a claim.

    `verify_zerocopy.py` validates and verifies those units; this checks
    that their generated module is fresh and that their binding agrees with
    their request.
    """
    resolved_src = src_dir.resolve(strict=True)
    units = []
    seen = {}
    for entry in sorted(zerocopy_proofs_dir.iterdir(), key=lambda p: p.name):
        if entry.is_symlink():
            raise RuntimeError(f"symlink disallowed in proofs tree: {entry}")
        bound = entry / "spec_sources.json"
        if not entry.is_dir() or not (bound.exists() or bound.is_symlink()):
            continue
        request = load_strict_json(
            (entry / "request.json").read_text(encoding="utf-8")
        )
        if not isinstance(request, dict) or not isinstance(
            request.get("compilation"), dict
        ):
            raise RuntimeError(f"{entry.name}: request.json needs a compilation table")
        files, claim = load_spec_binding(entry, request, resolved_src)
        if claim is None:
            raise RuntimeError(
                f"{entry.name}: a zerocopy/proofs spec_sources.json must bind a claim"
            )
        crate = request["compilation"].get("crate_name")
        if not isinstance(crate, str) or not CLAIM_RE.fullmatch(crate):
            raise RuntimeError(f"{entry.name}: invalid compilation.crate_name {crate!r}")
        _crate_unit_spec_format(entry, request, crate, claim)
        # One claim is one module and one proof: splitting it across units
        # would give two modules the same name.
        claim_key = (crate, claim)
        if claim_key in seen:
            raise RuntimeError(
                f"{entry.name}: claim {claim!r} is already bound by {seen[claim_key]}"
            )
        seen[claim_key] = entry.name
        units.append((entry, request, files, claim, crate))
    return units


# Pinned `google/zerocopy` at `LEGACY_ZEROCOPY_PIN_REV` still carries a prose
# `/// # Safety` block and pre-safety-doc `spec-surface.golden.json` on
# `layout::add_scaled_metadata` (`proofs/05_layout_add_scaled_metadata`).
# Scope `--safety-docs=allow` strictly to that unit while pinned to that
# revision, and fail closed automatically once `ci/pins/zerocopy-dogfood.json`
# advances past it.
LEGACY_ZEROCOPY_PIN_REV = "491825bcdbd10e1357c10658819c148da26a9cdd"
LEGACY_SAFETY_DOCS_ALLOWLIST = frozenset({"05_layout_add_scaled_metadata"})
ZEROCOPY_DOGFOOD_PIN_PATH = Path(_CI_DIR) / "pins" / "zerocopy-dogfood.json"


def _safety_docs_args_for_crate_unit(unit_dir, *, pin_path=None):
    """Return `--safety-docs=allow` only for allowlisted units at the legacy pin."""
    if unit_dir.name not in LEGACY_SAFETY_DOCS_ALLOWLIST:
        return []
    path = ZEROCOPY_DOGFOOD_PIN_PATH if pin_path is None else Path(pin_path)
    if not path.is_file():
        return []
    pin = load_strict_json(path.read_text(encoding="utf-8"))
    if pin.get("revision") == LEGACY_ZEROCOPY_PIN_REV:
        return ["--safety-docs=allow"]
    return []


def check_crate_unit_freshness(
    arguments, unit_dir, files, claim, crate, *, fmt=None, request=None
):
    """Run `anneal-spec-lower --check` on a claim-bound `zerocopy/proofs` unit."""
    if request is None and (unit_dir / "request.json").is_file():
        request = load_strict_json(
            (unit_dir / "request.json").read_text(encoding="utf-8")
        )
    if fmt is None:
        if request is not None:
            fmt = _crate_unit_spec_format(unit_dir, request, crate, claim)
        elif (unit_dir / "Spec.lean").is_file() and not (
            unit_dir / f"Specs/{crate}/{claim}.lean"
        ).is_file():
            fmt = "v2-specs"
        else:
            fmt = "v2-module"
    safety_docs_args = _safety_docs_args_for_crate_unit(unit_dir)
    if fmt == "v2-module":
        cmd = [
            str(arguments.lower),
            "--src-root",
            str(arguments.src_dir.resolve(strict=True)),
            "--format",
            "v2-module",
            "--crate-slug",
            crate,
            "--claim",
            claim,
            *safety_docs_args,
            "--check",
            str(unit_dir),
            *files,
        ]
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=arguments.timeout,
            check=False,
        )
    elif fmt == "v2-specs":
        def run_lower(cap_args):
            return subprocess.run(
                [
                    str(arguments.lower),
                    "--src-root",
                    str(arguments.src_dir.resolve(strict=True)),
                    "--format",
                    "v2-specs",
                    "--claim",
                    claim,
                    *safety_docs_args,
                    *cap_args,
                    "--check",
                    str(unit_dir),
                    *files,
                ],
                capture_output=True,
                text=True,
                timeout=arguments.timeout,
                check=False,
            )

        if _v2_specs_uses_def_ids(unit_dir / "Spec.lean"):
            with tempfile.TemporaryDirectory(prefix="anneal-v2specs-cap-") as tmp:
                cap_json = _run_capture_for_v2_specs(
                    arguments,
                    unit_dir,
                    request,
                    Path(tmp) / "capture",
                    src_dir=arguments.src_dir,
                )
                proc = run_lower(["--capture-json", str(cap_json)])
        else:
            if request is not None:
                comp = _normalize_compilation(
                    request["compilation"], request_defaults=True
                )
                extra = ["--panic", comp["panic"]]
            else:
                extra = []
            proc = run_lower(extra)
    else:
        raise RuntimeError(f"{unit_dir.name}: unsupported spec format {fmt!r}")
    if proc.returncode != 0:
        raise RuntimeError(
            f"{unit_dir.name}: generated specification freshness check failed "
            f"(exit {proc.returncode}): {proc.stdout}{proc.stderr}"
        )


def check_freshness(arguments, unit_dir, request):
    """Run `anneal-spec-lower --check` on `unit_dir`.

    A companion `spec.rs` is lowered from the `anneal-spec` workspace root. A
    `spec_sources.json` unit is lowered from the crate source root, so editing
    an inline specification in the crate fails this check.
    """
    if (unit_dir / "spec_sources.json").is_file():
        src_root = arguments.src_dir.resolve(strict=True)
        inputs = load_spec_sources(unit_dir, request, src_root)
    else:
        src_root = arguments.src_root
        inputs = [os.path.relpath(unit_dir / "spec.rs", arguments.src_root)]
    proc = subprocess.run(
        [
            str(arguments.lower),
            "--src-root",
            str(src_root),
            "--check",
            str(unit_dir),
            *inputs,
        ],
        capture_output=True,
        text=True,
        timeout=arguments.timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"{unit_dir.name}: Spec.lean freshness check failed "
            f"(exit {proc.returncode}): {proc.stdout}{proc.stderr}"
        )


def list_targets(arguments, src_root, inputs):
    """Return `anneal-spec-lower --list-targets` for `inputs` under `src_root`."""
    proc = subprocess.run(
        [str(arguments.lower), "--src-root", str(src_root), "--list-targets", *inputs],
        capture_output=True,
        text=True,
        timeout=arguments.timeout,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"anneal-spec-lower --list-targets failed (exit {proc.returncode}): "
            f"{proc.stdout}{proc.stderr}"
        )
    return load_strict_json(proc.stdout)


def check_contract_uniqueness(arguments, units, crate_units=()):
    """Check that every specification in the crate has exactly one home.

    Specifications live in two places: attributes and `external_spec!` blocks
    in the crate's own sources, and units' companion `spec.rs` files. An item
    specified in the crate's sources is its single source of truth, so it may
    not also be specified in a companion file, and it must be lowered by
    exactly one unit; otherwise it is an orphan that no proof covers, or a
    specification that two units would each claim. An `anneal-spec` unit's
    `spec_sources.json` lowers every item in its files; a claim-bound
    `zerocopy/proofs` unit (`crate_units`, from `discover_crate_units`)
    lowers the items of its claim in its files. Companion files are
    independent test fixtures and may specify the same item differently (for
    example, with and without a step bound).
    """
    src_dir = arguments.src_dir.resolve(strict=True)
    crate_files = []
    for path in sorted(src_dir.rglob("*")):
        if path.is_symlink():
            raise RuntimeError(f"contract uniqueness: symlink in {src_dir}: {path}")
        if path.suffix == ".rs" and path.is_file():
            crate_files.append(path.relative_to(src_dir).as_posix())
    # `--list-targets` rejects an item specified twice within the crate.
    crate_targets = list_targets(arguments, src_dir, crate_files)
    in_crate = {e["target"]: f"zerocopy/src/{e['file']}" for e in crate_targets}
    # `(files, claim or None, unit name)` for every unit that lowers crate
    # sources.
    owners = [
        (set(files), claim, unit_dir.name)
        for unit_dir, _, files, claim, _ in crate_units
    ]
    companion_targets = 0
    errors = []
    for unit_dir, request in units:
        if (unit_dir / "spec_sources.json").is_file():
            files = load_spec_sources(unit_dir, request, src_dir)
            owners.append((set(files), None, unit_dir.name))
            continue
        spec = os.path.relpath(unit_dir / "spec.rs", arguments.src_root)
        for entry in list_targets(arguments, arguments.src_root, [spec]):
            companion_targets += 1
            if entry["target"] in in_crate:
                errors.append(
                    f"`{entry['target']}` is specified in both "
                    f"{in_crate[entry['target']]} and {entry['file']}"
                )
    for entry in crate_targets:
        units_for = [
            name
            for files, claim, name in owners
            if entry["file"] in files and claim in (None, entry["claim"])
        ]
        if len(units_for) != 1:
            errors.append(
                f"`{entry['target']}` (zerocopy/src/{entry['file']}) must be "
                f"lowered by exactly one unit, not {sorted(units_for) or 'none'}"
            )
    if errors:
        raise RuntimeError("contract uniqueness:\n  " + "\n  ".join(errors))
    return {
        "crate_targets": len(crate_targets),
        "companion_targets": companion_targets,
        "crate_units": len(crate_units),
    }


def trusted_module_order(
    trusted_root, root_module=SPEC_IMPORT_ROOT, *, extra_roots=()
):
    """Return `(module, source)` for `root_module`'s `Trusted.*` closure.

    Modules come in dependency order, so each compiles after its imports.
    """
    sources = {}
    for path in [trusted_root / "Trusted.lean", *(trusted_root / "Trusted").rglob("*.lean")]:
        if path.is_symlink() or not path.is_file():
            raise RuntimeError(f"invalid Trusted Lean source: {path}")
        rel = path.relative_to(trusted_root).with_suffix("")
        sources[".".join(rel.parts)] = path
    order = []
    state = {}

    def visit(module, chain):
        if state.get(module) == "done":
            return
        if state.get(module) == "active":
            raise RuntimeError(f"Trusted import cycle: {' -> '.join(chain)}")
        if module not in sources:
            raise RuntimeError(f"missing Trusted module {module} (via {' -> '.join(chain)})")
        state[module] = "active"
        text = sources[module].read_text(encoding="utf-8")
        for dep in TRUSTED_IMPORT_RE.findall(text):
            visit(dep, [*chain, dep])
        state[module] = "done"
        order.append((module, sources[module]))

    visit(root_module, [root_module])
    for extra in extra_roots:
        visit(extra, [extra])
    return order


def theory_module_order(theory_root, root_module=HINTS_IMPORT_ROOT):
    """Return `(module, source)` for `root_module`'s `Anneal.*` closure."""
    anneal_dir = theory_root / "Anneal"
    if anneal_dir.is_symlink() or not anneal_dir.is_dir():
        raise RuntimeError(f"invalid theory Lean root: {anneal_dir}")
    sources = {}
    for path in anneal_dir.rglob("*.lean"):
        if path.is_symlink() or not path.is_file():
            raise RuntimeError(f"invalid Anneal Lean source: {path}")
        rel = path.relative_to(theory_root).with_suffix("")
        sources[".".join(rel.parts)] = path
    order = []
    state = {}

    def visit(module, chain):
        if state.get(module) == "done":
            return
        if state.get(module) == "active":
            raise RuntimeError(f"Anneal import cycle: {' -> '.join(chain)}")
        if module not in sources:
            raise RuntimeError(f"missing Anneal module {module} (via {' -> '.join(chain)})")
        state[module] = "active"
        text = sources[module].read_text(encoding="utf-8")
        for dep in ANNEAL_IMPORT_RE.findall(text):
            visit(dep, [*chain, dep])
        state[module] = "done"
        order.append((module, sources[module]))

    visit(root_module, [root_module])
    return order


def _prebuilt_theory_lib(arguments):
    """Return a prebuilt `.olean` dir holding `Anneal/LoopInvV2.olean`, if any."""
    prebuilt = getattr(arguments, "prebuilt_dir", None)
    if prebuilt is None:
        return None
    prebuilt = Path(prebuilt)
    for cand in (prebuilt, prebuilt / "lib"):
        if (cand / "Anneal/LoopInvV2.olean").is_file():
            return cand
    return None


def _run_lean_silently(arguments, lean_args, lib_dir, what):
    """Run Lean with `LEAN_PATH=lib_dir`; any message is a failure.

    Generated Lean must compile without warnings too, since `sorry` and
    linter findings surface only as warnings.
    """
    env = {"PATH": "/usr/bin:/bin", "LEAN_PATH": str(lib_dir)}
    for key in ("HOME", "TMPDIR", "LEAN_SYSROOT", "LD_LIBRARY_PATH"):
        if key in os.environ:
            env[key] = os.environ[key]
    proc = subprocess.run(
        [str(arguments.lean), *lean_args],
        env=env,
        capture_output=True,
        text=True,
        timeout=arguments.timeout,
        check=False,
    )
    if proc.returncode != 0 or proc.stdout or proc.stderr:
        raise RuntimeError(
            f"lean-compile: {what} failed (exit {proc.returncode}): "
            f"{proc.stdout}{proc.stderr}"
        )


def run_lean_compile_check(arguments, work_dir):
    """Compile the lowering fixture's generated `Spec.lean` and `Check.lean`.

    The zerocopy units only cover the lowerings their specifications use, so
    `tests/lean_compile/spec.rs` exercises every lowering that names a Lean
    library function. Its `Spec.lean` is built against `Trusted` `.olean`s
    compiled from this checkout, and `Check.lean` pins what its helpers mean.
    """
    fixture = arguments.src_root / LEAN_COMPILE_FIXTURE
    out_dir = work_dir / "lean-compile"
    lib_dir = out_dir / "lib"
    lib_dir.mkdir(parents=True)
    lower_proc = subprocess.run(
        [
            str(arguments.lower),
            "--src-root",
            str(arguments.src_root),
            "--out-dir",
            str(out_dir),
            f"{LEAN_COMPILE_FIXTURE}/spec.rs",
        ],
        capture_output=True,
        text=True,
        timeout=arguments.timeout,
        check=False,
    )
    if lower_proc.returncode != 0:
        raise RuntimeError(
            "lean-compile: anneal-spec-lower failed: "
            f"{lower_proc.stdout}{lower_proc.stderr}"
        )
    bridge_src = arguments.trusted_lean / "Trusted/Framework/Bridge.lean"
    extra_roots = (
        ("Trusted.Framework.Bridge",)
        if bridge_src.exists() or bridge_src.is_symlink()
        else ()
    )
    modules = trusted_module_order(
        arguments.trusted_lean, extra_roots=extra_roots
    )
    for module, source in modules:
        olean = lib_dir / f"{module.replace('.', '/')}.olean"
        olean.parent.mkdir(parents=True, exist_ok=True)
        _run_lean_silently(
            arguments,
            [f"--root={arguments.trusted_lean}", "-o", str(olean), str(source)],
            lib_dir,
            module,
        )
    # `cargo-anneal` compiles the specification with auto-bound implicits
    # disabled, so an unbound name in a generated declaration must fail here
    # too rather than silently becoming a universally quantified variable.
    _run_lean_silently(
        arguments,
        [
            "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false",
            f"--root={out_dir}",
            "-o",
            str(lib_dir / "Spec.olean"),
            str(out_dir / "Spec.lean"),
        ],
        lib_dir,
        "generated Spec.lean",
    )
    _run_lean_silently(
        arguments, [str(fixture / "Check.lean")], lib_dir, "Check.lean"
    )
    # Each of the fixture's claims also lowers to a span-free module, which
    # must compile as a Lean module: its public `specs` may only refer to
    # public declarations, and it carries only the helpers its claim reaches.
    spec_rs = f"{LEAN_COMPILE_FIXTURE}/spec.rs"
    claims = sorted(
        {e["claim"] for e in list_targets(arguments, arguments.src_root, [spec_rs])}
    )
    if not claims:
        raise RuntimeError(
            f"lean-compile: anneal-spec-lower --list-targets found no items in {spec_rs}"
        )
    v2_dir = out_dir / "v2"
    for claim in claims:
        lower_proc = subprocess.run(
            [
                str(arguments.lower),
                "--src-root",
                str(arguments.src_root),
                "--format",
                "v2-module",
                "--crate-slug",
                "lean_compile",
                "--claim",
                claim,
                "--out-dir",
                str(v2_dir),
                spec_rs,
            ],
            capture_output=True,
            text=True,
            timeout=arguments.timeout,
            check=False,
        )
        if lower_proc.returncode != 0:
            raise RuntimeError(
                f"lean-compile: anneal-spec-lower --claim {claim} failed: "
                f"{lower_proc.stdout}{lower_proc.stderr}"
            )
        rel = Path("Specs/lean_compile") / f"{claim}.lean"
        olean = lib_dir / rel.with_suffix(".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        _run_lean_silently(
            arguments,
            [
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                f"--root={v2_dir}",
                "-o",
                str(olean),
                str(v2_dir / rel),
            ],
            lib_dir,
            f"generated module {rel}",
        )
    result = {
        "status": "compiled",
        "trusted_modules": len(modules),
        "v2_modules": len(claims),
    }
    hints_fixture = fixture / "hints"
    if (hints_fixture / "lib.rs").is_file():
        prebuilt_lib = _prebuilt_theory_lib(arguments)
        if prebuilt_lib is not None and (prebuilt_lib / "Trusted/MirSemantics.olean").is_file():
            hints_base_path = str(prebuilt_lib)
        else:
            theory_root = getattr(arguments, "theory_lean", None)
            if theory_root is None:
                theory_root = arguments.trusted_lean.parent.parent / "theory"
            theory_modules = theory_module_order(Path(theory_root))
            compiled_trusted = {m for m, _ in modules}
            needed_trusted = []
            for _, src in theory_modules:
                for dep in TRUSTED_IMPORT_RE.findall(src.read_text(encoding="utf-8")):
                    if dep not in compiled_trusted and dep not in needed_trusted:
                        needed_trusted.append(dep)
            if needed_trusted:
                extra_trusted = trusted_module_order(
                    arguments.trusted_lean,
                    root_module=needed_trusted[0],
                    extra_roots=tuple(needed_trusted[1:]),
                )
                for module, source in extra_trusted:
                    if module in compiled_trusted:
                        continue
                    compiled_trusted.add(module)
                    olean = lib_dir / f"{module.replace('.', '/')}.olean"
                    olean.parent.mkdir(parents=True, exist_ok=True)
                    _run_lean_silently(
                        arguments,
                        [f"--root={arguments.trusted_lean}", "-o", str(olean), str(source)],
                        lib_dir,
                        module,
                    )
            for module, source in theory_modules:
                olean = lib_dir / f"{module.replace('.', '/')}.olean"
                olean.parent.mkdir(parents=True, exist_ok=True)
                _run_lean_silently(
                    arguments,
                    [f"--root={theory_root}", "-o", str(olean), str(source)],
                    lib_dir,
                    module,
                )
            hints_base_path = str(lib_dir)
        hints_v1_dir = out_dir / "hints_v1"
        hints_v1_lib = out_dir / "hints_v1_lib"
        hints_v1_lib.mkdir(parents=True)
        lower_v1 = subprocess.run(
            [
                str(arguments.lower),
                "--src-root",
                str(hints_fixture),
                "--capture-json",
                str(hints_fixture / "capture.json"),
                "--hint-span-map",
                str(hints_fixture / "mir_span_map.json"),
                "--out-dir",
                str(hints_v1_dir),
                "lib.rs",
            ],
            capture_output=True,
            text=True,
            timeout=arguments.timeout,
            check=False,
        )
        if lower_v1.returncode != 0:
            raise RuntimeError(
                "lean-compile: anneal-spec-lower hints v1 failed: "
                f"{lower_v1.stdout}{lower_v1.stderr}"
            )
        v1_path = f"{hints_v1_lib}:{hints_base_path}"
        _run_lean_silently(
            arguments,
            [
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                f"--root={hints_v1_dir}",
                "-o",
                str(hints_v1_lib / "Spec.olean"),
                str(hints_v1_dir / "Spec.lean"),
            ],
            v1_path,
            "generated hints Spec.lean",
        )
        _run_lean_silently(
            arguments,
            [
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                f"--root={hints_v1_dir}",
                "-o",
                str(hints_v1_lib / "Hints.olean"),
                str(hints_v1_dir / "Hints.lean"),
            ],
            v1_path,
            "generated Hints.lean",
        )
        hints_v2_dir = out_dir / "hints_v2"
        hints_v2_lib = out_dir / "hints_v2_lib"
        hints_v2_lib.mkdir(parents=True)
        lower_v2 = subprocess.run(
            [
                str(arguments.lower),
                "--src-root",
                str(hints_fixture),
                "--format",
                "v2-module",
                "--crate-slug",
                "lean_compile",
                "--claim",
                "count_up",
                "--capture-json",
                str(hints_fixture / "capture.json"),
                "--hint-span-map",
                str(hints_fixture / "mir_span_map.json"),
                "--out-dir",
                str(hints_v2_dir),
                "lib.rs",
            ],
            capture_output=True,
            text=True,
            timeout=arguments.timeout,
            check=False,
        )
        if lower_v2.returncode != 0:
            raise RuntimeError(
                "lean-compile: anneal-spec-lower hints v2-module failed: "
                f"{lower_v2.stdout}{lower_v2.stderr}"
            )
        v2_path = f"{hints_v2_lib}:{hints_base_path}"
        for rel, what in (
            (Path("Specs/lean_compile/count_up.lean"), "generated hints v2 Spec"),
            (Path("Proof/Hints/lean_compile/count_up.lean"), "generated hints v2 Hints.lean"),
        ):
            olean = hints_v2_lib / rel.with_suffix(".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            _run_lean_silently(
                arguments,
                [
                    "-DautoImplicit=false",
                    "-DrelaxedAutoImplicit=false",
                    f"--root={hints_v2_dir}",
                    "-o",
                    str(olean),
                    str(hints_v2_dir / rel),
                ],
                v2_path,
                what,
            )
        result["hints_modules"] = 2
    return result


def verify_unit(arguments, unit_dir, request, artifacts_root):
    """Run `cargo-anneal verify` on one unit and validate its Receipt v3."""
    check_freshness(arguments, unit_dir, request)
    proof = request["proof"]
    if "spec_closure" in proof:
        if proof["spec_closure"] != SPEC_CLOSURE_FILE:
            raise RuntimeError(
                f"{unit_dir.name}: proof.spec_closure must be "
                f"{SPEC_CLOSURE_FILE!r}, got {proof['spec_closure']!r}"
            )
        spec_closure_sha256 = anneal_ci_lib.sha256_raw_file(
            unit_dir / SPEC_CLOSURE_FILE,
            reject_symlink=True,
            missing_label=unit_dir.name,
        ).hex()
        expected_envelope = True
    else:
        sc_path = unit_dir / SPEC_CLOSURE_FILE
        if sc_path.exists() or sc_path.is_symlink():
            raise RuntimeError(
                f"{unit_dir.name}: {SPEC_CLOSURE_FILE} present without "
                "proof.spec_closure"
            )
        spec_closure_sha256 = None
        expected_envelope = False
    cmd = [
        str(arguments.cli),
        "verify",
        "--format",
        "json",
        "--request",
        str(unit_dir / "request.json"),
        "--capture",
        str(arguments.capture),
        "--sysroot",
        str(arguments.sysroot),
        "--lean",
        str(arguments.lean),
        "--artifacts",
        str(artifacts_root / unit_dir.name),
    ]
    prebuilt_dir = getattr(arguments, "prebuilt_dir", None)
    if prebuilt_dir is not None:
        cmd.extend(["--prebuilt-dir", str(prebuilt_dir)])
    started = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=unit_dir,
        capture_output=True,
        text=True,
        timeout=arguments.timeout,
        check=False,
    )
    elapsed = round(time.monotonic() - started, 3)
    (artifacts_root / f"{unit_dir.name}.stdout").write_text(
        proc.stdout, encoding="utf-8"
    )
    (artifacts_root / f"{unit_dir.name}.stderr").write_text(
        proc.stderr, encoding="utf-8"
    )
    receipt = validate_receipt(
        unit_dir.name,
        proc.returncode,
        proc.stdout,
        proc.stderr,
        request["scope"]["roots"],
        expected_profile=1,
        expected_spec_decl=proof["specification"],
        expected_proof_thm=proof["theorem"],
        expected_envelope=expected_envelope,
        expected_spec_closure_sha256=spec_closure_sha256,
    )
    return unit_dir.name, {
        "status": receipt["status"],
        "axioms": receipt["audit"]["axioms"],
        "elaboration_sandbox": receipt["elaboration_sandbox"],
        "wall_seconds": elapsed,
    }


def _rewrite_source_root(unit_dir, src_dir):
    req_path = unit_dir / "request.json"
    req = load_strict_json(req_path.read_text(encoding="utf-8"))
    req["compilation"]["source_root"] = os.path.relpath(src_dir, unit_dir)
    req_path.write_text(json.dumps(req, indent=2) + "\n", encoding="utf-8")
    return req


NEG_SPEC_NEEDLE = "ensures(|count| count == 0)"
NEG_SPEC_MUTATION = "ensures(|count| count == 1)"


def _mutate_negative_spec(arguments, neg_dir, work_dir):
    """Falsify the negative-control unit's Rust specification.

    A companion `spec.rs` is mutated in the copied unit. For a
    `spec_sources.json` unit, the crate sources are copied, the inline
    specification is mutated in the copy, and the unit's request is pointed at
    it. Returns the lowering command that regenerates the unit's specification
    (`Spec.lean`, or a claim-bound unit's generated `Specs/<crate>/<claim>.lean`).
    """
    def mutate_once(paths, what):
        # The needle must occur exactly once across all of `paths`.
        texts = {p: p.read_text(encoding="utf-8") for p in paths}
        if sum(t.count(NEG_SPEC_NEEDLE) for t in texts.values()) != 1:
            raise RuntimeError(f"failed to mutate {what}")
        for p, t in texts.items():
            if NEG_SPEC_NEEDLE in t:
                p.write_text(
                    t.replace(NEG_SPEC_NEEDLE, NEG_SPEC_MUTATION),
                    encoding="utf-8",
                )

    if not (neg_dir / "spec_sources.json").is_file():
        spec_rs = neg_dir / "spec.rs"
        mutate_once([spec_rs], "negative-control spec.rs")
        return [str(arguments.lower), "--out-dir", str(neg_dir), str(spec_rs)]
    src_dir = arguments.src_dir.resolve(strict=True)
    request = load_strict_json(
        (neg_dir / "request.json").read_text(encoding="utf-8")
    )
    files, claim = load_spec_binding(neg_dir, request, src_dir)
    neg_src = work_dir / f"{neg_dir.name}-src"
    shutil.copytree(src_dir, neg_src, symlinks=True)
    mutate_once(
        [neg_src / f for f in files],
        "the negative-control inline specification",
    )
    request = _rewrite_source_root(neg_dir, neg_src)
    claim_args = []
    if claim is not None:
        crate = request["compilation"]["crate_name"]
        fmt = _crate_unit_spec_format(neg_dir, request, crate, claim)
        if fmt == "v2-specs":
            claim_args = ["--format", "v2-specs", "--claim", claim]
            if _v2_specs_uses_def_ids(neg_dir / "Spec.lean"):
                cap_json = _run_capture_for_v2_specs(
                    arguments,
                    neg_dir,
                    request,
                    work_dir / f"{neg_dir.name}-cap",
                    src_dir=neg_src,
                )
                claim_args.extend(["--capture-json", str(cap_json)])
            else:
                comp = _normalize_compilation(
                    request["compilation"], request_defaults=True
                )
                claim_args.extend(["--panic", comp["panic"]])
        else:
            claim_args = [
                "--format",
                "v2-module",
                "--crate-slug",
                crate,
                "--claim",
                claim,
            ]
    return [
        str(arguments.lower),
        "--src-root",
        str(neg_src),
        *claim_args,
        "--out-dir",
        str(neg_dir),
        *files,
    ]


def _specification_path(unit_dir):
    """The unit's specification source: `Spec.lean`, or the generated module
    a claim-bound unit's request names."""
    request = load_strict_json(
        (unit_dir / "request.json").read_text(encoding="utf-8")
    )
    paths = [
        s["path"]
        for s in request["proof"]["sources"]
        if s.get("role") == "specification"
    ]
    if len(paths) != 1:
        raise RuntimeError(f"{unit_dir.name}: expected one specification source")
    return unit_dir / paths[0]


def _refresh_root_spec_closure_source(neg_dir, mutated_spec_text):
    """Update `root_spec_module` source lines/digest in `spec-surface.golden.json`."""
    sc_path = neg_dir / "spec-surface.golden.json"
    if not sc_path.is_file():
        return
    sc_data = load_strict_json(sc_path.read_text(encoding="utf-8"))
    trailing_newline = mutated_spec_text.endswith("\n")
    body = (
        mutated_spec_text[:-1]
        if trailing_newline
        else mutated_spec_text
    )
    sc_data["root_spec_module"]["sha256"] = hashlib.sha256(
        mutated_spec_text.encode("utf-8")
    ).hexdigest()
    sc_data["root_spec_module"]["trailing_newline"] = trailing_newline
    sc_data["root_spec_module"]["lines"] = (
        [] if (not body and not trailing_newline) else body.split("\n")
    )
    sc_path.write_text(json.dumps(sc_data, indent=2) + "\n", encoding="utf-8")


def run_negative_controls(arguments, base_unit_dir, work_dir):
    """Confirm mutated Rust specs, mismatched signatures, and stale closures fail closed."""
    cases = ["mutated_spec_rs", "mismatched_signature"]
    if (base_unit_dir / "spec-surface.golden.json").is_file():
        cases.append("tampered_spec_closure")
    results = {}
    for case in cases:
        neg_dir = work_dir / f"neg-{case}"
        shutil.copytree(base_unit_dir, neg_dir, symlinks=True)
        _rewrite_source_root(neg_dir, arguments.src_dir)
        if case == "mutated_spec_rs":
            lower_cmd = _mutate_negative_spec(arguments, neg_dir, work_dir)
            lower_proc = subprocess.run(
                lower_cmd,
                capture_output=True,
                text=True,
                timeout=arguments.timeout,
                check=False,
            )
            if lower_proc.returncode != 0:
                raise RuntimeError(
                    f"{case}: anneal-spec-lower failed: "
                    f"{lower_proc.stdout}{lower_proc.stderr}"
                )
        elif case == "mismatched_signature":
            spec_lean = _specification_path(neg_dir)
            lean_text = spec_lean.read_text(encoding="utf-8")
            mutated = lean_text.replace(
                "ret := .int .isize false }",
                "ret := .int .i32 false }",
                1,
            )
            if mutated == lean_text and "bodyMatchesSpecSigV2" in lean_text:
                mutated = lean_text.replace(
                    "(.int .isize false)",
                    "(.int .i32 false)",
                    1,
                )
            if mutated == lean_text:
                raise RuntimeError(
                    f"failed to mutate MirSignature in {spec_lean.name}"
                )
            spec_lean.write_text(mutated, encoding="utf-8")
            _refresh_root_spec_closure_source(neg_dir, mutated)
        elif case == "tampered_spec_closure":
            sc_path = neg_dir / "spec-surface.golden.json"
            sc_data = load_strict_json(sc_path.read_text(encoding="utf-8"))
            entries = sc_data.get("envelope_summary", {}).get("entries", [])
            if not entries:
                raise RuntimeError(
                    f"{case}: expected non-empty envelope_summary.entries in {sc_path}"
                )
            entries[0]["terminates"] = not bool(entries[0]["terminates"])
            sc_path.write_text(
                json.dumps(sc_data, indent=2) + "\n", encoding="utf-8"
            )
        else:
            raise RuntimeError(f"unknown negative control case {case!r}")

        art_dir = work_dir / f"neg-artifacts-{case}"
        neg_cmd = [
            str(arguments.cli),
            "verify",
            "--format",
            "json",
            "--request",
            str(neg_dir / "request.json"),
            "--capture",
            str(arguments.capture),
            "--sysroot",
            str(arguments.sysroot),
            "--lean",
            str(arguments.lean),
            "--artifacts",
            str(art_dir),
        ]
        prebuilt_dir = getattr(arguments, "prebuilt_dir", None)
        if prebuilt_dir is not None:
            neg_cmd.extend(["--prebuilt-dir", str(prebuilt_dir)])
        proc = subprocess.run(
            neg_cmd,
            cwd=neg_dir,
            capture_output=True,
            text=True,
            timeout=arguments.timeout,
            check=False,
        )
        (work_dir / f"neg-{case}.stdout").write_text(
            proc.stdout, encoding="utf-8"
        )
        (work_dir / f"neg-{case}.stderr").write_text(
            proc.stderr, encoding="utf-8"
        )
        if proc.returncode == 0:
            raise RuntimeError(
                f"{case}: negative control unexpectedly succeeded: {proc.stdout}"
            )
        try:
            receipt = load_strict_json(proc.stdout)
        except ValueError as exc:
            raise RuntimeError(
                f"{case}: invalid negative-control JSON receipt: {exc}\n"
                f"stdout={proc.stdout[:800]}\nstderr={proc.stderr[:800]}"
            ) from exc
        if receipt.get("status") != "proof_failed":
            raise RuntimeError(
                f"{case}: expected status 'proof_failed', got {receipt!r}"
            )
        if case == "tampered_spec_closure" and "spec-closure" not in json.dumps(
            receipt
        ):
            raise RuntimeError(
                f"{case}: expected spec-closure mismatch in receipt, got {receipt!r}"
            )
        results[case] = {"status": receipt["status"], "exit": proc.returncode}
    return results


def run_suite(arguments, work_dir):
    """Run all positive unit verifications and negative controls."""
    lean_compile = run_lean_compile_check(arguments, work_dir)
    units = discover_spec_units(arguments.proofs_dir, arguments.src_dir)
    crate_units = discover_crate_units(
        arguments.zerocopy_proofs_dir, arguments.src_dir
    )
    for unit_dir, request, files, claim, crate in crate_units:
        check_crate_unit_freshness(
            arguments, unit_dir, files, claim, crate, request=request
        )
    uniqueness = check_contract_uniqueness(arguments, units, crate_units)
    workers = max(1, min(arguments.jobs, len(units)))
    started = time.monotonic()
    unit_results = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [
            pool.submit(verify_unit, arguments, unit_dir, request, work_dir)
            for unit_dir, request in units
        ]
        for future in futures:
            name, record = future.result()
            unit_results[name] = record
    # The base is a claim-bound `zerocopy/proofs` unit, or an `anneal-spec`
    # unit of the same name.
    neg_base = next(
        (u for u in [u for u, _ in units] + [c[0] for c in crate_units]
         if u.name == NEG_UNIT),
        None,
    )
    if neg_base is None:
        raise RuntimeError(f"missing negative-control base unit {NEG_UNIT}")
    negatives = run_negative_controls(arguments, neg_base, work_dir)
    summary = {
        "units": unit_results,
        "unit_count": len(unit_results),
        "negatives": negatives,
        "lean_compile": lean_compile,
        "contract_uniqueness": uniqueness,
        "elapsed_seconds": round(time.monotonic() - started, 3),
    }
    (work_dir / "summary.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2))
    return summary


def main(argv=None):
    anneal_root = Path(__file__).resolve().parents[1]
    env_zc = os.environ.get("ANNEAL_ZEROCOPY_ROOT")
    if env_zc:
        repo_root = Path(env_zc).parent
    elif Path("/opt/zerocopy-dogfood/zerocopy").is_dir():
        repo_root = Path("/opt/zerocopy-dogfood")
    else:
        repo_root = anneal_root.parent
    spec_root = anneal_root / "tools/anneal-spec"

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--proofs-dir",
        type=Path,
        default=spec_root / "tests/zerocopy",
    )
    parser.add_argument("--src-root", type=Path, default=spec_root)
    parser.add_argument("--src-dir", type=Path, default=repo_root / "zerocopy/src")
    parser.add_argument(
        "--zerocopy-proofs-dir",
        type=Path,
        default=repo_root / "zerocopy/proofs",
        help="Claim-bound units here are checked for freshness and uniqueness.",
    )
    parser.add_argument(
        "--trusted-lean", type=Path, default=anneal_root / "trusted/lean"
    )
    parser.add_argument(
        "--lean-compile-only",
        action="store_true",
        help="Only lower and compile the tests/lean_compile fixture.",
    )
    parser.add_argument("--artifacts-dir", type=Path)
    parser.add_argument(
        "--jobs", type=int, default=min(4, max(1, os.cpu_count() or 1))
    )
    parser.add_argument("--timeout", type=int, default=600)
    for name in ("cli", "capture", "sysroot", "lean", "lower"):
        parser.add_argument(f"--{name}", type=Path)
    parser.add_argument(
        "--prebuilt-dir",
        type=Path,
        help="Optional prebuilt .olean bundle directory forwarded to cargo-anneal verify",
    )

    arguments = parser.parse_args(argv)
    env_fallbacks = {
        "cli": env_tool(["ANNEAL_CLI", "ANNEAL_TEST_CARGO_ANNEAL"]),
        "capture": env_tool(["ANNEAL_CAPTURE"], "bin/anneal-rustc-capture"),
        "sysroot": env_tool(["ANNEAL_SYSROOT", "ANNEAL_TEST_RUST_SYSROOT"], "rust"),
        "lean": env_tool(["ANNEAL_LEAN"], "lean/bin/lean"),
        "lower": env_tool(["ANNEAL_SPEC_LOWER"]),
    }
    for name, fallback in env_fallbacks.items():
        if getattr(arguments, name) is None:
            setattr(arguments, name, fallback)
    required_tools = (
        ("lean", "lower")
        if arguments.lean_compile_only
        else ("cli", "capture", "sysroot", "lean", "lower")
    )
    for required in required_tools:
        val = getattr(arguments, required)
        if val is None:
            parser.error(f"the following arguments are required: --{required}")
        setattr(arguments, required, val.resolve(strict=True))
    if arguments.prebuilt_dir is not None:
        arguments.prebuilt_dir = arguments.prebuilt_dir.resolve(strict=True)

    # The directory may be absent, but not a symlink: keep its last component
    # unresolved so that `discover_spec_units` sees it as it is.
    arguments.proofs_dir = (
        arguments.proofs_dir.parent.resolve(strict=True) / arguments.proofs_dir.name
    )
    arguments.src_root = arguments.src_root.resolve(strict=True)
    arguments.src_dir = arguments.src_dir.resolve(strict=True)
    arguments.zerocopy_proofs_dir = arguments.zerocopy_proofs_dir.resolve(strict=True)
    arguments.trusted_lean = arguments.trusted_lean.resolve(strict=True)

    def run(work_dir):
        if arguments.lean_compile_only:
            print(json.dumps(run_lean_compile_check(arguments, work_dir), indent=2))
        else:
            run_suite(arguments, work_dir)

    if arguments.artifacts_dir is not None:
        arguments.artifacts_dir.mkdir(mode=0o700, parents=True, exist_ok=True)
        run(arguments.artifacts_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(
            prefix="anneal-spec-zerocopy-"
        ) as tmp:
            run(Path(tmp))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
