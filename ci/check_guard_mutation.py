# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Guard-mutation CI check for Anneal's MIR semantics, auditor, and capture.

Why this check exists
---------------------

Positive verification proofs and positive canary suites cannot catch an
accidental deletion or weakening of an undefined-behavior (UB) guard or policy
rejection branch. If a refactor drops division-by-zero checking, removes an
alignment check, disables a MIR capture refusal, or loosens an import
restriction, every positive proof still succeeds while unsound programs
silently become provable.

This script closes that blind spot by performing single-guard mutation testing
in temporary directories (never modifying the repository working tree):

1. Against the unmodified TCB sources, every negative refutation theorem in
   `ci/fixtures/guard_mutation/` must compile with zero errors, every negative
   header or boundary fixture must be rejected by `TrustedBoundary.lean` with
   a policy error (`exit 1`, `"category": "policy"`), and every negative
   `anneal-rustc-capture` witness or unit test must reject as expected.
2. For each cataloged guard, the runner disables only that guard inside a fresh
   `tempfile.TemporaryDirectory()` copy, confirms that the mutated TCB module
   and positive sanity checks still compile/pass cleanly (preventing syntax or
   type errors from masquerading as mutant kills), and verifies that the
   guard's targeted negative refutation fails with a proof/type error on the
   target theorem (or flips from reject to accept in `TrustedBoundary.lean` /
   `anneal-rustc-capture`, or breaks its targeted negative unit test).
3. The check exits `0` only if 100% of executed guards are killed.

What this check guarantees — and what it does NOT guarantee
-----------------------------------------------------------

- **Guarantees:** Every guard listed in `MIR_SEMANTICS_GUARDS`,
  `AUDIT_HEADER_GUARDS`, `AUDIT_BOUNDARY_GUARDS`, and `EXTRACT_GUARDS` is
  exercised by a targeted negative refutation, auditor/capture witness, or unit
  test whose outcome changes when that single guard is weakened. Most entries
  verify sole UB or admission gates; `EXTRACT_GUARDS` entries marked
  `allow_downstream_fallback=True` (`extract_reject_cleanup_block`,
  `extract_reject_uninstantiated_generic_fn`, and
  `extract_eval_required_consts`) pin diagnostic precedence ahead of downstream
  refusals, and `MIR_SEMANTICS_GUARDS` also includes lockstep fault-kind
  classification, Profile-v1 alignment, and function-level defense-in-depth
  guards labeled in their descriptions.
- **Does NOT guarantee:** Coverage of unmodeled Rust semantics, guards added to
  `Trusted/MirSemantics/`, `TrustedBoundary.lean`, or
  `trusted/rustc-capture/src/` without a catalog entry, or automatic GitHub
  Actions execution of `EXTRACT_GUARDS` until `--suite extract_guards` is wired
  into a `rustc-dev` CI job (invoking `--suite all` without a `rustc-dev`
  toolchain auto-skips `extract_guards`, while
  `run_anneal_check.sh guard-mutation` passes `--lean-only` explicitly; both
  record `extract_guards` in `skipped_suites`).

How to add a new guard
----------------------

Whenever a new UB check lands in `trusted/lean/Trusted/MirSemantics/`, a new
policy guard lands in `trusted/audit/TrustedBoundary.lean`, or a new admission
guard lands in `trusted/rustc-capture/src/`:

1. Add a minimal negative refutation theorem `refute_<guard_id>` in the
   corresponding `ci/fixtures/guard_mutation/*Refutations.lean` file (or a
   negative fixture/unit test for `AUDIT_HEADER_GUARDS`,
   `AUDIT_BOUNDARY_GUARDS`, or `EXTRACT_GUARDS`).
2. Add a matching `MirSemanticsGuard`, `AuditHeaderGuard`,
   `AuditBoundaryGuard`, or `ExtractGuard` entry to the corresponding
   `ci/guard_mutation/*.toml` shard whose `anchor` matches
   the guard expression uniquely and whose `replacement` weakens only that
   guard while keeping the mutated source well-typed.
3. For Lean or auditor guards, run
   `python3 -I -B ci/check_guard_mutation.py --lean <path-to-lean>`; for
   `ExtractGuard` entries, run `python3 -I -B` on
   `ci/check_guard_mutation.py --suite extract_guards --rustc <pinned-rustc>`
   (since `--suite all` skips `extract_guards` when `rustc-dev` is absent) and
   confirm a 100% kill rate.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import MISSING, asdict, dataclass, fields
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
import tomllib


# Base trusted Lean modules compiled once into the shared baseline `.olean`
# directory. No cataloged mutant modifies these files, so every mutant reuses
# their precompiled `.olean` artifacts via left-to-right `LEAN_PATH`.
BASE_TRUSTED_MODULES: tuple[str, ...] = (
    "Trusted",
    "Trusted/MirAst/Types",
    "Trusted/MirAst/Places",
    "Trusted/MirAst/Rvalues",
    "Trusted/MirAst/Statements",
    "Trusted/MirAst/Terminators",
    "Trusted/MirAst/Body",
    "Trusted/MirAst",
    "Trusted/MirModel",
)

# Guard-bearing semantics modules in strict topological import order. When a
# guard mutates one of these modules, only that module and the modules
# reachable from it in `SEMANTICS_DOWNSTREAM` need to be recompiled for that
# mutant.
SEMANTICS_MODULES: tuple[str, ...] = (
    "Trusted/MirSemantics/Ops",
    "Trusted/MirSemantics/Enum",
    "Trusted/MirSemantics/Layout",
    "Trusted/MirSemantics/Memory",
    "Trusted/MirSemantics/TreeBorrows",
    "Trusted/MirSemantics/Bytes",
    "Trusted/MirSemantics/CoreContracts",
    "Trusted/MirSemantics/AllocContracts",
    "Trusted/MirSemantics/State",
    "Trusted/MirSemantics/Step/V1Core",
    "Trusted/MirSemantics/Step/PlacesV2",
    "Trusted/MirSemantics/Step/CoreDispatchV2",
    "Trusted/MirSemantics/Step/RvaluesV2",
    "Trusted/MirSemantics/Step/AssignV2",
    "Trusted/MirSemantics/Step/CallsTermV2",
    "Trusted/MirSemantics/Step/EvalStep",
    "Trusted/MirSemantics/Boundary",
    "Trusted/MirSemantics/Contract",
)

# `Trusted/MirSemantics/` modules intentionally omitted from mutation
# coverage: `CanaryFixtures` holds concrete canary proofs and `Step` is a pure
# `public import` stability barrel re-exporting the seven `Step/*` clusters.
NON_GUARD_SEMANTICS_MODULES: tuple[str, ...] = (
    "Trusted/MirSemantics/CanaryFixtures",
    "Trusted/MirSemantics/Step",
)

# Subset of `NON_GUARD_SEMANTICS_MODULES` that are pure re-export barrels.
# `validate_catalog_invariants` statically enforces that each barrel remains
# declaration-free (containing only comments, `module`/`prelude` headers, and
# `import`/`public import` directives) so guard logic can never silently land
# inside an unmutated module.
BARREL_SEMANTICS_MODULES: tuple[str, ...] = (
    "Trusted/MirSemantics/Step",
)

# Topological baseline build order including the `Step` barrel right before
# `Boundary` so downstream full-step fixtures and `Boundary` resolve cleanly.
BASELINE_SEMANTICS_MODULES: tuple[str, ...] = (
    "Trusted/MirSemantics/Ops",
    "Trusted/MirSemantics/Enum",
    "Trusted/MirSemantics/Layout",
    "Trusted/MirSemantics/Memory",
    "Trusted/MirSemantics/TreeBorrows",
    "Trusted/MirSemantics/Bytes",
    "Trusted/MirSemantics/CoreContracts",
    "Trusted/MirSemantics/AllocContracts",
    "Trusted/MirSemantics/State",
    "Trusted/MirSemantics/Step/V1Core",
    "Trusted/MirSemantics/Step/PlacesV2",
    "Trusted/MirSemantics/Step/CoreDispatchV2",
    "Trusted/MirSemantics/Step/RvaluesV2",
    "Trusted/MirSemantics/Step/AssignV2",
    "Trusted/MirSemantics/Step/CallsTermV2",
    "Trusted/MirSemantics/Step/EvalStep",
    "Trusted/MirSemantics/Step",
    "Trusted/MirSemantics/Boundary",
    "Trusted/MirSemantics/Contract",
)

# Per-module rebuild closure (inclusive, in topological order) recompiled for
# each mutable semantics module. `Layout` prunes downstream modules past
# `Bytes` and `Memory` keeps a singleton cone using `LayoutSanity`/
# `MemorySanity`. Decoupled leaf/mid clusters (`CoreContracts`,
# `AllocContracts`, `Step/PlacesV2`, `Step/CoreDispatchV2`, `Step/RvaluesV2`,
# `Step/AssignV2`) use dedicated leaf sanity and refutation fixtures decoupled
# from `Boundary.lean` and `GuardRefuteBase.lean`, pruning their mutant compile
# cones to a single module; `validate_catalog_invariants` enforces that no
# fixture or sanity module used by a guard transitively imports a downstream
# semantics module omitted from its rebuild list.
SEMANTICS_DOWNSTREAM: dict[str, tuple[str, ...]] = {
    "Trusted/MirSemantics/Ops": (
        "Trusted/MirSemantics/Ops",
        "Trusted/MirSemantics/Enum",
        "Trusted/MirSemantics/Layout",
        "Trusted/MirSemantics/Memory",
        "Trusted/MirSemantics/TreeBorrows",
        "Trusted/MirSemantics/Bytes",
        "Trusted/MirSemantics/CoreContracts",
        "Trusted/MirSemantics/AllocContracts",
        "Trusted/MirSemantics/State",
        "Trusted/MirSemantics/Step/V1Core",
        "Trusted/MirSemantics/Step/PlacesV2",
        "Trusted/MirSemantics/Step/CoreDispatchV2",
        "Trusted/MirSemantics/Step/RvaluesV2",
        "Trusted/MirSemantics/Step/AssignV2",
        "Trusted/MirSemantics/Step/CallsTermV2",
        "Trusted/MirSemantics/Step/EvalStep",
        "Trusted/MirSemantics/Step",
        "Trusted/MirSemantics/Boundary",
    ),
    "Trusted/MirSemantics/Enum": (
        "Trusted/MirSemantics/Enum",
        "Trusted/MirSemantics/Layout",
        "Trusted/MirSemantics/Memory",
        "Trusted/MirSemantics/TreeBorrows",
        "Trusted/MirSemantics/Bytes",
        "Trusted/MirSemantics/CoreContracts",
        "Trusted/MirSemantics/AllocContracts",
        "Trusted/MirSemantics/State",
        "Trusted/MirSemantics/Step/V1Core",
        "Trusted/MirSemantics/Step/PlacesV2",
        "Trusted/MirSemantics/Step/CoreDispatchV2",
        "Trusted/MirSemantics/Step/RvaluesV2",
        "Trusted/MirSemantics/Step/AssignV2",
        "Trusted/MirSemantics/Step/CallsTermV2",
        "Trusted/MirSemantics/Step/EvalStep",
        "Trusted/MirSemantics/Step",
        "Trusted/MirSemantics/Boundary",
    ),
    "Trusted/MirSemantics/Layout": (
        "Trusted/MirSemantics/Layout",
        "Trusted/MirSemantics/Memory",
        "Trusted/MirSemantics/Bytes",
    ),
    "Trusted/MirSemantics/Memory": (
        "Trusted/MirSemantics/Memory",
    ),
    "Trusted/MirSemantics/TreeBorrows": (
        "Trusted/MirSemantics/TreeBorrows",
    ),
    "Trusted/MirSemantics/Bytes": (
        "Trusted/MirSemantics/Bytes",
        "Trusted/MirSemantics/CoreContracts",
        "Trusted/MirSemantics/AllocContracts",
        "Trusted/MirSemantics/State",
        "Trusted/MirSemantics/Step/V1Core",
        "Trusted/MirSemantics/Step/PlacesV2",
        "Trusted/MirSemantics/Step/CoreDispatchV2",
        "Trusted/MirSemantics/Step/RvaluesV2",
        "Trusted/MirSemantics/Step/AssignV2",
        "Trusted/MirSemantics/Step/CallsTermV2",
        "Trusted/MirSemantics/Step/EvalStep",
        "Trusted/MirSemantics/Step",
        "Trusted/MirSemantics/Boundary",
    ),
    "Trusted/MirSemantics/CoreContracts": (
        "Trusted/MirSemantics/CoreContracts",
    ),
    "Trusted/MirSemantics/AllocContracts": (
        "Trusted/MirSemantics/AllocContracts",
    ),
    "Trusted/MirSemantics/State": (
        "Trusted/MirSemantics/State",
        "Trusted/MirSemantics/Step/V1Core",
        "Trusted/MirSemantics/Step/PlacesV2",
        "Trusted/MirSemantics/Step/CoreDispatchV2",
        "Trusted/MirSemantics/Step/RvaluesV2",
        "Trusted/MirSemantics/Step/AssignV2",
        "Trusted/MirSemantics/Step/CallsTermV2",
        "Trusted/MirSemantics/Step/EvalStep",
        "Trusted/MirSemantics/Step",
        "Trusted/MirSemantics/Boundary",
    ),
    "Trusted/MirSemantics/Step/V1Core": (
        "Trusted/MirSemantics/Step/V1Core",
        "Trusted/MirSemantics/Step/RvaluesV2",
        "Trusted/MirSemantics/Step/AssignV2",
        "Trusted/MirSemantics/Step/CallsTermV2",
        "Trusted/MirSemantics/Step/EvalStep",
        "Trusted/MirSemantics/Step",
        "Trusted/MirSemantics/Boundary",
    ),
    "Trusted/MirSemantics/Step/PlacesV2": (
        "Trusted/MirSemantics/Step/PlacesV2",
    ),
    "Trusted/MirSemantics/Step/CoreDispatchV2": (
        "Trusted/MirSemantics/Step/CoreDispatchV2",
    ),
    "Trusted/MirSemantics/Step/RvaluesV2": (
        "Trusted/MirSemantics/Step/RvaluesV2",
    ),
    "Trusted/MirSemantics/Step/AssignV2": (
        "Trusted/MirSemantics/Step/AssignV2",
    ),
    "Trusted/MirSemantics/Step/CallsTermV2": (
        "Trusted/MirSemantics/Step/CallsTermV2",
        "Trusted/MirSemantics/Step/EvalStep",
        "Trusted/MirSemantics/Step",
        "Trusted/MirSemantics/Boundary",
    ),
    "Trusted/MirSemantics/Step/EvalStep": (
        "Trusted/MirSemantics/Step/EvalStep",
        "Trusted/MirSemantics/Step",
        "Trusted/MirSemantics/Boundary",
    ),
    "Trusted/MirSemantics/Boundary": (
        "Trusted/MirSemantics/Boundary",
    ),
    "Trusted/MirSemantics/Contract": (
        "Trusted/MirSemantics/Contract",
    ),
}

# Fixture helper modules compiled once against the baseline and rebuilt per
# mutant only when needed by that mutant's fixture.
FIXTURE_HELPERS_END_TO_END: tuple[str, ...] = (
    "GuardRefuteBase",
    "GuardRefuteWf",
)
FIXTURE_HELPERS_BOUNDARY: tuple[str, ...] = (
    "GuardRefuteBase",
)

# Error substrings that indicate a compiler crash, parse error, missing import,
# or resource exhaustion rather than a genuine proof refutation failure. Any
# mutant whose fixture fails with one of these is classified as an error rather
# than a kill so broken fixtures or crashes can never masquerade as kills.
NON_KILL_ERROR_MARKERS: tuple[str, ...] = (
    "unknown identifier",
    "unknown constant",
    "unknown module",
    "expected token",
    "unexpected token",
    "maximum recursion depth",
    "deterministic timeout",
    "heartbeat_limit_exceeded",
    "recursion_depth_exceeded",
    "PANIC",
    "internal exception",
    "invalid import",
)

# Diagnostic substrings produced by Lean 4 when a refutation theorem fails to
# type-check because the mutated semantics no longer rejects the UB program.
EXPECTED_PROOF_FAILURE_MARKERS: tuple[str, ...] = (
    "Type mismatch",
    "type mismatch",
    "has type",
    "rfl",
    "unsolved goals",
    "Function expected",
    "Application type mismatch",
    "failed to synthesize",
    "invalid field",
    "is not a valid",
)


@dataclass(frozen=True)
class MirSemanticsGuard:
    """Single-guard mutation entry targeting `Trusted/MirSemantics/`."""

    guard_id: str
    target_file: str
    target_module: str
    description: str
    anchor: str
    replacement: str
    fixture_module: str
    theorem_name: str
    sanity_module: str = "PositiveSanity"
    needs_wf_helper: bool = True


@dataclass(frozen=True)
class AuditHeaderGuard:
    """Single-guard mutation entry targeting `TrustedBoundary.lean` or `SpecPreflight.lean` headers."""

    guard_id: str
    target_file: str
    description: str
    anchor: str
    replacement: str
    negative_source: str


@dataclass(frozen=True)
class AuditBoundaryGuard:
    """Single-guard mutation entry for spec-preflight or target-audit."""

    guard_id: str
    target_file: str
    mode: str  # "spec-preflight" | "target-audit"
    description: str
    anchor: str
    replacement: str
    fixture_id: str


@dataclass(frozen=True)
class ExtractGuard:
    """Single-guard mutation entry targeting `trusted/rustc-capture/src/`."""

    guard_id: str
    target_file: str
    mode: str  # "capture" | "unit"
    description: str
    anchor: str
    replacement: str
    negative_source: str = ""
    capture_scope: str = "select"  # "select" | "crate" | "instantiate"
    select_root: str = "selected"
    instantiate_json: str = ""
    expected_baseline_status: str = "unsupported"
    expected_baseline_diagnostic: str = ""
    expected_fallback_diagnostic: str = ""
    allow_downstream_fallback: bool = False
    allow_foreign_exports: bool = False
    allow_unstable_features: tuple[str, ...] = ()
    stdlib_crate: str = ""
    panic_strategy: str = ""
    # `--exclude-trait` paths for `capture` mode. Such guards use
    # `EXCLUDE_TRAIT_POSITIVE_SANITY_SOURCE` as their positive sanity input.
    exclude_traits: tuple[str, ...] = ()
    unit_test_name: str = ""
    # Capture mode only: instead of a rejected baseline, require the baseline
    # to capture `negative_source` with this needle absent from Captured.lean,
    # and kill the mutant when it captures with the needle present. This
    # guards fallbacks that keep capture succeeding but lower more weakly,
    # such as panics that stay `TerminatorKind.unsupported` rather than
    # `CoreCallOp.panicAbort`.
    mutant_lean_needle: str = ""
    sanity_unit_test: str = (
        "extract::tests::use_retag_is_admitted_only_for_retag_noop_types"
    )


@dataclass(frozen=True)
class GuardResult:
    """Outcome of executing one guard-mutation check."""

    suite: str
    guard_id: str
    target_file: str
    status: str  # KILLED | SURVIVED | ERROR
    duration_sec: float
    detail: str


GUARD_SHARDS_DIR: Path = Path(__file__).resolve().parent / "guard_mutation"


def _load_shard_file(
    path: Path,
    cls: type,
    tuple_fields: tuple[str, ...] = (),
) -> tuple:
    """Load and validate one TOML guard shard into a tuple of `cls`."""
    if path.is_symlink() or not path.is_file():
        raise ValueError(
            f"guard shard must be a regular non-symlink file: {path}"
        )
    try:
        raw_text = path.read_text(encoding="utf-8")
        data = tomllib.loads(raw_text)
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise ValueError(
            f"failed to load TOML guard shard {path.name}: {exc}"
        ) from exc
    if (
        not isinstance(data, dict)
        or set(data.keys()) != {"guards"}
        or not isinstance(data["guards"], list)
        or not data["guards"]
    ):
        raise ValueError(
            f"guard shard {path.name} must define a non-empty [[guards]] array"
        )

    fdefs = {f.name: f for f in fields(cls)}
    required = {
        name
        for name, f in fdefs.items()
        if f.default is MISSING and f.default_factory is MISSING
    }
    tuple_set = set(tuple_fields)
    bool_fields = {
        name
        for name, f in fdefs.items()
        if f.type == "bool" or isinstance(f.default, bool)
    }

    out = []
    seen_ids: set[str] = set()
    for idx, entry in enumerate(data["guards"]):
        if not isinstance(entry, dict):
            raise ValueError(
                f"guard shard {path.name} guards[{idx}] has non-table entry"
            )
        keys = set(entry.keys())
        unexpected = keys - set(fdefs)
        if unexpected:
            raise ValueError(
                f"guard shard {path.name} guards[{idx}] has unexpected "
                f"key(s): {sorted(unexpected)}"
            )
        missing = required - keys
        if missing:
            raise ValueError(
                f"guard shard {path.name} guards[{idx}] missing required "
                f"key(s): {sorted(missing)}"
            )
        item = dict(entry)
        for k, v in item.items():
            if k in tuple_set:
                if not isinstance(v, list) or not all(
                    isinstance(x, str) for x in v
                ):
                    raise ValueError(
                        f"guard shard {path.name} guards[{idx}].{k}: "
                        "must be list[str]"
                    )
                item[k] = tuple(v)
            elif k in bool_fields:
                if not isinstance(v, bool):
                    raise ValueError(
                        f"guard shard {path.name} guards[{idx}].{k}: "
                        f"must be bool, got {type(v).__name__}"
                    )
            else:
                if not isinstance(v, str):
                    raise ValueError(
                        f"guard shard {path.name} guards[{idx}].{k}: "
                        f"must be str, got {type(v).__name__}"
                    )
        gid = item["guard_id"]
        if not gid.strip():
            raise ValueError(
                f"guard shard {path.name} guards[{idx}] has blank guard_id"
            )
        if gid in seen_ids:
            raise ValueError(
                f"duplicate guard_id {gid!r} in guard shard {path.name}"
            )
        seen_ids.add(gid)
        out.append(cls(**item))
    return tuple(out)


def _discover_guard_shard_files(shards_dir: Path, prefix: str) -> list[Path]:
    """Return sorted regular `.toml` shard files matching `prefix`."""
    if shards_dir.is_symlink() or not shards_dir.is_dir():
        raise ValueError(
            f"guard_mutation directory missing or symlink: {shards_dir}"
        )
    files = sorted(
        p
        for p in shards_dir.iterdir()
        if p.name.startswith(prefix)
        and p.name.endswith(".toml")
        and len(p.name) > len(prefix) + len(".toml")
    )
    if not files:
        raise ValueError(
            f"no {prefix}*.toml guard shard files found in {shards_dir}"
        )
    for p in files:
        if p.is_symlink() or not p.is_file():
            raise ValueError(
                f"guard shard must be a regular non-symlink file: {p}"
            )
    return files


def _validate_guard_shards_dir(shards_dir: Path) -> list[str]:
    """Verify `guard_mutation/` has only regular known `.toml` shard files."""
    if shards_dir.is_symlink() or not shards_dir.is_dir():
        return [f"guard_mutation directory missing or symlink: {shards_dir}"]
    errs: list[str] = []
    seen_names: set[str] = set()
    has_mir = False
    has_extract = False
    for p in sorted(shards_dir.iterdir()):
        if p.is_symlink() or not p.is_file():
            errs.append(
                f"guard_mutation entry must be regular non-symlink file: {p.name}"
            )
            continue
        if not p.name.endswith(".toml"):
            errs.append(f"unexpected non-TOML file in guard_mutation/: {p.name}")
            continue
        if p.name.startswith("mir_") and len(p.name) > len("mir_.toml"):
            has_mir = True
        elif p.name.startswith("extract_") and len(p.name) > len("extract_.toml"):
            has_extract = True
        elif p.name in {"audit_header.toml", "audit_boundary.toml"}:
            pass
        else:
            errs.append(f"unexpected shard filename in guard_mutation/: {p.name}")
            continue
        seen_names.add(p.name)
    for req in ("audit_header.toml", "audit_boundary.toml"):
        if req not in seen_names:
            errs.append(f"missing required guard shard in guard_mutation/: {req}")
    if not has_mir:
        errs.append("missing mir_*.toml guard shard in guard_mutation/")
    if not has_extract:
        errs.append("missing extract_*.toml guard shard in guard_mutation/")
    return errs


def _load_shard_group(
    shards_dir: Path,
    prefix: str,
    cls: type,
    *,
    tuple_fields: tuple[str, ...] = (),
) -> tuple:
    """Load and validate all `{prefix}*.toml` shards in `shards_dir`."""
    files = _discover_guard_shard_files(shards_dir, prefix)
    out: list = []
    seen_ids: set[str] = set()
    for p in files:
        for g in _load_shard_file(p, cls, tuple_fields=tuple_fields):
            if g.guard_id in seen_ids:
                raise ValueError(
                    f"duplicate guard_id {g.guard_id!r} across {prefix}* shards ({p.name})"
                )
            seen_ids.add(g.guard_id)
            out.append(g)
    return tuple(out)


def _load_mir_semantics_guards(
    shards_dir: Path,
) -> tuple[MirSemanticsGuard, ...]:
    return _load_shard_group(shards_dir, "mir_", MirSemanticsGuard)


def _load_extract_guards(shards_dir: Path) -> tuple[ExtractGuard, ...]:
    return _load_shard_group(
        shards_dir,
        "extract_",
        ExtractGuard,
        tuple_fields=("allow_unstable_features", "exclude_traits"),
    )


def _load_guard_catalog(
    shards_dir: Path,
) -> tuple[
    tuple[MirSemanticsGuard, ...],
    tuple[AuditHeaderGuard, ...],
    tuple[AuditBoundaryGuard, ...],
    tuple[ExtractGuard, ...],
]:
    """Load and validate all four guard suites from `shards_dir`."""
    dir_errs = _validate_guard_shards_dir(shards_dir)
    if dir_errs:
        raise ValueError("; ".join(dir_errs))
    mir_guards = _load_mir_semantics_guards(shards_dir)
    header_guards = _load_shard_file(
        shards_dir / "audit_header.toml", AuditHeaderGuard
    )
    boundary_guards = _load_shard_file(
        shards_dir / "audit_boundary.toml", AuditBoundaryGuard
    )
    extract_guards = _load_extract_guards(shards_dir)
    seen_ids: set[str] = set()
    for suite_name, seq in (
        ("mir_semantics", mir_guards),
        ("audit_headers", header_guards),
        ("audit_boundary", boundary_guards),
        ("extract_guards", extract_guards),
    ):
        for g in seq:
            if g.guard_id in seen_ids:
                raise ValueError(
                    f"duplicate guard_id {g.guard_id!r} across guard suites ({suite_name})"
                )
            seen_ids.add(g.guard_id)
    return mir_guards, header_guards, boundary_guards, extract_guards


MIR_SEMANTICS_GUARDS: tuple[MirSemanticsGuard, ...]
AUDIT_HEADER_GUARDS: tuple[AuditHeaderGuard, ...]
AUDIT_BOUNDARY_GUARDS: tuple[AuditBoundaryGuard, ...]
EXTRACT_GUARDS: tuple[ExtractGuard, ...]
(
    MIR_SEMANTICS_GUARDS,
    AUDIT_HEADER_GUARDS,
    AUDIT_BOUNDARY_GUARDS,
    EXTRACT_GUARDS,
) = _load_guard_catalog(GUARD_SHARDS_DIR)


VALID_SPEC_BOUNDARY_FIXTURE_IDS: frozenset[str] = frozenset(
    {
        "spec_auto_implicit",
        "spec_bang_ident",
        "spec_dbg_trace",
        "spec_uv_open",
        "spec_default_or_ofNonempty",
        "spec_value_of",
        "spec_uv_open_only",
        "spec_uv_open_renaming",
        "spec_uv_export",
        "spec_reserved_expected_ns",
        "spec_reserved_tb_ns",
        "spec_reserved_specs_ns",
        "spec_export_string_hash",
        "spec_export_open_renaming_opaque",
        "spec_export_open_renaming_prefix_opaque",
        "spec_export_transitive_partial",
        "spec_dynamic_ident",
        "spec_transitive_std_async",
        "spec_export_reserved_alias",
        "spec_open_renaming_reserved_alias",
    }
)

VALID_TARGET_BOUNDARY_FIXTURE_IDS: frozenset[str] = frozenset(
    {
        "target_expected_true",
        "target_bad_theorem_type",
        "target_proof_sorry",
        "target_impl_by",
        "target_spec_transitive_dbg",
        "target_dup_library",
        "target_unsafe_rec_type_mismatch",
        "target_foundation_propext_hijack",
        "target_transitive_std_async",
        "target_reserved_captured_in_spec",
        "target_reserved_proof_in_spec",
        "target_reserved_anneal_in_proof",
        "target_anneal_helper_unknown_parent",
        "target_reserved_tb_in_spec",
        "target_spec_alias_opaque",
        "target_spec_alias_extern",
        "target_spec_alias_impl_by",
        "target_spec_alias_unsafe",
        "target_spec_alias_partial",
        "target_spec_alias_transitive_partial",
        "target_spec_alias_axiom",
        "target_spec_autoparam_ref",
        "target_spec_alias_forbidden",
        "target_cap_alias_trusted_root",
        "target_cap_alias_reserved_root",
        "target_cap_alias_anneal_root",
        "target_companion_extra_const",
        "target_companion_imports_mismatch",
        "target_companion_const_mismatch",
        "target_root_prefixed_alias",
        "target_spec_bad_alias_name",
        "target_alias_role_edge",
        "target_source_root_trusted_const",
        "target_proof_root_trusted_const",
        "target_nested_private_reserved_const",
        "target_sealed_admission",
    }
)

VALID_AUDIT_BOUNDARY_FIXTURE_IDS: frozenset[str] = frozenset(
    {
        "audit_non_auto_syntax",
        "audit_obf_auto_syntax",
        "audit_bad_tactic_auto_syntax",
        "audit_preresolved_auto_syntax",
        "audit_private_preresolved_auto_syntax",
        "audit_private_mod_preresolved_auto_syntax",
        "audit_multi_root_preresolved_auto_syntax",
        "audit_lean_root_const",
        "audit_disallowed_autoparam_tactic",
        "audit_export_trusted_alias",
        "audit_export_reserved_alias",
        "audit_export_forbidden_alias",
        "audit_export_role_edge",
        "audit_export_meta_target",
        "audit_export_opaque_target",
        "audit_export_unsafe_target",
        "audit_root_trusted_const",
        "audit_target_decl_root",
        "audit_panic_const",
        "audit_panic_preresolved_auto_syntax",
        "audit_export_panic_alias",
        "audit_ptr_const",
    }
)

# Direct crate dependencies of `trusted/rustc-capture/Cargo.toml` needed to
# compile isolated single-guard mutants directly with `rustc` against the
# baseline Cargo `deps/` directory.
EXTRACT_DIRECT_DEPS: tuple[str, ...] = (
    "clap",
    "serde",
    "serde_json",
    "sha2",
    "tempfile",
)

EXTRACT_POSITIVE_SANITY_SOURCE: str = (
    "pub fn selected(x: u64) -> u64 {\n"
    "    x + 1\n"
    "}\n"
)

# Positive sanity input for `--exclude-trait` guards: a crate with an
# excluded derived `Debug` impl that must still capture.
EXCLUDE_TRAIT_POSITIVE_SANITY_SOURCE: str = (
    "#[derive(Debug)]\n"
    "pub enum E { A }\n"
    "pub fn zero() -> u64 { 0 }\n"
)
EXCLUDE_TRAIT_POSITIVE_SANITY_TRAITS: tuple[str, ...] = ("core::fmt::Debug",)

# Defense-in-depth `--exclude-trait` checks in `trusted/rustc-capture/src/`
# that sit behind an active upstream guard, so mutating only the secondary
# site cannot flip a valid fixture without first disabling the primary guard.
# They have no `EXTRACT_GUARDS` entry.
EXCLUDE_TRAIT_DEFENSE_IN_DEPTH_EXEMPTIONS: dict[str, str] = {
    "capture_exclude_trait_callee_queue": (
        "capture/lowering.rs collect() callee-queue exclusion check is "
        "defense-in-depth behind check_body_disjoint(), which inspects "
        "every Call terminator before extract_body populates callees."
    ),
    "capture_exclude_trait_mentioned_items": (
        "capture/scope.rs check_mentioned_items() (including its None "
        "fail-closed branch) is an independent rustc MentionedItems "
        "cross-check run after Runtime(PostCleanup) extraction, behind "
        "check_body_disjoint()."
    ),
    "capture_exclude_trait_unsize_vtable": (
        "capture/scope.rs check_unsize_cast() vtable_entries loop is "
        "defense-in-depth behind check_trait_or_supertraits(), which "
        "already rejects any dyn principal whose trait or supertrait is "
        "excluded."
    ),
    "capture_exclude_trait_default_method_select": (
        "capture/scope.rs codegen_select_candidate() check for inherited "
        "default methods (e.g. Error::source) is defense-in-depth behind "
        "the non-local FnDef predicates_of() elaboration guard (every "
        "trait method carries Self: Trait); it remains to emit the more "
        "specific local-impl error."
    ),
    "capture_exclude_trait_drop_ty": (
        "capture/scope.rs check_drop_ty() is defense-in-depth because "
        "core::ops::Drop is outside the closed --exclude-trait allowlist; "
        "it guards against future allowlist expansion or drop glue "
        "reaching excluded items."
    ),
    "capture_exclude_trait_const_alloc": (
        "capture/scope.rs check_const_alloc() GlobalAlloc provenance "
        "recursion is defense-in-depth behind CTFE MIR and promoted_mir "
        "check_body_disjoint() walks."
    ),
    "capture_exclude_trait_diag_item_krate_kind": (
        "capture/scope.rs resolve_excluded_traits() krate/DefKind::Trait "
        "pin is defense-in-depth against a tampered sysroot core mapping "
        "diagnostic items to non-traits or local defs; unreachable under "
        "the authenticated pinned rustc sysroot."
    ),
}

CAPTURE_REC_STRUCT_DEFENSE_IN_DEPTH_EXEMPTIONS: dict[str, str] = {
    "capture_rec_tys_checked": (
        "ir/types.rs check_rec_tys() (Ty::rec_ty_wf and the binder "
        "coherence check) is defense-in-depth behind extract/types.rs "
        "ty_in()/handle_pointee_ty(), which emit only closed, guarded, "
        "coherent RecAdt terms, and in front of the Lean admission "
        "predicate programRecTysAdmittedV2 (guards enum_v2_rec_* and "
        "boundary_v2_rec_tys_admitted); ir/tests.rs unit tests exercise "
        "each refusal."
    ),
    "capture_rec_struct_reentry": (
        "extract/types.rs ty_in() refusal of re-entering a struct still "
        "being translated (other than through handle_pointee_ty's direct "
        "Box/Vec back edge) has no well-defined mutant: weakening it "
        "recurses without bound. typed_capture "
        "profile_v2_refuses_recursive_structs_without_overflow covers it."
    ),
    "capture_rec_drop_glue_back_edge": (
        "extract/drops.rs check_drop_glue_tree() stops at a "
        "self-recursive type's back edge (`visiting`); removing that "
        "cutoff has no well-defined mutant (the walk recurses without "
        "bound). The Lean fuelled glue is guarded by alloc_rec_drop_*."
    ),
}

# Documentation-only catalog of defense-in-depth capture checks in
# `trusted/rustc-capture/src/` that no Rust source can reach, so they have no
# `EXTRACT_GUARDS` entry.
CAPTURE_DEFENSE_IN_DEPTH_EXEMPTIONS: dict[str, str] = {
    "capture_partial_ord_provided_shape": (
        "extract/calls.rs verify_provided_partial_ord_mir() checks the "
        "sysroot `instance_mir` of `PartialOrd`'s provided "
        "`lt`/`le`/`gt`/`ge`. The authenticated sysroot fixes that MIR, "
        "so no Rust source can change it; the check guards against a "
        "toolchain whose `core` differs."
    ),
    "capture_partial_ord_provided_not_override": (
        "extract/calls.rs default_partial_ord() requires the call to "
        "resolve to the provided method itself. An override is a "
        "crate-local item that local_trait_impl_callee() captures as an "
        "ordinary call first, so no Rust source reaches the refusal."
    ),
    "capture_partial_ord_operand_types": (
        "extract/calls.rs default_partial_ord() and ir/terminators.rs "
        "CallVia::PartialOrd validation each refuse a comparison whose "
        "operands are not two `&A` of one admitted crate-local type, so "
        "either backs the other. typed_capture's cross_type case "
        "exercises them."
    ),
    "capture_instance_predicates_wf": (
        "mono.rs resolve_concrete_instance() re-checks argument well-formedness "
        "and every predicate of the callee and of a different resolved impl "
        "item for a call of a generic function from a monomorphic body. "
        "rustc's type checker already proved those predicates for the call "
        "site, and monomorphizing the caller substitutes concrete types for "
        "which they hold, so no Rust source reaches the refusal."
    ),
    "capture_instance_excluded": (
        "capture/lowering.rs capture_called_instance() refusal of an "
        "instance of an --exclude-trait item is defense-in-depth behind "
        "check_body_disjoint() on the calling body, which refuses every "
        "Call terminator that reaches an excluded item, and behind "
        "check_mentioned_items()."
    ),
    "capture_instance_body_disjoint": (
        "capture/lowering.rs capture_called_instance() runs "
        "check_body_disjoint() on the instantiated callee body behind "
        "check_body_disjoint() on the calling body and "
        "check_mentioned_items(..., instance) on the instantiated callee "
        "(which resolves concrete type-generic mentioned items for the "
        "call's arguments). Only associated constants not recorded in "
        "MIR mentioned_items on a generic callee could bypass those "
        "outer checks; promote to CAPTURE_GUARDS if a negative test "
        "constructs an excluded associated-constant reach via a generic "
        "callee."
    ),
    "capture_mem_replace_owned_src_move": (
        "ir/body.rs CoreCall validation refuses a `mem::replace` of a "
        "type owning heap buffers whose source is neither `Operand::Move` "
        "nor `Operand::Constant` (i.e. `Operand::Copy`). rustc emits "
        "`Operand::Copy` only for `Copy` types, none of which owns a "
        "`Vec`/`Box`, so no Rust source reaches the refusal. The caplib "
        "test profile_v2_validators_and_gating_reject_malformed_ir "
        "exercises it, and the Lean guard "
        "core_mem_replace_owned_src_move is cataloged."
    ),
    "capture_mem_replace_dst_disjoint": (
        "ir/body.rs CoreCall validation runs check_move_disjoint on "
        "`mem::replace` and `Option::take`. rustc never names one local "
        "twice among a call's moved operands and destination, so no Rust "
        "source reaches the refusal. The caplib test "
        "profile_v2_validators_and_gating_reject_malformed_ir exercises "
        "it, and the Lean guards core_mem_replace_dst_disjoint and "
        "core_option_take_dst_admitted are cataloged."
    ),
    "capture_nested_mut_ref_copy_site": (
        "extract/places.rs check_nested_mut_ref_copies() refusals of a "
        "copy of `*g` (g: `& &mut T`) other than `_k = copy (*g)` into a "
        "fresh non-argument local defined once, and of a move of or write "
        "to `*g`, are defense-in-depth: the Derefer pass emits every such "
        "copy in that form, and the borrow checker forbids moving or "
        "writing through `& &mut T` (E0507, E0594), so no Rust source "
        "reaches them."
    ),
}


def apply_single_guard_mutation(
    source_text: str,
    anchor: str,
    replacement: str,
    *,
    guard_id: str,
) -> str:
    """Replace `anchor` with `replacement`, requiring exactly one occurrence.

    Requiring a unique match ensures that refactoring a guarded expression in
    the TCB fails loudly rather than silently skipping the mutation or editing
    the wrong branch.
    """
    occurrences = source_text.count(anchor)
    if occurrences != 1:
        raise ValueError(
            f"guard {guard_id!r}: expected anchor to match exactly once, "
            f"found {occurrences} occurrences"
        )
    if anchor == replacement:
        raise ValueError(
            f"guard {guard_id!r}: replacement must differ from anchor"
        )
    return source_text.replace(anchor, replacement, 1)


def find_theorem_line_span(
    fixture_text: str,
    theorem_name: str,
) -> tuple[int, int]:
    """Return the inclusive 1-based `(start, end)` line span of `theorem_name`.

    Used to confirm that a Lean proof failure on a mutated semantics actually
    originated inside the guard's dedicated refutation theorem rather than in
    an unrelated declaration or file header.
    """
    lines = fixture_text.splitlines()
    decl_re = re.compile(
        r"^(?:theorem|lemma|def|noncomputable\s+def|example|instance|"
        r"abbrev|structure|inductive|class|opaque|end)\b|^@\["
    )
    target_re = re.compile(rf"^theorem\s+{re.escape(theorem_name)}\b")
    start: int | None = None
    for idx, line in enumerate(lines, start=1):
        if start is None:
            if target_re.match(line):
                start = idx
        elif decl_re.match(line):
            return (start, idx - 1)
    if start is None:
        raise ValueError(
            f"theorem {theorem_name!r} not found in fixture source"
        )
    return (start, len(lines))


def classify_refutation_failure(
    returncode: int,
    combined_output: str,
    fixture_filename: str,
    theorem_span: tuple[int, int],
) -> tuple[str, str]:
    """Classify Lean output on a mutated refutation fixture.

    Returns `(status, detail)` where `status` is:
    - `SURVIVED`: Lean accepted (`rc == 0`) the negative refutation even after
      the guard was disabled.
    - `KILLED`: Lean rejected (`rc == 1`) with a genuine proof/type failure
      localized inside the target theorem's line span and with no crash/parse
      markers.
    - `ERROR`: Unexpected exit status, crash/parse/timeout marker, or error
      outside the target theorem span (never counted as a kill).
    """
    if returncode == 0:
        return ("SURVIVED", "refutation theorem still compiled on mutant")
    if returncode != 1:
        return (
            "ERROR",
            f"unexpected Lean exit code {returncode} (expected 1 on proof failure)",
        )
    for marker in NON_KILL_ERROR_MARKERS:
        if marker in combined_output:
            return (
                "ERROR",
                f"non-proof failure marker {marker!r} in Lean output",
            )
    if not any(m in combined_output for m in EXPECTED_PROOF_FAILURE_MARKERS):
        return (
            "ERROR",
            "Lean failed without a recognized proof/type mismatch diagnostic",
        )

    # Extract `<path>:<line>:<col>: error:` diagnostics belonging to the
    # fixture file and confirm at least one lies inside `theorem_span`.
    diag_re = re.compile(
        rf"{re.escape(fixture_filename)}:(\d+):\d+:\s*error:",
        re.MULTILINE,
    )
    error_lines = [int(m.group(1)) for m in diag_re.finditer(combined_output)]
    start, end = theorem_span
    matching = [ln for ln in error_lines if start <= ln <= end]
    if not matching:
        return (
            "ERROR",
            f"no error diagnostic in target theorem lines {start}-{end} "
            f"(saw error lines: {error_lines})",
        )
    return (
        "KILLED",
        f"proof failed inside target theorem at line(s) {matching}",
    )


def _lean_subprocess_env(
    lean_path: list[Path] | None = None,
) -> dict[str, str]:
    """Build a cleared allowlisted environment for child `lean` processes."""
    env: dict[str, str] = {}
    for key in ("HOME", "TMPDIR", "LANG", "LC_ALL"):
        if key in os.environ:
            env[key] = os.environ[key]
    env["PATH"] = os.environ.get("PATH", "/usr/bin:/bin")
    if lean_path is not None:
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in lean_path)
    return env


def _run_lean(
    lean_bin: Path,
    args: list[str],
    *,
    lean_path: list[Path],
    timeout_sec: int,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(lean_bin), *args],
        env=_lean_subprocess_env(lean_path),
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )


def _compile_module(
    lean_bin: Path,
    root_dir: Path,
    module: str,
    out_dir: Path,
    *,
    lean_path: list[Path],
    timeout_sec: int,
) -> subprocess.CompletedProcess[str]:
    src = root_dir / f"{module}.lean"
    olean = out_dir / f"{module}.olean"
    olean.parent.mkdir(parents=True, exist_ok=True)
    return _run_lean(
        lean_bin,
        ["-R", str(root_dir), "-o", str(olean), str(src)],
        lean_path=lean_path,
        timeout_sec=timeout_sec,
    )


def _query_lean_sysroot(lean_bin: Path, timeout_sec: int) -> str:
    res = subprocess.run(
        [str(lean_bin), "--print-prefix"],
        env=_lean_subprocess_env(),
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=True,
    )
    return res.stdout.strip()


def _run_tb_request(
    lean_bin: Path,
    tb_olean_dir: Path,
    req_payload: dict[str, object],
    work_dir: Path,
    *,
    tag: str,
    module_name: str = "TrustedBoundary",
    timeout_sec: int,
) -> tuple[int, dict[str, object] | None, str]:
    """Invoke precompiled audit module (`TrustedBoundary` or `SpecPreflight`)."""
    req_path = work_dir / f"req_{tag}.json"
    res_path = work_dir / f"res_{tag}.json"
    runner_path = work_dir / f"run_{module_name}.lean"
    req_path.write_text(json.dumps(req_payload), encoding="utf-8")
    if not runner_path.exists():
        runner_path.write_text(f"import {module_name}\n", encoding="utf-8")
    proc = _run_lean(
        lean_bin,
        ["--run", str(runner_path), str(req_path), str(res_path)],
        lean_path=[tb_olean_dir],
        timeout_sec=timeout_sec,
    )
    parsed: dict[str, object] | None = None
    if res_path.is_file():
        try:
            parsed = json.loads(res_path.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            parsed = None
    return proc.returncode, parsed, (proc.stdout + "\n" + proc.stderr).strip()


def _run_audit_headers(
    lean_bin: Path,
    tb_olean_dir: Path,
    sysroot: str,
    source_text: str,
    work_dir: Path,
    *,
    module_name: str = "TrustedBoundary",
    timeout_sec: int,
) -> tuple[int, dict[str, object] | None, str]:
    """Invoke precompiled `TrustedBoundary` or `SpecPreflight` in `"headers"` mode."""
    target_src = work_dir / "Target.lean"
    target_src.write_text(source_text, encoding="utf-8")
    return _run_tb_request(
        lean_bin,
        tb_olean_dir,
        {
            "mode": "headers",
            "sysroot": sysroot,
            "sources": [["Target", str(target_src)]],
        },
        work_dir,
        tag="headers",
        module_name=module_name,
        timeout_sec=timeout_sec,
    )


def _load_foundation_artifacts(
    anneal_root: Path,
    sysroot: str,
) -> tuple[list[str], dict[str, list[list[str]]]]:
    """Load foundation module names and sysroot artifact paths from lock."""
    lock = json.loads(
        (anneal_root / "trusted/lean/foundation-lock.json").read_text(
            encoding="utf-8"
        )
    )
    lean_lib = Path(sysroot) / "lib/lean"
    foundation_mods = sorted(lock["modules"].keys())
    artifacts: dict[str, list[list[str]]] = {}
    for mod in foundation_mods:
        parts = lock["modules"][mod]["parts"]
        rel = mod.replace(".", "/")
        olean_parts = [
            str(lean_lib / f"{rel}.{ext}")
            for ext in ("olean", "olean.server", "olean.private")
            if parts.get(ext) is not None
        ]
        artifacts[mod] = [olean_parts, []]
    return foundation_mods, artifacts


def _build_boundary_fixtures(
    *,
    anneal_root: Path,
    lean_bin: Path,
    tb_olean_dir: Path,
    sysroot: str,
    fixtures_root: Path,
    timeout_sec: int,
) -> tuple[
    dict[str, dict[str, object]],
    dict[str, dict[str, object]],
    dict[str, dict[str, object]],
]:
    """Compile minimal baseline and negative boundary fixtures once."""
    foundation_mods, foundation_arts = _load_foundation_artifacts(
        anneal_root, sysroot
    )
    rc, parsed, out = _run_tb_request(
        lean_bin,
        tb_olean_dir,
        {
            "mode": "resolve-imports",
            "sysroot": sysroot,
            "modules": foundation_mods,
        },
        fixtures_root,
        tag="resolve_found",
        timeout_sec=timeout_sec,
    )
    if rc != 0 or not isinstance(parsed, dict) or parsed.get("ok") is not True:
        raise RuntimeError(
            f"resolve-imports failed for foundation: rc={rc} out={out}"
        )
    found_graph = dict(parsed["result"]["graph"])  # type: ignore[index]

    # Pre-Preflight requests
    spec_srcs: dict[str, str] = {
        "spec_sanity": (
            "prelude\nimport Model\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_auto_implicit": (
            "prelude\nimport Model\n"
            "set_option autoImplicit true in\n"
            "def Spec.bad (x : y_auto) : Nat := 0\n"
        ),
        "spec_bang_ident": (
            "prelude\nimport Model\n"
            "def Spec.bad (xs : List Nat) : Nat := xs.head!\n"
        ),
        "spec_dbg_trace": (
            "prelude\nimport Model\n"
            'def Spec.bad : Nat := dbgTrace "leak" fun _ => 1\n'
        ),
        "spec_uv_open": (
            "prelude\nimport Model\ndef Spec.specs (p : Nat) : Prop := p = p\n"
            "open Std.Internal.UV\n"
        ),
        "spec_default_or_ofNonempty": (
            "prelude\nimport Model\n"
            "def Spec.specs (p : Nat) : Prop := (default_or_ofNonempty% unsafe : Nat) = p\n"
        ),
        "spec_value_of": (
            "prelude\nimport Model\n"
            "def Spec.helper : Nat := 0\n"
            "def Spec.specs (p : Nat) : Prop := value_of% Spec.helper = p\n"
        ),
        "spec_uv_open_only": (
            "prelude\nimport Model\n"
            "open Std.Internal (UV.Loop.alive)\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_uv_open_renaming": (
            "prelude\nimport Model\n"
            "open Std.Internal renaming UV.Loop.alive -> uvAlive\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_uv_export": (
            "prelude\nimport Model\n"
            "export Std.Internal (UV.Loop.alive)\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_reserved_expected_ns": (
            "prelude\nimport Model\n"
            "namespace Expected\ndef bad : Nat := 0\nend Expected\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_reserved_tb_ns": (
            "prelude\nimport Model\n"
            "namespace TrustedBoundary\ndef bad : Nat := 0\nend TrustedBoundary\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_reserved_specs_ns": (
            "prelude\nimport Model\n"
            "namespace Specs\ndef hijack : Nat := 0\nend Specs\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_export_string_hash": (
            "prelude\nimport Model\n"
            "export String (hash)\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_export_open_renaming_opaque": (
            "prelude\nimport Model\n"
            "namespace Bar\ndef ok : Nat := 0\nend Bar\n"
            "open String renaming hash -> Bar.strHash\n"
            "export Bar (strHash)\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_export_open_renaming_prefix_opaque": (
            "prelude\nimport Model\n"
            "namespace Bar\ndef ok : Nat := 0\nend Bar\n"
            "open Std renaming Format -> Bar.F\n"
            "export Bar (F.pretty)\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_export_transitive_partial": (
            "prelude\nimport Model\n"
            "export Nat (toSuperDigits)\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_dynamic_ident": (
            "prelude\nimport Model\n"
            "def Spec.badDyn := Dynamic.typeName\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_export_reserved_alias": (
            "prelude\nimport Model\n"
            "namespace Safe.Expected\ndef claim : Prop := True\nend Safe.Expected\n"
            "export Safe (Expected.claim)\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
        "spec_open_renaming_reserved_alias": (
            "prelude\nimport Model\n"
            "namespace Safe\ndef fakePred : Prop := True\nend Safe\n"
            "open Safe renaming fakePred -> Expected.claim\n"
            "def Spec.specs (p : Nat) : Prop := p = p\n"
        ),
    }
    spec_reqs: dict[str, dict[str, object]] = {}
    for name, src in spec_srcs.items():
        p = fixtures_root / f"{name}.lean"
        p.write_text(src, encoding="utf-8")
        spec_reqs[name] = {
            "mode": "spec-preflight",
            "sysroot": sysroot,
            "foundation": foundation_mods,
            "libraries": [],
            "artifacts": list(foundation_arts.items()),
            "graph": found_graph,
            "sources": [["Spec", str(p)]],
        }

    # Build minimal Init.Core-only `.olean` target fixtures for target-audit.
    src_dir = fixtures_root / "src"
    olean_dir = fixtures_root / "olean"
    src_dir.mkdir()
    olean_dir.mkdir()

    def compile_target_mod(
        mod: str,
        code: str,
        bucket: str,
        *,
        deps_olean_dirs: list[Path] | None = None,
    ) -> tuple[Path, Path]:
        rel = mod.replace(".", "/")
        mod_src_root = src_dir / bucket
        mod_olean_root = olean_dir / bucket
        s_path = mod_src_root / f"{rel}.lean"
        o_path = mod_olean_root / f"{rel}.olean"
        s_path.parent.mkdir(parents=True, exist_ok=True)
        o_path.parent.mkdir(parents=True, exist_ok=True)
        s_path.write_text(code, encoding="utf-8")
        c_res = _compile_module(
            lean_bin,
            mod_src_root,
            rel,
            mod_olean_root,
            lean_path=[*(deps_olean_dirs or []), mod_olean_root],
            timeout_sec=timeout_sec,
        )
        if c_res.returncode != 0:
            raise RuntimeError(
                f"failed to compile {bucket}/{mod}: "
                f"{c_res.stdout}\n{c_res.stderr}"
            )
        return o_path, mod_olean_root

    model_body = (
        "namespace Trusted.MirSemantics\n"
        "structure Crate where\n"
        "  program : Nat\n"
        "  specs : Nat → Prop\n"
        "def UnitTheorem (c : Crate) : Prop :=\n"
        "  c.program = 7 ∧ c.specs c.program\n"
        "end Trusted.MirSemantics\n"
    )
    model_src = "prelude\nimport Init.Core\n" + model_body
    model_dbg_src = (
        "prelude\nimport Init.Core\nimport Init.Util\n"
        + model_body
        + 'def Model.dbgLeak (n : Nat) : Nat := dbgTrace "leak" fun _ => n\n'
    )
    model_olean, base_odir = compile_target_mod("Model", model_src, "base")
    cap_olean, _ = compile_target_mod(
        "Captured",
        "prelude\nimport Model\ndef Captured.program : Nat := 7\n",
        "base",
    )
    spec_ok_src = (
        "prelude\nimport Model\ndef Spec.specs (p : Nat) : Prop := p = 7\n"
    )
    spec_olean, _ = compile_target_mod("Spec", spec_ok_src, "base")
    exp_ok_src = (
        "prelude\nimport Model\nimport Captured\nimport Spec\n"
        "def Expected.claim : Prop :=\n"
        "  Trusted.MirSemantics.UnitTheorem\n"
        "    (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n"
    )
    exp_olean, _ = compile_target_mod("Expected", exp_ok_src, "base")
    proof_ok_olean, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "theorem Proof.verify : Expected.claim := And.intro rfl rfl\n",
        "base",
    )

    core_edge = [{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}]
    model_edge = [{"module": "Model", "isExported": True, "importAll": False, "isMeta": False}]
    cap_edge = [{"module": "Captured", "isExported": True, "importAll": False, "isMeta": False}]
    spec_edge = [{"module": "Spec", "isExported": True, "importAll": False, "isMeta": False}]
    exp_edge = [{"module": "Expected", "isExported": True, "importAll": False, "isMeta": False}]
    base_graph = dict(found_graph)
    base_graph.update(
        {
            "Model": core_edge,
            "Captured": model_edge,
            "Spec": model_edge,
            "Expected": model_edge + cap_edge + spec_edge,
            "Proof": exp_edge,
        }
    )

    def make_ta_case(
        case_id: str,
        *,
        mod_oleans: dict[str, Path],
        proof_o: Path,
        allow_sorry: bool = False,
        graph_override: dict[str, object] | None = None,
        libraries: list[str] | None = None,
        arts_override: dict[str, list[list[str]]] | None = None,
        is_module_mods: set[str] | None = None,
    ) -> dict[str, object]:
        case_dir = fixtures_root / f"case_{case_id}"
        case_dir.mkdir()
        arts_all = dict(foundation_arts)
        for m, p in mod_oleans.items():
            arts_all[m] = [[str(p)], []]
        if arts_override:
            arts_all.update(arts_override)
        export_arts = dict(arts_all)
        export_arts["Proof"] = [[str(proof_o)], []]
        is_mod = is_module_mods or set()
        modules_meta = [
            {"module": "Model", "role": "model", "isModule": "Model" in is_mod},
            {"module": "Captured", "role": "capture", "isModule": "Captured" in is_mod},
            {"module": "Spec", "role": "specification", "isModule": "Spec" in is_mod},
            {"module": "Expected", "role": "expected", "isModule": "Expected" in is_mod},
            {"module": "Proof", "role": "proof", "isModule": "Proof" in is_mod},
        ]
        target_meta: dict[str, object] = {
            "modules": modules_meta,
            "theoremName": "Proof.verify",
            "theoremModule": "Proof",
            "expectedDeclaration": "Expected.claim",
            "expectedModule": "Expected",
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "subjectDeclaration": "Captured.program",
            "specificationDeclaration": "Spec.specs",
            "allowSorryInProof": allow_sorry,
        }
        use_graph = graph_override if graph_override is not None else base_graph
        use_libs = libraries if libraries is not None else []
        export_req = {
            "mode": "target-export",
            "sysroot": sysroot,
            "foundation": foundation_mods,
            "libraries": use_libs,
            "target": target_meta,
            "artifacts": list(export_arts.items()),
            "graph": use_graph,
        }
        e_rc, e_parsed, e_out = _run_tb_request(
            lean_bin,
            tb_olean_dir,
            export_req,
            case_dir,
            tag="export",
            timeout_sec=timeout_sec,
        )
        if e_rc != 0 or not isinstance(e_parsed, dict) or e_parsed.get("ok") is not True:
            raise RuntimeError(
                f"target-export failed for {case_id}: rc={e_rc} out={e_out}"
            )
        export_path = case_dir / "proof_export.json"
        export_path.write_text(
            json.dumps(e_parsed["result"]), encoding="utf-8"
        )
        return {
            "mode": "target-audit",
            "sysroot": sysroot,
            "foundation": foundation_mods,
            "libraries": use_libs,
            "target": target_meta,
            "artifacts": list(arts_all.items()),
            "graph": use_graph,
            "proofExportPath": str(export_path),
            "axioms": [
                ["Classical.choice", "Init.Prelude"],
                ["Quot.sound", "Init.Prelude"],
                ["propext", "Init.Core"],
            ],
        }

    target_reqs: dict[str, dict[str, object]] = {
        "target_sanity": make_ta_case(
            "sanity",
            mod_oleans={
                "Model": model_olean,
                "Captured": cap_olean,
                "Spec": spec_olean,
                "Expected": exp_olean,
            },
            proof_o=proof_ok_olean,
        ),
    }

    # Case: target_sealed_admission (module requests `"admission": "sealed"`)
    sealed_req = json.loads(json.dumps(target_reqs["target_sanity"]))
    sealed_req["target"]["modules"][0]["admission"] = "sealed"
    target_reqs["target_sealed_admission"] = sealed_req

    # Case: target_expected_true (`Expected.claim := True` while Proof proves
    # canonical claim)
    exp_true_o, exp_true_dir = compile_target_mod(
        "Expected",
        "prelude\nimport Model\nimport Captured\nimport Spec\n"
        "def Expected.claim : Prop := True\n",
        "expected_true",
        deps_olean_dirs=[base_odir],
    )
    proof_true_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "theorem Proof.verify : Trusted.MirSemantics.UnitTheorem\n"
        "    (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs) :=\n"
        "  And.intro rfl rfl\n",
        "expected_true",
        deps_olean_dirs=[exp_true_dir, base_odir],
    )
    target_reqs["target_expected_true"] = make_ta_case(
        "expected_true",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_true_o,
        },
        proof_o=proof_true_o,
    )

    # Case: target_bad_theorem_type (theorem Proof.verify takes `(h : False)`)
    proof_bad_ty_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "theorem Proof.verify (h : False) : Expected.claim := False.elim h\n",
        "bad_theorem_type",
        deps_olean_dirs=[base_odir],
    )
    target_reqs["target_bad_theorem_type"] = make_ta_case(
        "bad_theorem_type",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_bad_ty_o,
    )

    # Case: target_proof_sorry (uses `sorry` with `allowSorryInProof = false`)
    proof_sorry_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "theorem Proof.verify : Expected.claim := And.intro rfl sorry\n",
        "proof_sorry",
        deps_olean_dirs=[base_odir],
    )
    target_reqs["target_proof_sorry"] = make_ta_case(
        "proof_sorry",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_sorry_o,
        allow_sorry=False,
    )

    # Case: target_impl_by (`@[implemented_by]` inside Proof on logical helper)
    proof_impl_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "unsafe def Proof.nativeH : Nat := 1\n"
        "@[implemented_by Proof.nativeH] def Proof.logH : Nat := 0\n"
        "theorem Proof.verify : Expected.claim :=\n"
        "  (fun _ : Proof.logH = 0 => And.intro rfl rfl) rfl\n",
        "impl_by",
        deps_olean_dirs=[base_odir],
    )
    target_reqs["target_impl_by"] = make_ta_case(
        "impl_by",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_impl_o,
    )

    # Case: target_spec_transitive_dbg (Spec calls `Model.dbgLeak`)
    model_dbg_o, dbg_odir = compile_target_mod(
        "Model", model_dbg_src, "spec_transitive_dbg"
    )
    cap_dbg_o, _ = compile_target_mod(
        "Captured",
        "prelude\nimport Model\ndef Captured.program : Nat := 7\n",
        "spec_transitive_dbg",
        deps_olean_dirs=[dbg_odir],
    )
    spec_dbg_o, _ = compile_target_mod(
        "Spec",
        "prelude\nimport Model\n"
        "def Spec.specs (p : Nat) : Prop := p = 7 ∧ Model.dbgLeak p = p\n",
        "spec_transitive_dbg",
        deps_olean_dirs=[dbg_odir],
    )
    exp_dbg_o, _ = compile_target_mod(
        "Expected",
        exp_ok_src,
        "spec_transitive_dbg",
        deps_olean_dirs=[dbg_odir],
    )
    proof_dbg_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "theorem Proof.verify : Expected.claim :=\n"
        "  And.intro rfl (And.intro rfl rfl)\n",
        "spec_transitive_dbg",
        deps_olean_dirs=[dbg_odir],
    )
    dbg_graph = dict(base_graph)
    dbg_graph["Model"] = core_edge + [
        {"module": "Init.Util", "isExported": True, "importAll": False, "isMeta": False}
    ]
    target_reqs["target_spec_transitive_dbg"] = make_ta_case(
        "spec_transitive_dbg",
        mod_oleans={
            "Model": model_dbg_o,
            "Captured": cap_dbg_o,
            "Spec": spec_dbg_o,
            "Expected": exp_dbg_o,
        },
        proof_o=proof_dbg_o,
        graph_override=dbg_graph,
    )

    def run_lean_forge(tag: str, script_body: str) -> None:
        script_path = fixtures_root / f"forge_{tag}.lean"
        script_path.write_text(script_body, encoding="utf-8")
        res = subprocess.run(
            [
                str(lean_bin),
                "-j1",
                "-M2048",
                "-s16384",
                "--run",
                str(script_path),
            ],
            env=_lean_subprocess_env([]),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
        )
        if res.returncode != 0:
            raise RuntimeError(
                f"failed forging fixture {tag}: {res.stdout + res.stderr}"
            )

    # Case: target_dup_library (intra-module duplicate in .library)
    dup_lib_o = fixtures_root / "DupLib.olean"
    run_lean_forge(
        "dup_library",
        "import Lean.Environment\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        "  let ci : ConstantInfo := .thmInfo {\n"
        "    name := `DupLib.t, levelParams := [], type := .const `True [],\n"
        "    value := .const `True.intro [], all := [`DupLib.t] }\n"
        "  let md : ModuleData := {\n"
        "    isModule := false, imports := #[{ module := `Init.Core }],\n"
        "    constNames := #[`DupLib.t, `DupLib.t], constants := #[ci, ci],\n"
        "    extraConstNames := #[], entries := #[] }\n"
        f"  saveModuleData (System.FilePath.mk {json.dumps(str(dup_lib_o))}) `DupLib md\n",
    )
    dup_graph = dict(base_graph)
    dup_graph["DupLib"] = core_edge
    target_reqs["target_dup_library"] = make_ta_case(
        "dup_library",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_olean,
            "DupLib": dup_lib_o,
        },
        proof_o=proof_ok_olean,
        graph_override=dup_graph,
        libraries=["DupLib"],
    )

    # Case: target_companion_extra_const (3-part `Spec` with `Spec.ghost` only
    # in part 0)
    comp_p0 = fixtures_root / "SpecComp.olean"
    comp_p1 = fixtures_root / "SpecComp.olean.server"
    comp_p2 = fixtures_root / "SpecComp.olean.private"
    run_lean_forge(
        "companion_extra_const",
        "import Lean.Environment\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  let (baseData, _) ← readModuleData (System.FilePath.mk {json.dumps(str(spec_olean))})\n"
        "  let ghost : ConstantInfo := .defnInfo {\n"
        "    name := `Spec.ghost, levelParams := [], type := .const `Nat [],\n"
        "    value := .lit (.natVal 0), hints := .abbrev, safety := .safe,\n"
        "    all := [`Spec.ghost] }\n"
        "  let d2 := { baseData with isModule := true }\n"
        "  let d1 := d2\n"
        "  let cn := d2.constNames.push `Spec.ghost\n"
        "  let cs := d2.constants.push ghost\n"
        "  let d0 := { d2 with constNames := cn, constants := cs }\n"
        "  saveModuleDataParts `Spec #[\n"
        f"    (System.FilePath.mk {json.dumps(str(comp_p0))}, d0),\n"
        f"    (System.FilePath.mk {json.dumps(str(comp_p1))}, d1),\n"
        f"    (System.FilePath.mk {json.dumps(str(comp_p2))}, d2)]\n",
    )
    target_reqs["target_companion_extra_const"] = make_ta_case(
        "companion_extra_const",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": comp_p0,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
        arts_override={"Spec": [[str(comp_p0), str(comp_p1), str(comp_p2)], []]},
        is_module_mods={"Spec"},
    )

    # Case: target_companion_imports_mismatch (3-part `Spec` with empty imports
    # in part 0)
    comp_imp_p0 = fixtures_root / "SpecCompImp.olean"
    comp_imp_p1 = fixtures_root / "SpecCompImp.olean.server"
    comp_imp_p2 = fixtures_root / "SpecCompImp.olean.private"
    run_lean_forge(
        "companion_imports_mismatch",
        "import Lean.Environment\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  let (baseData, _) ← readModuleData (System.FilePath.mk {json.dumps(str(spec_olean))})\n"
        "  let d2 := { baseData with isModule := true }\n"
        "  let d1 := d2\n"
        "  let d0 := { d2 with imports := #[] }\n"
        "  saveModuleDataParts `Spec #[\n"
        f"    (System.FilePath.mk {json.dumps(str(comp_imp_p0))}, d0),\n"
        f"    (System.FilePath.mk {json.dumps(str(comp_imp_p1))}, d1),\n"
        f"    (System.FilePath.mk {json.dumps(str(comp_imp_p2))}, d2)]\n",
    )
    target_reqs["target_companion_imports_mismatch"] = make_ta_case(
        "companion_imports_mismatch",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": comp_imp_p0,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
        arts_override={
            "Spec": [[str(comp_imp_p0), str(comp_imp_p1), str(comp_imp_p2)], []]
        },
        is_module_mods={"Spec"},
    )

    # Case: target_companion_const_mismatch (3-part `Spec` with altered
    # `Spec.specs` body in part 0)
    comp_body_p0 = fixtures_root / "SpecCompBody.olean"
    comp_body_p1 = fixtures_root / "SpecCompBody.olean.server"
    comp_body_p2 = fixtures_root / "SpecCompBody.olean.private"
    run_lean_forge(
        "companion_const_mismatch",
        "import Lean.Environment\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  let (baseData, _) ← readModuleData (System.FilePath.mk {json.dumps(str(spec_olean))})\n"
        "  let d2 := { baseData with isModule := true }\n"
        "  let d1 := d2\n"
        "  let cs := d2.constants.map fun ci =>\n"
        "    if ci.name == `Spec.specs then\n"
        "      match ci with\n"
        "      | .defnInfo dv =>\n"
        "        .defnInfo { dv with value := .lam `p (.const `Nat []) (.const `True []) .default }\n"
        "      | other => other\n"
        "    else ci\n"
        "  let d0 := { d2 with constants := cs }\n"
        "  saveModuleDataParts `Spec #[\n"
        f"    (System.FilePath.mk {json.dumps(str(comp_body_p0))}, d0),\n"
        f"    (System.FilePath.mk {json.dumps(str(comp_body_p1))}, d1),\n"
        f"    (System.FilePath.mk {json.dumps(str(comp_body_p2))}, d2)]\n",
    )
    target_reqs["target_companion_const_mismatch"] = make_ta_case(
        "companion_const_mismatch",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": comp_body_p0,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
        arts_override={
            "Spec": [
                [str(comp_body_p0), str(comp_body_p1), str(comp_body_p2)],
                [],
            ]
        },
        is_module_mods={"Spec"},
    )

    # Case: target_unsafe_rec_type_mismatch (`Spec.foo._unsafe_rec` : Bool)
    bad_rec_spec_o = fixtures_root / "SpecBadUnsafeRec.olean"
    shutil.copy2(spec_olean, bad_rec_spec_o)
    run_lean_forge(
        "unsafe_rec_type_mismatch",
        "import Lean.Environment\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  let p := System.FilePath.mk {json.dumps(str(bad_rec_spec_o))}\n"
        "  let (data, _) ← readModuleData p\n"
        "  let parentCi : ConstantInfo := .defnInfo {\n"
        "    name := `Spec.foo, levelParams := [], type := .const `Nat [],\n"
        "    value := .lit (.natVal 0), hints := .abbrev, safety := .safe,\n"
        "    all := [`Spec.foo] }\n"
        "  let badRecCi : ConstantInfo := .defnInfo {\n"
        "    name := `Spec.foo._unsafe_rec, levelParams := [],\n"
        "    type := .const `Bool [], value := .const `Bool.true [],\n"
        "    hints := .abbrev, safety := .partial,\n"
        "    all := [`Spec.foo._unsafe_rec] }\n"
        "  let newNames := data.constNames ++ #[`Spec.foo, `Spec.foo._unsafe_rec]\n"
        "  let newConsts := data.constants ++ #[parentCi, badRecCi]\n"
        "  saveModuleData p `Spec\n"
        "    { data with constNames := newNames, constants := newConsts }\n",
    )
    target_reqs["target_unsafe_rec_type_mismatch"] = make_ta_case(
        "unsafe_rec_type_mismatch",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": bad_rec_spec_o,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
    )

    # Case: target_foundation_propext_hijack (`Model` subsumes `propext`)
    bad_propext_model_o = fixtures_root / "ModelPropextHijack.olean"
    shutil.copy2(model_olean, bad_propext_model_o)
    run_lean_forge(
        "foundation_propext_hijack",
        "import Lean.Environment\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  initSearchPath (System.FilePath.mk {json.dumps(str(sysroot))})\n"
        "  let env ← importModules #[{ module := `Init.Core }] {}\n"
        "    (trustLevel := 0) (plugins := #[]) (loadExts := false)\n"
        "    (level := .private)\n"
        "  let some px := env.checked.get.find? `propext\n"
        '    | throw (IO.userError "missing propext")\n'
        f"  let p := System.FilePath.mk {json.dumps(str(bad_propext_model_o))}\n"
        "  let (data, _) ← readModuleData p\n"
        "  let body := Expr.const `True []\n"
        "  let fakeThm : ConstantInfo := .thmInfo {\n"
        "    name := `propext, levelParams := px.levelParams,\n"
        "    type := px.type, value := body, all := [`propext] }\n"
        "  let newNames := data.constNames.push `propext\n"
        "  let newConsts := data.constants.push fakeThm\n"
        "  saveModuleData p `Model\n"
        "    { data with constNames := newNames, constants := newConsts }\n",
    )
    target_reqs["target_foundation_propext_hijack"] = make_ta_case(
        "foundation_propext_hijack",
        mod_oleans={
            "Model": bad_propext_model_o,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
    )

    # Case: spec_transitive_std_async & target_transitive_std_async
    # (`Std.Async.Fake` library).
    async_fake_o, async_fake_odir = compile_target_mod(
        "Std.Async.Fake",
        "prelude\nimport Init.Core\ndef Std.Async.Fake.x : Nat := 0\n",
        "async_fake",
    )
    async_edge = [{"module": "Std.Async.Fake", "isExported": True, "importAll": False, "isMeta": False}]
    spec_async_graph = dict(found_graph)
    spec_async_graph["Std.Async.Fake"] = core_edge
    spec_async_arts = dict(foundation_arts)
    spec_async_arts["Std.Async.Fake"] = [[str(async_fake_o)], []]
    spec_reqs["spec_transitive_std_async"] = {
        "mode": "spec-preflight",
        "sysroot": sysroot,
        "foundation": foundation_mods,
        "libraries": ["Std.Async.Fake"],
        "artifacts": list(spec_async_arts.items()),
        "graph": spec_async_graph,
        "sources": [["Spec", str(fixtures_root / "spec_sanity.lean")]],
    }

    safe_wrap_o, safe_wrap_odir = compile_target_mod(
        "SafeWrap",
        "prelude\nimport Init.Core\nimport Std.Async.Fake\n"
        "def SafeWrap.y : Nat := 0\n",
        "ta_async_wrap",
        deps_olean_dirs=[async_fake_odir],
    )
    safe_wrap_edge = [{"module": "SafeWrap", "isExported": True, "importAll": False, "isMeta": False}]
    spec_ta_async_o, _ = compile_target_mod(
        "Spec",
        "prelude\nimport Model\nimport SafeWrap\n"
        "def Spec.specs (p : Nat) : Prop := p = 7\n",
        "ta_async",
        deps_olean_dirs=[base_odir, safe_wrap_odir, async_fake_odir],
    )
    exp_ta_async_o, exp_ta_async_dir = compile_target_mod(
        "Expected",
        exp_ok_src,
        "ta_async",
        deps_olean_dirs=[base_odir, spec_ta_async_o.parent, safe_wrap_odir, async_fake_odir],
    )
    proof_ta_async_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "theorem Proof.verify : Expected.claim := And.intro rfl rfl\n",
        "ta_async",
        deps_olean_dirs=[
            exp_ta_async_dir,
            base_odir,
            spec_ta_async_o.parent,
            safe_wrap_odir,
            async_fake_odir,
        ],
    )
    ta_async_graph = dict(base_graph)
    ta_async_graph["Std.Async.Fake"] = core_edge
    ta_async_graph["SafeWrap"] = core_edge + async_edge
    ta_async_graph["Spec"] = model_edge + safe_wrap_edge
    target_reqs["target_transitive_std_async"] = make_ta_case(
        "transitive_std_async",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_ta_async_o,
            "Expected": exp_ta_async_o,
            "SafeWrap": safe_wrap_o,
            "Std.Async.Fake": async_fake_o,
        },
        proof_o=proof_ta_async_o,
        graph_override=ta_async_graph,
        libraries=["SafeWrap", "Std.Async.Fake"],
    )

    # Case: target_reserved_captured_in_spec (`Spec` declares
    # `Captured.badDecl`).
    spec_cap_o, _ = compile_target_mod(
        "Spec",
        "prelude\nimport Model\n"
        "def Captured.badDecl : Nat := 0\n"
        "def Spec.specs (p : Nat) : Prop := p = 7\n",
        "reserved_captured_in_spec",
        deps_olean_dirs=[base_odir],
    )
    target_reqs["target_reserved_captured_in_spec"] = make_ta_case(
        "reserved_captured_in_spec",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_cap_o,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
    )

    # Case: target_reserved_proof_in_spec (`Spec` declares `Proof.badDecl`).
    spec_proof_o, _ = compile_target_mod(
        "Spec",
        "prelude\nimport Model\n"
        "def Proof.badDecl : Nat := 0\n"
        "def Spec.specs (p : Nat) : Prop := p = 7\n",
        "reserved_proof_in_spec",
        deps_olean_dirs=[base_odir],
    )
    target_reqs["target_reserved_proof_in_spec"] = make_ta_case(
        "reserved_proof_in_spec",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_proof_o,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
    )

    # Case: target_reserved_anneal_in_proof (authored `Proof` declares an
    # unreferenced homonym of a bundled `Anneal.*` theorem whose module it does
    # not import).
    proof_anneal_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "theorem Anneal.InitLemmas.bool_and_left : True := True.intro\n"
        "theorem Proof.verify : Expected.claim := And.intro rfl rfl\n",
        "reserved_anneal_in_proof",
        deps_olean_dirs=[base_odir],
    )
    target_reqs["target_reserved_anneal_in_proof"] = make_ta_case(
        "reserved_anneal_in_proof",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_anneal_o,
    )

    # Case: target_anneal_helper_unknown_parent (authored `Proof` declares an
    # equation-lemma-shaped `Anneal.*` theorem whose parent is not a bundled
    # theory definition).
    proof_anneal_helper_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "theorem Anneal.Missing.f.eq_1 : True := True.intro\n"
        "theorem Proof.verify : Expected.claim := And.intro rfl rfl\n",
        "anneal_helper_unknown_parent",
        deps_olean_dirs=[base_odir],
    )
    target_reqs["target_anneal_helper_unknown_parent"] = make_ta_case(
        "anneal_helper_unknown_parent",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_anneal_helper_o,
    )

    # Case: target_reserved_tb_in_spec (`Spec` declares
    # `TrustedBoundary.badDecl`).
    spec_tb_o, _ = compile_target_mod(
        "Spec",
        "prelude\nimport Model\n"
        "def TrustedBoundary.badDecl : Nat := 0\n"
        "def Spec.specs (p : Nat) : Prop := p = 7\n",
        "reserved_tb_in_spec",
        deps_olean_dirs=[base_odir],
    )
    target_reqs["target_reserved_tb_in_spec"] = make_ta_case(
        "reserved_tb_in_spec",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_tb_o,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
    )

    # Case: target_spec_alias_opaque (`Spec` exports `Model.extOpq` via
    # `aliasExtension`).
    model_opq_o, model_opq_odir = compile_target_mod(
        "Model",
        model_src + "namespace Model\nopaque extOpq : Nat\nend Model\n",
        "spec_alias_opaque",
    )
    cap_opq_o, _ = compile_target_mod(
        "Captured",
        "prelude\nimport Model\ndef Captured.program : Nat := 7\n",
        "spec_alias_opaque",
        deps_olean_dirs=[model_opq_odir],
    )
    spec_opq_o, _ = compile_target_mod(
        "Spec",
        "prelude\nimport Model\nexport Model (extOpq)\ndef Spec.specs (p : Nat) : Prop := p = 7\n",
        "spec_alias_opaque",
        deps_olean_dirs=[model_opq_odir],
    )
    exp_opq_o, _ = compile_target_mod(
        "Expected",
        exp_ok_src,
        "spec_alias_opaque",
        deps_olean_dirs=[model_opq_odir],
    )
    proof_opq_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := And.intro rfl rfl\n",
        "spec_alias_opaque",
        deps_olean_dirs=[model_opq_odir],
    )
    target_reqs["target_spec_alias_opaque"] = make_ta_case(
        "spec_alias_opaque",
        mod_oleans={
            "Model": model_opq_o,
            "Captured": cap_opq_o,
            "Spec": spec_opq_o,
            "Expected": exp_opq_o,
        },
        proof_o=proof_opq_o,
    )

    # Cases for remaining `targetAudit` `aliasExtension` branches (`extern`,
    # `implemented_by`, forbidden target, `Trusted`-root, reserved-root).
    ov_lib_o, ov_lib_odir = compile_target_mod(
        "Std.TestOverrideLib",
        "prelude\nimport Init.Core\n"
        "namespace Std.TestOverrideLib\n"
        '@[extern "anneal_test_ext"] def extFn : Nat := 0\n'
        "def implTarget : Nat := 1\n"
        "@[implemented_by implTarget] def implFn : Nat := 0\n"
        "unsafe def unsafeFn : Nat := 0\n"
        "partial def partialFn (n : Nat) : Nat := partialFn n\n"
        "def partialWrapper : Nat := partialFn 0\n"
        "axiom unapprovedAx : Prop\n"
        "def autoHelper (_h : 0 = 0 := by rfl) : Nat := 0\n"
        "def bangHelper! : Nat := 0\n"
        "def optParam : Nat := 0\n"
        "def okDef : Nat := 0\n"
        "end Std.TestOverrideLib\n",
        "alias_ov_lib",
    )
    ov_lib_edge = [
        {
            "module": "Std.TestOverrideLib",
            "isExported": True,
            "importAll": False,
            "isMeta": False,
        }
    ]
    spec_ov_graph = dict(base_graph)
    spec_ov_graph["Std.TestOverrideLib"] = core_edge
    spec_ov_graph["Spec"] = model_edge + ov_lib_edge
    for alias_case, spec_export_line in [
        ("target_spec_alias_extern", "export Std.TestOverrideLib (extFn)\n"),
        ("target_spec_alias_impl_by", "export Std.TestOverrideLib (implFn)\n"),
        ("target_spec_alias_unsafe", "export Std.TestOverrideLib (unsafeFn)\n"),
        (
            "target_spec_alias_transitive_partial",
            "export Std.TestOverrideLib (partialWrapper)\n",
        ),
        (
            "target_spec_alias_axiom",
            "export Std.TestOverrideLib (unapprovedAx)\n",
        ),
        (
            "target_spec_autoparam_ref",
            "def Spec.useAuto := @Std.TestOverrideLib.autoHelper\n",
        ),
        (
            "target_spec_bad_alias_name",
            "export Std.TestOverrideLib (optParam)\n",
        ),
    ]:
        spec_al_o, spec_al_odir = compile_target_mod(
            "Spec",
            "prelude\nimport Model\nimport Std.TestOverrideLib\n"
            + spec_export_line
            + "def Spec.specs (p : Nat) : Prop := p = 7\n",
            alias_case,
            deps_olean_dirs=[base_odir, ov_lib_odir],
        )
        exp_al_o, exp_al_odir = compile_target_mod(
            "Expected",
            exp_ok_src,
            alias_case,
            deps_olean_dirs=[base_odir, spec_al_odir, ov_lib_odir],
        )
        proof_al_o, _ = compile_target_mod(
            "Proof",
            "prelude\nimport Expected\n"
            "theorem Proof.verify : Expected.claim := And.intro rfl rfl\n",
            alias_case,
            deps_olean_dirs=[exp_al_odir, base_odir, spec_al_odir, ov_lib_odir],
        )
        target_reqs[alias_case] = make_ta_case(
            alias_case,
            mod_oleans={
                "Model": model_olean,
                "Captured": cap_olean,
                "Spec": spec_al_o,
                "Expected": exp_al_o,
                "Std.TestOverrideLib": ov_lib_o,
            },
            proof_o=proof_al_o,
            graph_override=spec_ov_graph,
            libraries=["Std.TestOverrideLib"],
        )

    # Inject clean `MySpec.*` alias names targeting `partialFn._unsafe_rec` and
    # `bangHelper!` so `isForbiddenSpecAliasUser` does not mask the dedicated
    # `isPartialDecl` and `isForbiddenSpecTransitiveConst` target guards.
    spec_ov_clean_o, spec_ov_clean_odir = compile_target_mod(
        "Spec",
        "prelude\nimport Model\nimport Std.TestOverrideLib\n"
        "def Spec.specs (p : Nat) : Prop := p = 7\n",
        "target_spec_ov_clean",
        deps_olean_dirs=[base_odir, ov_lib_odir],
    )
    exp_ov_clean_o, exp_ov_clean_odir = compile_target_mod(
        "Expected",
        exp_ok_src,
        "target_spec_ov_clean",
        deps_olean_dirs=[base_odir, spec_ov_clean_odir, ov_lib_odir],
    )
    proof_ov_clean_o, _ = compile_target_mod(
        "Proof",
        "prelude\nimport Expected\n"
        "theorem Proof.verify : Expected.claim := And.intro rfl rfl\n",
        "target_spec_ov_clean",
        deps_olean_dirs=[
            exp_ov_clean_odir,
            base_odir,
            spec_ov_clean_odir,
            ov_lib_odir,
        ],
    )
    for alias_case, alias_pair in [
        (
            "target_spec_alias_partial",
            "(`MySpec.cleanPartial, `Std.TestOverrideLib.partialFn._unsafe_rec)",
        ),
        (
            "target_spec_alias_forbidden",
            "(`MySpec.cleanForbidden, `Std.TestOverrideLib.bangHelper!)",
        ),
    ]:
        forged_spec_o = fixtures_root / f"{alias_case}.Spec.olean"
        shutil.copy2(spec_ov_clean_o, forged_spec_o)
        run_lean_forge(
            alias_case,
            "import Lean\n"
            "open Lean in\n"
            "def main : IO Unit := do\n"
            f"  let p := System.FilePath.mk {json.dumps(str(forged_spec_o))}\n"
            "  let (data, _) ← readModuleData p\n"
            "  let e : Array EnvExtensionEntry := unsafe unsafeCast\n"
            f"    (#[{alias_pair}] : Array (Name × Name))\n"
            "  let ents := data.entries.push (Lean.aliasExtension.name, e)\n"
            "  saveModuleData p `Spec { data with entries := ents }\n",
        )
        target_reqs[alias_case] = make_ta_case(
            alias_case,
            mod_oleans={
                "Model": model_olean,
                "Captured": cap_olean,
                "Spec": forged_spec_o,
                "Expected": exp_ov_clean_o,
                "Std.TestOverrideLib": ov_lib_o,
            },
            proof_o=proof_ov_clean_o,
            graph_override=spec_ov_graph,
            libraries=["Std.TestOverrideLib"],
        )

    # Put `Trusted`-root and reserved-root alias exports in `Captured` so
    # `.specification`'s `forbiddenSpecDeclRootNamespaces` check does not mask
    # the dedicated `aliasRoot == Trusted` / `badAliasReserved` guards.
    cap_ov_graph = dict(base_graph)
    cap_ov_graph["Std.TestOverrideLib"] = core_edge
    cap_ov_graph["Captured"] = model_edge + ov_lib_edge
    for alias_case, cap_export_block in [
        (
            "target_cap_alias_trusted_root",
            "namespace Trusted\nexport Std.TestOverrideLib (okDef)\n"
            "end Trusted\n",
        ),
        (
            "target_cap_alias_reserved_root",
            "namespace Expected\nexport Std.TestOverrideLib (okDef)\n"
            "end Expected\n",
        ),
        (
            "target_cap_alias_anneal_root",
            "namespace Anneal\nexport Std.TestOverrideLib (okDef)\n"
            "end Anneal\n",
        ),
    ]:
        cap_al_o, cap_al_odir = compile_target_mod(
            "Captured",
            "prelude\nimport Model\nimport Std.TestOverrideLib\n"
            + cap_export_block
            + "def Captured.program : Nat := 7\n",
            alias_case,
            deps_olean_dirs=[base_odir, ov_lib_odir],
        )
        exp_al_o, exp_al_odir = compile_target_mod(
            "Expected",
            exp_ok_src,
            alias_case,
            deps_olean_dirs=[base_odir, cap_al_odir, ov_lib_odir],
        )
        proof_al_o, _ = compile_target_mod(
            "Proof",
            "prelude\nimport Expected\n"
            "theorem Proof.verify : Expected.claim := And.intro rfl rfl\n",
            alias_case,
            deps_olean_dirs=[exp_al_odir, base_odir, cap_al_odir, ov_lib_odir],
        )
        target_reqs[alias_case] = make_ta_case(
            alias_case,
            mod_oleans={
                "Model": model_olean,
                "Captured": cap_al_o,
                "Spec": spec_olean,
                "Expected": exp_al_o,
                "Std.TestOverrideLib": ov_lib_o,
            },
            proof_o=proof_al_o,
            graph_override=cap_ov_graph,
            libraries=["Std.TestOverrideLib"],
        )

    # Case: target_root_prefixed_alias (`Captured` with `_root_.Trusted.spoof`
    # in `aliasExtension`)
    cap_root_alias_o = fixtures_root / "CapturedRootAlias.olean"
    shutil.copy2(cap_olean, cap_root_alias_o)
    run_lean_forge(
        "target_root_prefixed_alias",
        "import Lean\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  let p := System.FilePath.mk {json.dumps(str(cap_root_alias_o))}\n"
        "  let (data, _) ← readModuleData p\n"
        "  let e : Array EnvExtensionEntry := unsafe unsafeCast\n"
        "    (#[(`_root_.Trusted.spoof, `Nat.zero)] : Array (Name × Name))\n"
        "  let ents := data.entries.push (Lean.aliasExtension.name, e)\n"
        "  saveModuleData p `Captured { data with entries := ents }\n",
    )
    target_reqs["target_root_prefixed_alias"] = make_ta_case(
        "root_prefixed_alias",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_root_alias_o,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
    )

    # Case: target_alias_role_edge (`Spec` with `aliasExtension` referencing
    # `Captured.program`)
    spec_role_edge_o = fixtures_root / "SpecAliasRoleEdge.olean"
    shutil.copy2(spec_olean, spec_role_edge_o)
    run_lean_forge(
        "target_alias_role_edge",
        "import Lean\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  let p := System.FilePath.mk {json.dumps(str(spec_role_edge_o))}\n"
        "  let (data, _) ← readModuleData p\n"
        "  let e : Array EnvExtensionEntry := unsafe unsafeCast\n"
        "    (#[(`MySpec.capRef, `Captured.program)] : Array (Name × Name))\n"
        "  let ents := data.entries.push (Lean.aliasExtension.name, e)\n"
        "  saveModuleData p `Spec { data with entries := ents }\n",
    )
    target_reqs["target_alias_role_edge"] = make_ta_case(
        "alias_role_edge",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_role_edge_o,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
    )

    # Pass-1 `"audit"` fixtures (`audit_sanity` + compiled `.olean`
    # `autoParam`/Syntax/alias negative cases).
    trusted_audit_o, trusted_audit_odir = compile_target_mod(
        "Trusted",
        "prelude\nimport Init.Core\ndef Trusted.ok : Prop := True\n"
        "opaque Trusted.opq : Nat := 0\n",
        "audit_base",
    )
    theory_good_o, _ = compile_target_mod(
        "Anneal.Good",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Anneal.Good.ok (_h : 0 = 0 := by rfl) : Nat := 0\n",
        "audit_base",
        deps_olean_dirs=[trusted_audit_odir],
    )
    trusted_edge = [{"module": "Trusted", "isExported": True, "importAll": False, "isMeta": False}]

    def make_audit_case(
        theory_mod: str,
        theory_o: Path,
        *,
        trusted_o: Path | None = None,
        extra_edges: list[dict[str, object]] | None = None,
    ) -> dict[str, object]:
        arts_a = dict(foundation_arts)
        arts_a["Trusted"] = [[str(trusted_o or trusted_audit_o)], []]
        arts_a[theory_mod] = [[str(theory_o)], []]
        g_a = dict(found_graph)
        g_a["Trusted"] = core_edge
        g_a[theory_mod] = (extra_edges or core_edge) + trusted_edge
        return {
            "mode": "audit",
            "sysroot": sysroot,
            "foundation": foundation_mods,
            "trusted": ["Trusted"],
            "theory": [theory_mod],
            "moduleTiers": [["Trusted", "vetted"]],
            "requireMirWp": False,
            "artifacts": list(arts_a.items()),
            "graph": g_a,
            "axioms": [
                ["Classical.choice", "Init.Prelude"],
                ["Quot.sound", "Init.Prelude"],
                ["propext", "Init.Core"],
            ],
        }

    bad_non_auto_o, _ = compile_target_mod(
        "Anneal.BadNonAuto",
        'prelude\nimport Init.Core\nimport Trusted\ndef Anneal.BadNonAuto.s : Lean.Syntax := Lean.mkAtom "x"\n',
        "audit_bad_non_auto",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_obf_auto_o, _ = compile_target_mod(
        "Anneal.BadObfAuto",
        "prelude\nimport Init.Core\nimport Trusted\n"
        'def Anneal.BadObfAuto.f._auto_1 : Lean.Syntax := let a := Lean.mkAtom "x"; a\n'
        "def Anneal.BadObfAuto.f (_h : autoParam (0 = 0) Anneal.BadObfAuto.f._auto_1) : Nat := 0\n",
        "audit_bad_obf_auto",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_lit_auto_o, _ = compile_target_mod(
        "Anneal.BadLitAuto",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Anneal.BadLitAuto.f (_h : 0 = 0 := by set_option maxHeartbeats 1 in exact rfl) : Nat := 0\n",
        "audit_bad_lit_auto",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_pre_auto_o, _ = compile_target_mod(
        "Anneal.BadPreAuto",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Anneal.BadPreAuto.f._auto_1 : Lean.Syntax :=\n"
        '  Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring "x")\n'
        '    (Lean.Name.mkStr1 "x")\n'
        '    (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr2 "IO" "println") List.nil) List.nil)\n'
        "def Anneal.BadPreAuto.f (_h : autoParam (0 = 0) Anneal.BadPreAuto.f._auto_1) : Nat := 0\n",
        "audit_bad_pre_auto",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_priv_pre_auto_o, _ = compile_target_mod(
        "Anneal.BadPrivPreAuto",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Anneal.BadPrivPreAuto.f._auto_1 : Lean.Syntax :=\n"
        '  Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring "x")\n'
        '    (Lean.Name.mkStr1 "x")\n'
        '    (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr3 "_private" "Init" "Core") 0) "IO") "println") List.nil) List.nil)\n'
        "def Anneal.BadPrivPreAuto.f (_h : autoParam (0 = 0) Anneal.BadPrivPreAuto.f._auto_1) : Nat := 0\n",
        "audit_bad_priv_pre_auto",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_priv_mod_pre_auto_o, _ = compile_target_mod(
        "Anneal.BadPrivModPreAuto",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Anneal.BadPrivModPreAuto.f._auto_1 : Lean.Syntax :=\n"
        '  Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring "x")\n'
        '    (Lean.Name.mkStr1 "x")\n'
        '    (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr4 "_private" "Init" "System" "IO") 0) "secret") List.nil) List.nil)\n'
        "def Anneal.BadPrivModPreAuto.f (_h : autoParam (0 = 0) Anneal.BadPrivModPreAuto.f._auto_1) : Nat := 0\n",
        "audit_bad_priv_mod_pre_auto",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_multi_root_pre_auto_o, _ = compile_target_mod(
        "Anneal.BadMultiRootPreAuto",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Anneal.BadMultiRootPreAuto.f._auto_1 : Lean.Syntax :=\n"
        '  Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring "x")\n'
        '    (Lean.Name.mkStr1 "x")\n'
        '    (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.str (Lean.Name.num (Lean.Name.mkStr6 "_root_" "_root_" "_private" "Init" "System" "IO") 0) "secret") List.nil) List.nil)\n'
        "def Anneal.BadMultiRootPreAuto.f (_h : autoParam (0 = 0) Anneal.BadMultiRootPreAuto.f._auto_1) : Nat := 0\n",
        "audit_bad_multi_root_pre_auto",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_export_trusted_o, _ = compile_target_mod(
        "Anneal.BadExportTrusted",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "namespace Anneal.Foo.Trusted\ndef fake : Nat := 0\nend Anneal.Foo.Trusted\n"
        "export Anneal.Foo (Trusted.fake)\n",
        "audit_bad_export_trusted",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_export_reserved_o, _ = compile_target_mod(
        "Anneal.BadExportReserved",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "namespace Anneal.Foo.Expected\ndef claim : Prop := True\n"
        "end Anneal.Foo.Expected\n"
        "export Anneal.Foo (Expected.claim)\n",
        "audit_bad_export_reserved",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_export_forbidden_o, _ = compile_target_mod(
        "Anneal.BadExportForbidden",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "namespace Anneal.Foo\ndef optParam : Nat := 0\nend Anneal.Foo\n"
        "export Anneal.Foo (optParam)\n",
        "audit_bad_export_forbidden",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_export_meta_o, _ = compile_target_mod(
        "Anneal.BadExportMeta",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "namespace Anneal.BadExportMeta\nexport Lean (ParserDescr)\n"
        "end Anneal.BadExportMeta\n",
        "audit_bad_export_meta",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_export_opaque_o, _ = compile_target_mod(
        "Anneal.BadExportOpaque",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "namespace Anneal.BadExportOpaque\nexport Trusted (opq)\n"
        "end Anneal.BadExportOpaque\n",
        "audit_bad_export_opaque",
        deps_olean_dirs=[trusted_audit_odir],
    )
    trusted_role_edge_o = fixtures_root / "TrustedRoleEdge.olean"
    shutil.copy2(trusted_audit_o, trusted_role_edge_o)
    run_lean_forge(
        "audit_export_role_edge",
        "import Lean\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  let p := System.FilePath.mk {json.dumps(str(trusted_role_edge_o))}\n"
        "  let (data, _) ← readModuleData p\n"
        "  let e : Array EnvExtensionEntry := unsafe unsafeCast\n"
        "    (#[(`Trusted.badEdge, `Anneal.Good.ok)] : Array (Name × Name))\n"
        "  let ents := data.entries.push (Lean.aliasExtension.name, e)\n"
        "  saveModuleData p `Trusted { data with entries := ents }\n",
    )
    trusted_unsafe_alias_o = fixtures_root / "TrustedUnsafeAlias.olean"
    shutil.copy2(trusted_audit_o, trusted_unsafe_alias_o)
    run_lean_forge(
        "audit_export_unsafe_target",
        "import Lean\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  let p := System.FilePath.mk {json.dumps(str(trusted_unsafe_alias_o))}\n"
        "  let (data, _) ← readModuleData p\n"
        "  let e : Array EnvExtensionEntry := unsafe unsafeCast\n"
        "    (#[(`Trusted.badUnsafe, `unsafeCast)] : Array (Name × Name))\n"
        "  let ents := data.entries.push (Lean.aliasExtension.name, e)\n"
        "  saveModuleData p `Trusted { data with entries := ents }\n",
    )
    bad_lean_root_o, _ = compile_target_mod(
        "Anneal.BadLeanRoot",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Anneal.BadLeanRoot.pd : Type := Lean.ParserDescr\n",
        "audit_bad_lean_root",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_auto_tac_o, _ = compile_target_mod(
        "Anneal.BadAutoTac",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Anneal.BadAutoTac.f (_h : autoParam (0 = 0) Lean.Syntax.missing) : Nat := 0\n",
        "audit_bad_auto_tac",
        deps_olean_dirs=[trusted_audit_odir],
    )
    cap_source_root_trusted_o = fixtures_root / "CapturedSourceRootTrusted.olean"
    proof_root_trusted_o = fixtures_root / "ProofRootTrusted.olean"
    proof_nested_reserved_o = fixtures_root / "ProofNestedReserved.olean"
    theory_root_trusted_o = fixtures_root / "AnnealRootTrusted.olean"
    shutil.copy2(cap_olean, cap_source_root_trusted_o)
    shutil.copy2(proof_ok_olean, proof_root_trusted_o)
    shutil.copy2(proof_ok_olean, proof_nested_reserved_o)
    shutil.copy2(theory_good_o, theory_root_trusted_o)
    run_lean_forge(
        "root_and_nested_private_consts",
        "import Lean\n"
        "open Lean\n"
        "def pushFakeDef (p : System.FilePath) (mod n : Name) : IO Unit := do\n"
        "  let (data, _) ← readModuleData p\n"
        "  let ci : ConstantInfo := .defnInfo {\n"
        "    name := n, levelParams := [], type := .const `Nat [],\n"
        "    value := .const `Nat.zero [], hints := .opaque, safety := .safe,\n"
        "    all := [n] }\n"
        "  saveModuleData p mod {\n"
        "    data with\n"
        "    constNames := data.constNames.push n,\n"
        "    constants := data.constants.push ci }\n"
        "def main : IO Unit := do\n"
        f"  pushFakeDef (System.FilePath.mk {json.dumps(str(cap_source_root_trusted_o))})\n"
        "    `Captured `_root_.Trusted.spoof\n"
        "  let rootPrivTrusted :=\n"
        '    Name.str (Name.str (Name.num (Name.str (Name.str `_root_ "_private") "Proof") 0) "Trusted") "spoof"\n'
        f"  pushFakeDef (System.FilePath.mk {json.dumps(str(proof_root_trusted_o))})\n"
        "    `Proof rootPrivTrusted\n"
        "  let nestedPrivExpected :=\n"
        '    Name.str (Name.str (Name.num (Name.str (Name.str (Name.str (Name.num (Name.str `_private "Proof") 0) "_root_") "_private") "Proof") 0) "Expected") "spoof"\n'
        f"  pushFakeDef (System.FilePath.mk {json.dumps(str(proof_nested_reserved_o))})\n"
        "    `Proof nestedPrivExpected\n"
        f"  pushFakeDef (System.FilePath.mk {json.dumps(str(theory_root_trusted_o))})\n"
        "    `Anneal.Good `_root_.Trusted.spoof\n",
    )
    target_reqs["target_source_root_trusted_const"] = make_ta_case(
        "source_root_trusted_const",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_source_root_trusted_o,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_ok_olean,
    )
    target_reqs["target_proof_root_trusted_const"] = make_ta_case(
        "proof_root_trusted_const",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_root_trusted_o,
    )
    target_reqs["target_nested_private_reserved_const"] = make_ta_case(
        "nested_private_reserved_const",
        mod_oleans={
            "Model": model_olean,
            "Captured": cap_olean,
            "Spec": spec_olean,
            "Expected": exp_olean,
        },
        proof_o=proof_nested_reserved_o,
    )

    bad_target_decl_root_o, _ = compile_target_mod(
        "Anneal.BadTargetDeclRoot",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Spec.spoof : Prop := True\n",
        "audit_bad_target_decl_root",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_panic_const_o, _ = compile_target_mod(
        "Anneal.BadPanicConst",
        "prelude\nimport Init.Core\nimport Trusted\n"
        'def Anneal.BadPanicConst.x : Nat := panicCore "bad"\n',
        "audit_bad_panic_const",
        deps_olean_dirs=[trusted_audit_odir],
    )
    bad_panic_pre_auto_o, _ = compile_target_mod(
        "Anneal.BadPanicPreAuto",
        "prelude\nimport Init.Core\nimport Trusted\n"
        "def Anneal.BadPanicPreAuto.f._auto_1 : Lean.Syntax :=\n"
        '  Lean.Syntax.ident Lean.SourceInfo.none (String.toRawSubstring "x")\n'
        '    (Lean.Name.mkStr1 "x")\n'
        '    (List.cons (Lean.Syntax.Preresolved.decl (Lean.Name.mkStr1 "panicCore") List.nil) List.nil)\n'
        "def Anneal.BadPanicPreAuto.f (_h : autoParam (0 = 0) Anneal.BadPanicPreAuto.f._auto_1) : Nat := 0\n",
        "audit_bad_panic_pre_auto",
        deps_olean_dirs=[trusted_audit_odir],
    )
    theory_panic_alias_o = fixtures_root / "AnnealPanicAlias.olean"
    shutil.copy2(theory_good_o, theory_panic_alias_o)
    run_lean_forge(
        "audit_export_panic_alias",
        "import Lean\n"
        "open Lean in\n"
        "def main : IO Unit := do\n"
        f"  let p := System.FilePath.mk {json.dumps(str(theory_panic_alias_o))}\n"
        "  let (data, _) ← readModuleData p\n"
        "  let e : Array EnvExtensionEntry := unsafe unsafeCast\n"
        "    (#[(`panicCore, `Anneal.Good.ok)] : Array (Name × Name))\n"
        "  let ents := data.entries.push (Lean.aliasExtension.name, e)\n"
        "  saveModuleData p `Anneal.Good { data with entries := ents }\n",
    )
    bad_ptr_const_o, _ = compile_target_mod(
        "Anneal.BadPtrConst",
        "prelude\nimport Init.Util\nimport Trusted\n"
        "def Anneal.BadPtrConst.x (a : Unit) : Bool :=\n"
        "  withPtrEq a a (fun _ => true) (fun _ => rfl)\n",
        "audit_bad_ptr_const",
        deps_olean_dirs=[trusted_audit_odir],
    )
    util_edge = [
        {
            "module": "Init.Util",
            "isExported": True,
            "importAll": False,
            "isMeta": False,
        }
    ]
    audit_reqs: dict[str, dict[str, object]] = {
        "audit_sanity": make_audit_case("Anneal.Good", theory_good_o),
        "audit_non_auto_syntax": make_audit_case("Anneal.BadNonAuto", bad_non_auto_o),
        "audit_obf_auto_syntax": make_audit_case("Anneal.BadObfAuto", bad_obf_auto_o),
        "audit_bad_tactic_auto_syntax": make_audit_case("Anneal.BadLitAuto", bad_lit_auto_o),
        "audit_preresolved_auto_syntax": make_audit_case("Anneal.BadPreAuto", bad_pre_auto_o),
        "audit_private_preresolved_auto_syntax": make_audit_case("Anneal.BadPrivPreAuto", bad_priv_pre_auto_o),
        "audit_private_mod_preresolved_auto_syntax": make_audit_case("Anneal.BadPrivModPreAuto", bad_priv_mod_pre_auto_o),
        "audit_multi_root_preresolved_auto_syntax": make_audit_case("Anneal.BadMultiRootPreAuto", bad_multi_root_pre_auto_o),
        "audit_lean_root_const": make_audit_case("Anneal.BadLeanRoot", bad_lean_root_o),
        "audit_disallowed_autoparam_tactic": make_audit_case("Anneal.BadAutoTac", bad_auto_tac_o),
        "audit_export_trusted_alias": make_audit_case("Anneal.BadExportTrusted", bad_export_trusted_o),
        "audit_export_reserved_alias": make_audit_case("Anneal.BadExportReserved", bad_export_reserved_o),
        "audit_export_forbidden_alias": make_audit_case("Anneal.BadExportForbidden", bad_export_forbidden_o),
        "audit_export_role_edge": make_audit_case("Anneal.Good", theory_good_o, trusted_o=trusted_role_edge_o),
        "audit_export_meta_target": make_audit_case("Anneal.BadExportMeta", bad_export_meta_o),
        "audit_export_opaque_target": make_audit_case("Anneal.BadExportOpaque", bad_export_opaque_o),
        "audit_export_unsafe_target": make_audit_case("Anneal.Good", theory_good_o, trusted_o=trusted_unsafe_alias_o),
        "audit_root_trusted_const": make_audit_case("Anneal.Good", theory_root_trusted_o),
        "audit_target_decl_root": make_audit_case(
            "Anneal.BadTargetDeclRoot", bad_target_decl_root_o
        ),
        "audit_panic_const": make_audit_case(
            "Anneal.BadPanicConst", bad_panic_const_o
        ),
        "audit_panic_preresolved_auto_syntax": make_audit_case(
            "Anneal.BadPanicPreAuto", bad_panic_pre_auto_o
        ),
        "audit_export_panic_alias": make_audit_case(
            "Anneal.Good", theory_panic_alias_o
        ),
        "audit_ptr_const": make_audit_case(
            "Anneal.BadPtrConst", bad_ptr_const_o, extra_edges=util_edge
        ),
    }

    built_spec_ids = set(spec_reqs.keys()) - {"spec_sanity"}
    if built_spec_ids != VALID_SPEC_BOUNDARY_FIXTURE_IDS:
        raise RuntimeError(
            "spec boundary fixture keys drifted from static allowlist: "
            f"{sorted(built_spec_ids)} != {sorted(VALID_SPEC_BOUNDARY_FIXTURE_IDS)}"
        )
    built_target_ids = set(target_reqs.keys()) - {"target_sanity"}
    if built_target_ids != VALID_TARGET_BOUNDARY_FIXTURE_IDS:
        raise RuntimeError(
            "target boundary fixture keys drifted from static allowlist: "
            f"{sorted(built_target_ids)} != {sorted(VALID_TARGET_BOUNDARY_FIXTURE_IDS)}"
        )
    built_audit_ids = set(audit_reqs.keys()) - {"audit_sanity"}
    if built_audit_ids != VALID_AUDIT_BOUNDARY_FIXTURE_IDS:
        raise RuntimeError(
            "audit boundary fixture keys drifted from static allowlist: "
            f"{sorted(built_audit_ids)} != {sorted(VALID_AUDIT_BOUNDARY_FIXTURE_IDS)}"
        )

    return spec_reqs, target_reqs, audit_reqs


def _check_one_mir_guard(
    guard: MirSemanticsGuard,
    *,
    anneal_root: Path,
    lean_bin: Path,
    base_olean_dir: Path,
    fixtures_dir: Path,
    timeout_sec: int,
) -> GuardResult:
    t0 = time.monotonic()
    trusted_lean_dir = anneal_root / "trusted/lean"
    src_path = anneal_root / guard.target_file
    original_text = src_path.read_text(encoding="utf-8")
    try:
        mutated_text = apply_single_guard_mutation(
            original_text,
            guard.anchor,
            guard.replacement,
            guard_id=guard.guard_id,
        )
    except ValueError as exc:
        return GuardResult(
            suite="mir_semantics",
            guard_id=guard.guard_id,
            target_file=guard.target_file,
            status="ERROR",
            duration_sec=time.monotonic() - t0,
            detail=str(exc),
        )

    fixture_path = fixtures_dir / f"{guard.fixture_module}.lean"
    fixture_text = fixture_path.read_text(encoding="utf-8")
    theorem_span = find_theorem_line_span(fixture_text, guard.theorem_name)

    with tempfile.TemporaryDirectory(
        prefix=f"anneal-gmut-{guard.guard_id}-"
    ) as tmp:
        tmp_path = Path(tmp)
        mut_src_root = tmp_path / "trusted_lean"
        mut_olean_dir = tmp_path / "olean"
        mut_olean_dir.mkdir()

        # Copy only the mutated source file into a minimal `trusted_lean`
        # overlay; unchanged downstream `.lean` sources are compiled directly
        # from `trusted_lean_dir` while reading mutated `.olean`s from
        # `mut_olean_dir` first via `LEAN_PATH`.
        rel_target = Path(f"{guard.target_module}.lean")
        mut_target_path = mut_src_root / rel_target
        mut_target_path.parent.mkdir(parents=True, exist_ok=True)
        mut_target_path.write_text(mutated_text, encoding="utf-8")

        # Seed `mut_olean_dir` with hardlinks (falling back to copies across
        # filesystems) to every unmodified module artifact (`.olean*` and
        # `.ir*`) in `base_olean_dir`. Lean 4 resolves a root namespace
        # (`Trusted.*`) from the first `LEAN_PATH` entry containing that root
        # directory, and non-`module` fixtures importing `module` dependencies
        # also load `.ir` files alongside `.olean*`.
        downstream = SEMANTICS_DOWNSTREAM[guard.target_module]
        rebuilt_mods = set(downstream) | {
            guard.sanity_module,
            guard.fixture_module,
        }
        if guard.sanity_module == "PositiveSanity":
            rebuilt_mods |= set(
                FIXTURE_HELPERS_END_TO_END
                if guard.needs_wf_helper
                else FIXTURE_HELPERS_BOUNDARY
            )
        for src_art in base_olean_dir.rglob("*"):
            if not src_art.is_file():
                continue
            rel = src_art.relative_to(base_olean_dir)
            rel_str = rel.as_posix()
            rel_mod = None
            for ext in (
                ".olean",
                ".olean.server",
                ".olean.private",
                ".ir",
                ".ir.sig",
            ):
                if rel_str.endswith(ext):
                    rel_mod = rel_str[: -len(ext)]
                    break
            if rel_mod is None or rel_mod in rebuilt_mods:
                continue
            dst_art = mut_olean_dir / rel
            dst_art.parent.mkdir(parents=True, exist_ok=True)
            try:
                os.link(src_art, dst_art)
            except OSError:
                shutil.copy2(src_art, dst_art)

        lean_path = [mut_olean_dir]
        for idx, mod in enumerate(downstream):
            root_for_mod = mut_src_root if idx == 0 else trusted_lean_dir
            res = _compile_module(
                lean_bin,
                root_for_mod,
                mod,
                mut_olean_dir,
                lean_path=lean_path,
                timeout_sec=timeout_sec,
            )
            if res.returncode != 0:
                return GuardResult(
                    suite="mir_semantics",
                    guard_id=guard.guard_id,
                    target_file=guard.target_file,
                    status="ERROR",
                    duration_sec=time.monotonic() - t0,
                    detail=(
                        f"mutated semantics module {mod} failed to compile "
                        f"(rc={res.returncode}): {(res.stdout + res.stderr).strip()[:300]}"
                    ),
                )

        # Rebuild the fixture helper(s) needed by this guard against the
        # mutated semantics `.olean`s, and confirm positive sanity still passes.
        if guard.sanity_module == "PositiveSanity":
            helpers = (
                FIXTURE_HELPERS_END_TO_END
                if guard.needs_wf_helper
                else FIXTURE_HELPERS_BOUNDARY
            )
            for helper in helpers:
                h_res = _compile_module(
                    lean_bin,
                    fixtures_dir,
                    helper,
                    mut_olean_dir,
                    lean_path=lean_path,
                    timeout_sec=timeout_sec,
                )
                if h_res.returncode != 0:
                    return GuardResult(
                        suite="mir_semantics",
                        guard_id=guard.guard_id,
                        target_file=guard.target_file,
                        status="ERROR",
                        duration_sec=time.monotonic() - t0,
                        detail=(
                            f"fixture helper {helper} failed to compile on mutant: "
                            f"{(h_res.stdout + h_res.stderr).strip()[:300]}"
                        ),
                    )

        sanity_res = _compile_module(
            lean_bin,
            fixtures_dir,
            guard.sanity_module,
            mut_olean_dir,
            lean_path=lean_path,
            timeout_sec=timeout_sec,
        )
        if sanity_res.returncode != 0:
            return GuardResult(
                suite="mir_semantics",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="ERROR",
                duration_sec=time.monotonic() - t0,
                detail=(
                    f"positive sanity {guard.sanity_module} broke on mutant "
                    f"(rc={sanity_res.returncode}): "
                    f"{(sanity_res.stdout + sanity_res.stderr).strip()[:300]}"
                ),
            )

        # Compile the guard's negative refutation module. It MUST fail with a
        # proof/type error inside `guard.theorem_name`.
        refute_res = _compile_module(
            lean_bin,
            fixtures_dir,
            guard.fixture_module,
            mut_olean_dir,
            lean_path=lean_path,
            timeout_sec=timeout_sec,
        )
        combined = (refute_res.stdout + "\n" + refute_res.stderr).strip()
        status, detail = classify_refutation_failure(
            refute_res.returncode,
            combined,
            f"{guard.fixture_module}.lean",
            theorem_span,
        )
        return GuardResult(
            suite="mir_semantics",
            guard_id=guard.guard_id,
            target_file=guard.target_file,
            status=status,
            duration_sec=time.monotonic() - t0,
            detail=detail,
        )


TRUSTED_BOUNDARY_SUBMODULES: tuple[str, ...] = (
    "TrustedBoundary/Types",
    "TrustedBoundary/Preflight",
    "TrustedBoundary/KernelAudit",
    "TrustedBoundary/RepoAudit",
    "TrustedBoundary/SpecLint",
    "TrustedBoundary/TargetAudit",
)


def _audit_entry_module_for_target(target_file: str) -> str:
    """Return the executable entry module (`SpecPreflight` or `TrustedBoundary`)."""
    if target_file == "trusted/audit/SpecPreflight.lean":
        return "SpecPreflight"
    return "TrustedBoundary"


def _compile_baseline_audit_module(
    lean_bin: Path,
    tb_src_dir: Path,
    entry_mod: str,
    tb_olean_dir: Path,
    *,
    timeout_sec: int,
) -> None:
    """Compile baseline `SpecPreflight` or `TrustedBoundary` (and its submodules)."""
    if entry_mod == "TrustedBoundary" and (tb_src_dir / "TrustedBoundary").is_dir():
        chain = [*TRUSTED_BOUNDARY_SUBMODULES, "TrustedBoundary"]
        for mod in chain:
            comp = _compile_module(
                lean_bin,
                tb_src_dir,
                mod,
                tb_olean_dir,
                lean_path=[tb_olean_dir],
                timeout_sec=timeout_sec,
            )
            if comp.returncode != 0:
                raise RuntimeError(
                    f"baseline {mod}.lean failed to compile:\n"
                    f"{comp.stdout}\n{comp.stderr}"
                )
        return
    comp = _compile_module(
        lean_bin,
        tb_src_dir,
        entry_mod,
        tb_olean_dir,
        lean_path=[],
        timeout_sec=timeout_sec,
    )
    if comp.returncode != 0:
        raise RuntimeError(
            f"baseline {entry_mod}.lean failed to compile:\n"
            f"{comp.stdout}\n{comp.stderr}"
        )


def _compile_mutated_tb(
    lean_bin: Path,
    mutated_text: str,
    tmp_path: Path,
    *,
    module_name: str = "TrustedBoundary",
    target_file: str | None = None,
    anneal_root: Path | None = None,
    base_olean_dir: Path | None = None,
    timeout_sec: int,
) -> tuple[Path | None, str]:
    """Compile mutated `TrustedBoundary` (or submodule) or `SpecPreflight.lean`."""
    mut_src_dir = tmp_path / "src"
    mut_src_dir.mkdir()
    mut_olean_dir = tmp_path / "olean"
    mut_olean_dir.mkdir()

    is_tb_tree = (
        module_name == "TrustedBoundary"
        and anneal_root is not None
        and (anneal_root / "trusted/audit/TrustedBoundary").is_dir()
    )
    if is_tb_tree:
        assert anneal_root is not None
        audit_dir = anneal_root / "trusted/audit"
        chain = [*TRUSTED_BOUNDARY_SUBMODULES, "TrustedBoundary"]
        target_rel_mod = (
            target_file.removeprefix("trusted/audit/").removesuffix(".lean")
            if target_file is not None
            else "TrustedBoundary"
        )
        if target_rel_mod not in chain:
            return None, f"unrecognized TrustedBoundary target module: {target_rel_mod}"
        root_dst = mut_src_dir / "TrustedBoundary.lean"
        shutil.copy2(audit_dir / "TrustedBoundary.lean", root_dst)
        root_dst.chmod(root_dst.stat().st_mode | stat.S_IWUSR)
        sub_dest = mut_src_dir / "TrustedBoundary"
        sub_dest.mkdir(parents=True, exist_ok=True)
        for sub in TRUSTED_BOUNDARY_SUBMODULES:
            dst = mut_src_dir / f"{sub}.lean"
            shutil.copy2(audit_dir / f"{sub}.lean", dst)
            dst.chmod(dst.stat().st_mode | stat.S_IWUSR)
        (mut_src_dir / f"{target_rel_mod}.lean").write_text(
            mutated_text, encoding="utf-8"
        )
        start_idx = chain.index(target_rel_mod)
        for mod in chain[:start_idx]:
            if base_olean_dir is not None and (base_olean_dir / f"{mod}.olean").is_file():
                dst = mut_olean_dir / f"{mod}.olean"
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(base_olean_dir / f"{mod}.olean", dst)
                dst.chmod(dst.stat().st_mode | stat.S_IWUSR)
            else:
                comp = _compile_module(
                    lean_bin,
                    mut_src_dir,
                    mod,
                    mut_olean_dir,
                    lean_path=[mut_olean_dir],
                    timeout_sec=timeout_sec,
                )
                if comp.returncode != 0:
                    return None, (
                        f"upstream {mod}.lean failed to compile: "
                        f"{(comp.stdout + comp.stderr).strip()[:300]}"
                    )
        for mod in chain[start_idx:]:
            comp = _compile_module(
                lean_bin,
                mut_src_dir,
                mod,
                mut_olean_dir,
                lean_path=[mut_olean_dir],
                timeout_sec=timeout_sec,
            )
            if comp.returncode != 0:
                return None, (
                    f"mutated {mod}.lean failed to compile: "
                    f"{(comp.stdout + comp.stderr).strip()[:300]}"
                )
        return mut_olean_dir, ""

    src_name = f"{module_name}.lean"
    (mut_src_dir / src_name).write_text(mutated_text, encoding="utf-8")
    comp = _compile_module(
        lean_bin,
        mut_src_dir,
        module_name,
        mut_olean_dir,
        lean_path=[],
        timeout_sec=timeout_sec,
    )
    if comp.returncode != 0:
        return None, (
            f"mutated {src_name} failed to compile: "
            f"{(comp.stdout + comp.stderr).strip()[:300]}"
        )
    return mut_olean_dir, ""


def _check_one_audit_guard(
    guard: AuditHeaderGuard,
    *,
    anneal_root: Path,
    lean_bin: Path,
    sysroot: str,
    base_olean_dir: Path | None = None,
    timeout_sec: int,
) -> GuardResult:
    t0 = time.monotonic()
    tb_path = anneal_root / guard.target_file
    mod_name = _audit_entry_module_for_target(guard.target_file)
    original_text = tb_path.read_text(encoding="utf-8")
    try:
        mutated_text = apply_single_guard_mutation(
            original_text,
            guard.anchor,
            guard.replacement,
            guard_id=guard.guard_id,
        )
    except ValueError as exc:
        return GuardResult(
            suite="audit_headers",
            guard_id=guard.guard_id,
            target_file=guard.target_file,
            status="ERROR",
            duration_sec=time.monotonic() - t0,
            detail=str(exc),
        )

    with tempfile.TemporaryDirectory(
        prefix=f"anneal-gmut-{guard.guard_id}-"
    ) as tmp:
        tmp_path = Path(tmp)
        mut_olean_dir, comp_err = _compile_mutated_tb(
            lean_bin,
            mutated_text,
            tmp_path,
            module_name=mod_name,
            target_file=guard.target_file,
            anneal_root=anneal_root,
            base_olean_dir=base_olean_dir,
            timeout_sec=timeout_sec,
        )
        if mut_olean_dir is None:
            return GuardResult(
                suite="audit_headers",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="ERROR",
                duration_sec=time.monotonic() - t0,
                detail=comp_err,
            )

        rc, parsed, out = _run_audit_headers(
            lean_bin,
            mut_olean_dir,
            sysroot,
            guard.negative_source,
            tmp_path,
            module_name=mod_name,
            timeout_sec=timeout_sec,
        )
        if rc == 0 and isinstance(parsed, dict) and parsed.get("ok") is True:
            return GuardResult(
                suite="audit_headers",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="KILLED",
                duration_sec=time.monotonic() - t0,
                detail="negative header fixture flipped from policy reject to accept",
            )
        if (
            rc == 1
            and isinstance(parsed, dict)
            and parsed.get("ok") is False
            and parsed.get("category") == "policy"
        ):
            return GuardResult(
                suite="audit_headers",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="SURVIVED",
                duration_sec=time.monotonic() - t0,
                detail=f"mutant still rejected header: {parsed.get('message')!r}",
            )
        return GuardResult(
            suite="audit_headers",
            guard_id=guard.guard_id,
            target_file=guard.target_file,
            status="ERROR",
            duration_sec=time.monotonic() - t0,
            detail=f"unexpected auditor result rc={rc} parsed={parsed!r} out={out[:200]}",
        )


def _check_one_boundary_guard(
    guard: AuditBoundaryGuard,
    *,
    anneal_root: Path,
    lean_bin: Path,
    sanity_req: dict[str, object],
    negative_req: dict[str, object],
    base_olean_dir: Path | None = None,
    timeout_sec: int,
) -> GuardResult:
    t0 = time.monotonic()
    tb_path = anneal_root / guard.target_file
    original_text = tb_path.read_text(encoding="utf-8")
    try:
        mutated_text = apply_single_guard_mutation(
            original_text,
            guard.anchor,
            guard.replacement,
            guard_id=guard.guard_id,
        )
    except ValueError as exc:
        return GuardResult(
            suite="audit_boundary",
            guard_id=guard.guard_id,
            target_file=guard.target_file,
            status="ERROR",
            duration_sec=time.monotonic() - t0,
            detail=str(exc),
        )

    with tempfile.TemporaryDirectory(
        prefix=f"anneal-gmut-{guard.guard_id}-"
    ) as tmp:
        tmp_path = Path(tmp)
        mut_olean_dir, comp_err = _compile_mutated_tb(
            lean_bin,
            mutated_text,
            tmp_path,
            module_name="TrustedBoundary",
            target_file=guard.target_file,
            anneal_root=anneal_root,
            base_olean_dir=base_olean_dir,
            timeout_sec=timeout_sec,
        )
        if mut_olean_dir is None:
            return GuardResult(
                suite="audit_boundary",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="ERROR",
                duration_sec=time.monotonic() - t0,
                detail=comp_err,
            )

        s_rc, s_parsed, s_out = _run_tb_request(
            lean_bin,
            mut_olean_dir,
            sanity_req,
            tmp_path,
            tag="sanity",
            timeout_sec=timeout_sec,
        )
        if s_rc != 0 or not isinstance(s_parsed, dict) or s_parsed.get("ok") is not True:
            return GuardResult(
                suite="audit_boundary",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="ERROR",
                duration_sec=time.monotonic() - t0,
                detail=(
                    f"positive {guard.mode} sanity broke on mutant: "
                    f"rc={s_rc} parsed={s_parsed!r} out={s_out[:200]}"
                ),
            )

        rc, parsed, out = _run_tb_request(
            lean_bin,
            mut_olean_dir,
            negative_req,
            tmp_path,
            tag="neg",
            timeout_sec=timeout_sec,
        )
        if rc == 0 and isinstance(parsed, dict) and parsed.get("ok") is True:
            return GuardResult(
                suite="audit_boundary",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="KILLED",
                duration_sec=time.monotonic() - t0,
                detail=(
                    f"negative {guard.mode} fixture ({guard.fixture_id}) "
                    "flipped from policy reject to accept"
                ),
            )
        if (
            rc == 1
            and isinstance(parsed, dict)
            and parsed.get("ok") is False
            and parsed.get("category") == "policy"
        ):
            return GuardResult(
                suite="audit_boundary",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="SURVIVED",
                duration_sec=time.monotonic() - t0,
                detail=(
                    f"mutant still rejected {guard.mode} fixture: "
                    f"{parsed.get('message')!r}"
                ),
            )
        return GuardResult(
            suite="audit_boundary",
            guard_id=guard.guard_id,
            target_file=guard.target_file,
            status="ERROR",
            duration_sec=time.monotonic() - t0,
            detail=f"unexpected boundary result rc={rc} parsed={parsed!r} out={out[:200]}",
        )


FORBIDDEN_LOADER_ENV_VARS: tuple[str, ...] = (
    "LD_PRELOAD",
    "LD_AUDIT",
    "LD_DYNAMIC_WEAK",
    "LD_USE_LOAD_BIAS",
    "DYLD_INSERT_LIBRARIES",
    "DYLD_FORCE_FLAT_NAMESPACE",
)


def _read_pinned_compiler_commit(anneal_root: Path) -> str:
    """Read `COMPILER_COMMIT` from `trusted/rustc-capture/src/ir/mod.rs`."""
    ir_path = anneal_root / "trusted/rustc-capture/src/ir/mod.rs"
    text = ir_path.read_text(encoding="utf-8")
    m = re.search(r'pub const COMPILER_COMMIT: &str = "([0-9a-f]+)";', text)
    if m is None:
        raise RuntimeError(f"COMPILER_COMMIT not found in {ir_path}")
    return m.group(1)


def _extract_subprocess_env(
    rustc_bin: Path,
    sysroot: str,
    ice_dir: Path,
    host_triple: str | None = None,
    cargo_cwd: Path | None = None,
) -> dict[str, str]:
    """Build a sanitized environment for `rustc-capture` compile/run steps."""
    env = dict(os.environ)
    for var in FORBIDDEN_LOADER_ENV_VARS:
        env.pop(var, None)
    for key in list(env):
        if (
            key
            in (
                "RUSTFLAGS",
                "CARGO_BUILD_RUSTFLAGS",
                "CARGO_BUILD_RUSTC_WRAPPER",
                "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
            )
            or (
                key.startswith("CARGO_TARGET_")
                and key.endswith(("_RUSTFLAGS", "_LINKER"))
            )
            or (key.startswith("CARGO_PROFILE_") and key.endswith("_PANIC"))
        ):
            env.pop(key, None)
    sysroot_lib = str(Path(sysroot) / "lib")
    # Cargo checks `CARGO_ENCODED_RUSTFLAGS` first with mutual exclusion over
    # `RUSTFLAGS`, `target.*.rustflags`, and `build.rustflags`: pin the
    # toolchain `<sysroot>/lib` native search path and `-Wl,-rpath` so baseline
    # Cargo builds link and execute consistently with mutated direct-`rustc`
    # builds on Linux, Nix/omnibus, and macOS while still blocking caller
    # rustflags and target linker overrides (`CARGO_TARGET_*_LINKER` applies
    # only to Cargo builds, not direct `rustc`). Clear `RUSTC_WRAPPER` and
    # `RUSTC_WORKSPACE_WRAPPER` to empty string too so relative wrappers and
    # Cargo config-level wrappers cannot fail after `cwd` changes or inject
    # extra options missing from direct `rustc` mutant compiles. Force
    # `profile.dev.panic = "unwind"` (the `test` profile inherits `dev` in
    # `CARGO_PROFILE_*_PANIC=abort` overrides cannot produce abort `.rlib`s
    # incompatible with direct `rustc -C panic=unwind` mutants.
    env["CARGO_ENCODED_RUSTFLAGS"] = (
        f"-Lnative={sysroot_lib}\x1f-Clink-arg=-Wl,-rpath,{sysroot_lib}"
    )
    env["CARGO_PROFILE_DEV_PANIC"] = "unwind"
    env["RUSTC_WRAPPER"] = ""
    env["RUSTC_WORKSPACE_WRAPPER"] = ""
    if host_triple is not None and env.get("CARGO_BUILD_TARGET") not in (
        None,
        "",
        host_triple,
    ):
        env.pop("CARGO_BUILD_TARGET", None)
    env["RUSTC"] = str(rustc_bin)
    env["CARGO_PKG_VERSION"] = "0.1.0"
    env["CARGO_NET_OFFLINE"] = "true"
    env["RUSTC_ICE"] = str(ice_dir)
    for lib_var in ("LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
        existing_lib = env.get(lib_var, "")
        env[lib_var] = (
            f"{sysroot_lib}{os.pathsep}{existing_lib}"
            if existing_lib
            else sysroot_lib
        )
    if cargo_cwd is not None:
        resolved_cwd = cargo_cwd.resolve()
        for home_var in ("CARGO_HOME", "HOME"):
            raw_val = env.get(home_var, "")
            if raw_val and not Path(raw_val).is_absolute():
                env[home_var] = str(
                    Path(os.path.normpath(resolved_cwd / raw_val))
                )
    return env


ALLOWED_CARGO_HOME_CONFIG_SECTIONS: frozenset[str] = frozenset({
    "source",
})
ALLOWED_CARGO_SOURCE_KEYS: frozenset[str] = frozenset({
    "replace-with",
    "directory",
})


def _validate_cargo_home_config(parsed: dict[str, object], cand: Path) -> None:
    """Permit only offline directory-vendored `[source]` entries in config."""
    disallowed = sorted(
        k for k in parsed if k not in ALLOWED_CARGO_HOME_CONFIG_SECTIONS
    )
    if disallowed:
        raise RuntimeError(
            "refusing extract_guards execution with ambient Cargo home "
            f"config sections {disallowed} in {cand}"
        )
    sources = parsed.get("source")
    if sources is None:
        return
    if not isinstance(sources, dict):
        raise RuntimeError(
            "refusing extract_guards execution with invalid Cargo home "
            f"config [source] section in {cand}"
        )
    for src_name, entry in sources.items():
        if not isinstance(entry, dict):
            raise RuntimeError(
                "refusing extract_guards execution with invalid Cargo home "
                f"config [source.{src_name}] entry in {cand}"
            )
        bad_keys = sorted(k for k in entry if k not in ALLOWED_CARGO_SOURCE_KEYS)
        if bad_keys:
            raise RuntimeError(
                "refusing extract_guards execution with non-vendoring Cargo "
                f"home config keys {bad_keys} under [source.{src_name}] in "
                f"{cand}"
            )
        has_dir = "directory" in entry
        has_repl = "replace-with" in entry
        if has_dir == has_repl:
            raise RuntimeError(
                "refusing extract_guards execution with invalid Cargo home "
                f"config [source.{src_name}] (must specify exactly one of "
                f"directory or replace-with) in {cand}"
            )
        if has_dir:
            dir_val = entry["directory"]
            if not isinstance(dir_val, str) or not dir_val.strip():
                raise RuntimeError(
                    "refusing extract_guards execution with empty Cargo home "
                    f"config [source.{src_name}].directory in {cand}"
                )
        else:
            repl_val = entry["replace-with"]
            if not isinstance(repl_val, str) or repl_val not in sources:
                raise RuntimeError(
                    "refusing extract_guards execution with unknown Cargo "
                    f"home config [source.{src_name}].replace-with="
                    f"{repl_val!r} in {cand}"
                )
    for src_name in sources:
        seen: set[str] = set()
        cur = src_name
        while "replace-with" in sources[cur]:
            if cur in seen:
                raise RuntimeError(
                    "refusing extract_guards execution with cyclic Cargo "
                    f"home config [source] replace-with in {cand}"
                )
            seen.add(cur)
            cur = sources[cur]["replace-with"]


def _resolve_cargo_home_dir(base_dir: Path | None = None) -> Path | None:
    """Resolve Cargo's `CARGO_HOME` relative to `base_dir` if non-absolute."""
    anchor = (
        Path(os.path.abspath(base_dir)) if base_dir is not None else Path.cwd()
    )
    cargo_home_env = os.environ.get("CARGO_HOME", "")
    if cargo_home_env:
        raw_ch = Path(cargo_home_env)
        return (
            raw_ch
            if raw_ch.is_absolute()
            else Path(os.path.normpath(anchor / raw_ch))
        )
    home_env = os.environ.get("HOME", "")
    if home_env:
        raw_home = Path(home_env)
        base_home = (
            raw_home
            if raw_home.is_absolute()
            else Path(os.path.normpath(anchor / raw_home))
        )
        return base_home / ".cargo"
    return Path.home() / ".cargo"


def _collect_cargo_home_roots(bases: list[Path]) -> list[Path]:
    """Collect logical and resolved `CARGO_HOME` candidates for `bases`."""
    ch_roots: list[Path] = []
    for base in bases:
        cargo_home = _resolve_cargo_home_dir(base)
        if cargo_home is None:
            continue
        cand_root = Path(os.path.normpath(cargo_home))
        if cand_root not in ch_roots:
            ch_roots.append(cand_root)
        if cand_root.exists() or cand_root.is_symlink():
            try:
                resolved_ch = cand_root.resolve()
            except OSError:
                resolved_ch = None
            if resolved_ch is not None and resolved_ch not in ch_roots:
                ch_roots.append(resolved_ch)
    return ch_roots


def _assert_no_ambient_toolchain_configs(
    directory: Path,
    *,
    check_root_dot_cargo: bool = False,
    check_cargo_home: bool = False,
) -> None:
    """Fail closed if ancestors or `CARGO_HOME` hold Cargo/rustup overrides."""
    bases: list[Path] = []
    for base in (Path(os.path.abspath(directory)), directory.resolve()):
        if base not in bases:
            bases.append(base)
    roots: list[Path] = []
    for base in bases:
        for ancestor in (base, *base.parents):
            if ancestor not in roots:
                roots.append(ancestor)
    local_forbidden: set[Path] = set()
    if check_root_dot_cargo:
        for base in bases:
            for local in (base, base.parent):
                local_forbidden.add(local)
                dot_cargo = local / ".cargo"
                if dot_cargo.exists() or dot_cargo.is_symlink():
                    raise RuntimeError(
                        "refusing extract_guards execution with forbidden root "
                        f"Cargo config directory: {dot_cargo}"
                    )
    ch_roots = _collect_cargo_home_roots(bases) if check_cargo_home else []
    ch_root_set = set(ch_roots)
    for ancestor in roots:
        dot_cargo = ancestor / ".cargo"
        defer_dot_cargo = False
        if check_cargo_home and ancestor not in local_forbidden:
            dot_cargo_norm = Path(os.path.normpath(dot_cargo))
            if dot_cargo_norm in ch_root_set:
                defer_dot_cargo = True
            elif dot_cargo.exists() or dot_cargo.is_symlink():
                try:
                    if dot_cargo.resolve() in ch_root_set:
                        defer_dot_cargo = True
                except OSError:
                    pass
        if not defer_dot_cargo and dot_cargo.is_symlink():
            raise RuntimeError(
                "refusing extract_guards execution with symlinked ambient "
                f".cargo override: {dot_cargo}"
            )
        cargo_rels: tuple[tuple[str, ...], ...] = (
            ()
            if defer_dot_cargo
            else ((".cargo", "config"), (".cargo", "config.toml"))
        )
        for rel in (*cargo_rels, ("rust-toolchain",), ("rust-toolchain.toml",)):
            cand = ancestor.joinpath(*rel)
            if cand.exists() or cand.is_symlink():
                raise RuntimeError(
                    "refusing extract_guards execution with ambient toolchain "
                    f"or Cargo config override: {cand}"
                )
    if not check_cargo_home:
        return
    for ch_dir in ch_roots:
        for cfg_name in ("config", "config.toml"):
            cand = ch_dir / cfg_name
            if not cand.exists() and not cand.is_symlink():
                continue
            if cand.is_symlink() or not cand.is_file():
                raise RuntimeError(
                    "refusing extract_guards execution with non-regular or "
                    f"symlinked Cargo home config: {cand}"
                )
            try:
                parsed = tomllib.loads(cand.read_text(encoding="utf-8"))
            except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
                raise RuntimeError(
                    "refusing extract_guards execution with unreadable or "
                    f"invalid Cargo home config {cand}: {exc}"
                ) from exc
            _validate_cargo_home_config(parsed, cand)


def _resolve_executable_token(raw: str | Path) -> Path | None:
    """Resolve an explicit path or a bare command name strictly via `PATH`."""
    raw_str = str(raw)
    if not raw_str:
        return None
    if os.sep in raw_str or (os.altsep and os.altsep in raw_str):
        cand = Path(raw_str)
        if cand.is_file() and os.access(cand, os.X_OK):
            return Path(os.path.abspath(cand))
        return None
    found = shutil.which(raw_str)
    if found:
        cand = Path(found)
        if cand.is_file() and os.access(cand, os.X_OK):
            return Path(os.path.abspath(cand))
    return None


def _is_rustup_proxy(exe: Path) -> bool:
    """Return True when `exe` resolves to a `rustup` proxy shim."""
    try:
        real_stem = Path(os.path.realpath(exe)).stem.lower()
    except OSError:
        return False
    return real_stem == "rustup"


def _sanitized_probe_env() -> dict[str, str]:
    """Return `os.environ` stripped of dynamic-loader injection variables."""
    return {
        k: v
        for k, v in os.environ.items()
        if k not in FORBIDDEN_LOADER_ENV_VARS
    }


def _query_rustc_info(
    rustc_bin: Path,
    timeout_sec: int,
    cwd: Path | None = None,
) -> tuple[str, str, str] | None:
    """Run `rustc -vV` and `--print sysroot`, returning `(commit, host, abs_sr)`."""
    run_cwd = str(cwd) if cwd is not None else None
    probe_env = _sanitized_probe_env()
    try:
        ver = subprocess.run(
            [str(rustc_bin), "--version", "--verbose"],
            capture_output=True,
            text=True,
            env=probe_env,
            cwd=run_cwd,
            timeout=timeout_sec,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if ver.returncode != 0:
        return None
    commit_hash = ""
    host_triple = ""
    for line in ver.stdout.splitlines():
        if line.startswith("commit-hash:"):
            commit_hash = line.split(":", 1)[1].strip()
        elif line.startswith("host:"):
            host_triple = line.split(":", 1)[1].strip()
    if not commit_hash or not host_triple:
        return None

    try:
        sr = subprocess.run(
            [str(rustc_bin), "--print", "sysroot"],
            capture_output=True,
            text=True,
            env=probe_env,
            cwd=run_cwd,
            timeout=timeout_sec,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if sr.returncode != 0:
        return None
    raw_sysroot = sr.stdout.strip()
    if not raw_sysroot:
        return None
    base_cwd = run_cwd if run_cwd is not None else os.getcwd()
    resolved_sysroot = os.path.abspath(os.path.join(base_cwd, raw_sysroot))
    return commit_hash, host_triple, resolved_sysroot


def _run_cargo_version(
    cargo_bin: Path,
    timeout_sec: int,
    *,
    cwd: Path | None = None,
) -> str | None:
    """Return `cargo_bin --version` stdout when runnable, else `None`."""
    try:
        proc = subprocess.run(
            [str(cargo_bin), "--version"],
            capture_output=True,
            text=True,
            env=_sanitized_probe_env(),
            cwd=str(cwd) if cwd is not None else None,
            timeout=timeout_sec,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0:
        return None
    return proc.stdout.strip()


def _cargo_usable_in_cwd(
    cargo_bin: Path,
    probe_cwd: Path,
    timeout_sec: int,
    *,
    build_cwd: Path | None = None,
) -> bool:
    """Check that `cargo_bin` is not a cwd-sensitive `rustup` or shim proxy."""
    if _is_rustup_proxy(cargo_bin):
        return False
    ver_caller = _run_cargo_version(cargo_bin, timeout_sec)
    ver_tmp = _run_cargo_version(cargo_bin, timeout_sec, cwd=probe_cwd)
    if ver_caller is None or ver_tmp is None or ver_caller != ver_tmp:
        return False
    if build_cwd is not None:
        ver_build = _run_cargo_version(cargo_bin, timeout_sec, cwd=build_cwd)
        if ver_build is None or ver_build != ver_caller:
            return False
    return True


def _validate_explicit_cargo_env() -> Path | None:
    """Resolve an explicit `CARGO` override or fail closed on invalid paths."""
    env_cargo = os.environ.get("CARGO")
    if env_cargo is None:
        return None
    if not env_cargo:
        raise RuntimeError(
            "CARGO is empty; set CARGO to a runnable cargo binary or unset CARGO"
        )
    explicit_cargo = _resolve_executable_token(env_cargo)
    if explicit_cargo is None or not os.access(explicit_cargo, os.X_OK):
        raise RuntimeError(
            f"CARGO={env_cargo!r} does not point to a runnable cargo binary; "
            "pass a valid cargo or unset CARGO"
        )
    return explicit_cargo


def _is_runnable_cargo(cargo_bin: Path, timeout_sec: int) -> bool:
    """Return True when `cargo_bin` is executable and runs `--version`."""
    return (
        cargo_bin.is_file()
        and os.access(cargo_bin, os.X_OK)
        and not _is_rustup_proxy(cargo_bin)
        and _run_cargo_version(cargo_bin, timeout_sec) is not None
    )


def _resolve_cargo_for_rustc(
    rustc_bin: Path,
    sysroot: Path,
    probe_cwd: Path,
    timeout_sec: int,
    *,
    build_cwd: Path | None = None,
) -> Path | None:
    """Select a concrete `cargo` binary paired with `rustc_bin` / `sysroot`."""
    exe_name = "cargo.exe" if os.name == "nt" else "cargo"
    sysroot_cargo = sysroot / "bin" / exe_name
    sibling_cargo = rustc_bin.parent / exe_name
    has_sysroot_cargo = _is_runnable_cargo(
        sysroot_cargo, timeout_sec
    ) and _cargo_usable_in_cwd(
        sysroot_cargo, probe_cwd, timeout_sec, build_cwd=build_cwd
    )

    explicit_cargo = _validate_explicit_cargo_env()
    if explicit_cargo is not None:
        env_cargo = os.environ["CARGO"]
        if _is_rustup_proxy(explicit_cargo):
            if has_sysroot_cargo:
                return Path(os.path.abspath(sysroot_cargo))
            raise RuntimeError(
                f"CARGO={env_cargo!r} is a rustup proxy without a usable "
                f"sysroot cargo at {sysroot_cargo}"
            )
        if _cargo_usable_in_cwd(
            explicit_cargo, probe_cwd, timeout_sec, build_cwd=build_cwd
        ):
            return explicit_cargo
        # A cwd-sensitive wrapper (e.g. a directory-override `cargo` shim) may
        # run in the caller cwd while delegating to the toolchain sysroot.
        if (
            has_sysroot_cargo
            and _run_cargo_version(explicit_cargo, timeout_sec) is not None
        ):
            return Path(os.path.abspath(sysroot_cargo))
        raise RuntimeError(
            f"CARGO={env_cargo!r} does not point to a runnable cargo binary "
            "usable across working directories; pass a valid cargo or unset "
            "CARGO"
        )

    if has_sysroot_cargo:
        return Path(os.path.abspath(sysroot_cargo))
    if (
        sibling_cargo != sysroot_cargo
        and _is_runnable_cargo(sibling_cargo, timeout_sec)
        and _cargo_usable_in_cwd(
            sibling_cargo, probe_cwd, timeout_sec, build_cwd=build_cwd
        )
    ):
        return Path(os.path.abspath(sibling_cargo))

    which_cargo = shutil.which("cargo")
    if which_cargo:
        found = Path(os.path.abspath(which_cargo))
        if _is_runnable_cargo(found, timeout_sec) and _cargo_usable_in_cwd(
            found, probe_cwd, timeout_sec, build_cwd=build_cwd
        ):
            return found
    return None


def _is_runnable_rustc(rustc_bin: Path, timeout_sec: int) -> bool:
    """Return True when `rustc_bin -vV` executes and prints host metadata."""
    try:
        ver = subprocess.run(
            [str(rustc_bin), "--version", "--verbose"],
            capture_output=True,
            text=True,
            env=_sanitized_probe_env(),
            timeout=timeout_sec,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    return (
        ver.returncode == 0
        and "commit-hash:" in ver.stdout
        and "host:" in ver.stdout
    )


SUPPORTED_EXTRACT_HOST_TRIPLE = "x86_64-unknown-linux-gnu"
REQUIRED_EXTRACT_HOST_CFGS = frozenset(
    {
        'target_arch="x86_64"',
        'target_os="linux"',
        'target_pointer_width="64"',
        'target_endian="little"',
    }
)


def _is_supported_extract_host(
    rustc_bin: Path,
    host_triple: str,
    timeout_sec: int,
    cwd: Path | None = None,
) -> bool:
    """Return True iff `rustc_bin` targets `x86_64-unknown-linux-gnu`."""
    if host_triple != SUPPORTED_EXTRACT_HOST_TRIPLE:
        return False
    try:
        cfg = subprocess.run(
            [str(rustc_bin), "--print", "cfg"],
            capture_output=True,
            text=True,
            env=_sanitized_probe_env(),
            cwd=str(cwd) if cwd is not None else None,
            timeout=timeout_sec,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    if cfg.returncode != 0:
        return False
    cfg_lines = {line.strip() for line in cfg.stdout.splitlines()}
    return REQUIRED_EXTRACT_HOST_CFGS.issubset(cfg_lines)


def _probe_rustc_candidate(
    rustc_bin: Path,
    pinned_commit: str,
    timeout_sec: int,
    *,
    build_cwd: Path | None = None,
) -> tuple[Path, Path, str, str] | None:
    """Verify `rustc_bin` matches `pinned_commit` on x86_64-unknown-linux-gnu."""
    _assert_no_ambient_toolchain_configs(Path.cwd(), check_cargo_home=True)
    check_build_cwd = (
        build_cwd if (build_cwd is not None and build_cwd.is_dir()) else None
    )
    if check_build_cwd is not None:
        _assert_no_ambient_toolchain_configs(
            check_build_cwd, check_root_dot_cargo=True, check_cargo_home=True
        )
    resolved_rustc = Path(os.path.abspath(rustc_bin))
    if not resolved_rustc.is_file():
        return None
    caller_info = _query_rustc_info(resolved_rustc, timeout_sec)
    if caller_info is None:
        return None
    commit_hash, host_triple, sysroot = caller_info
    if commit_hash != pinned_commit or not _is_supported_extract_host(
        resolved_rustc, host_triple, timeout_sec
    ):
        return None

    sysroot_path = Path(sysroot)
    lib_dir = sysroot_path / "lib"
    rustlib_dir = sysroot_path / "lib" / "rustlib" / host_triple / "lib"
    if not lib_dir.is_dir() or not rustlib_dir.is_dir():
        return None
    has_sysroot_driver = any(
        p.name.startswith("librustc_driver") and p.is_file()
        for p in lib_dir.iterdir()
    )
    # Base `rustc` ships `<sysroot>/lib/librustc_driver*` even without the
    # `rustc-dev` (`rustc_private`) component. Check target `rustlib` for both
    # `librustc_driver*` and `librustc_middle*` metadata/libs.
    has_rustlib_driver = any(
        p.name.startswith("librustc_driver") and p.is_file()
        for p in rustlib_dir.iterdir()
    )
    has_rustlib_middle = any(
        p.name.startswith("librustc_middle") and p.is_file()
        for p in rustlib_dir.iterdir()
    )
    if not (has_sysroot_driver and has_rustlib_driver and has_rustlib_middle):
        return None

    with tempfile.TemporaryDirectory(prefix="anneal-rustc-probe-") as probe_tmp:
        probe_cwd = Path(probe_tmp)
        _assert_no_ambient_toolchain_configs(probe_cwd, check_cargo_home=True)
        probe_dirs = [probe_cwd]
        if check_build_cwd is not None:
            probe_dirs.append(check_build_cwd)
        if _is_rustup_proxy(resolved_rustc):
            needs_sysroot_rustc = True
        else:
            needs_sysroot_rustc = False
            for d in probe_dirs:
                dir_info = _query_rustc_info(resolved_rustc, timeout_sec, cwd=d)
                if (
                    dir_info is None
                    or dir_info[0] != commit_hash
                    or dir_info[1] != host_triple
                    or dir_info[2] != sysroot
                    or not _is_supported_extract_host(
                        resolved_rustc, host_triple, timeout_sec, cwd=d
                    )
                ):
                    needs_sysroot_rustc = True
                    break
        if needs_sysroot_rustc:
            rustc_exe = "rustc.exe" if os.name == "nt" else "rustc"
            sysroot_rustc = sysroot_path / "bin" / rustc_exe
            if not sysroot_rustc.is_file():
                return None
            for d in probe_dirs:
                sr_info = _query_rustc_info(sysroot_rustc, timeout_sec, cwd=d)
                if (
                    sr_info is None
                    or sr_info[0] != pinned_commit
                    or sr_info[1] != host_triple
                    or sr_info[2] != sysroot
                    or not _is_supported_extract_host(
                        sysroot_rustc, host_triple, timeout_sec, cwd=d
                    )
                ):
                    return None
            resolved_rustc = Path(os.path.abspath(sysroot_rustc))

        cargo_bin = _resolve_cargo_for_rustc(
            resolved_rustc,
            sysroot_path,
            probe_cwd,
            timeout_sec,
            build_cwd=check_build_cwd,
        )
        if cargo_bin is None:
            return None
        return resolved_rustc, cargo_bin, sysroot, host_triple


def _resolve_extract_toolchain(
    anneal_root: Path,
    explicit_rustc: str | Path | None,
    timeout_sec: int,
) -> tuple[Path, Path, str, str] | None:
    """Resolve the pinned nightly `rustc` with `rustc-dev` and `cargo`."""
    _assert_no_ambient_toolchain_configs(
        anneal_root, check_root_dot_cargo=True, check_cargo_home=True
    )
    _assert_no_ambient_toolchain_configs(Path.cwd(), check_cargo_home=True)
    _validate_explicit_cargo_env()
    pinned_commit = _read_pinned_compiler_commit(anneal_root)
    if explicit_rustc is not None:
        explicit_cand = _resolve_executable_token(explicit_rustc)
        if explicit_cand is None:
            return None
        return _probe_rustc_candidate(
            explicit_cand, pinned_commit, timeout_sec, build_cwd=anneal_root
        )

    env_rustc = os.environ.get("RUSTC")
    if env_rustc is not None:
        if not env_rustc:
            raise RuntimeError(
                "RUSTC is empty; set RUSTC to a runnable pinned nightly "
                "rustc or unset RUSTC"
            )
        env_cand = _resolve_executable_token(env_rustc)
        if env_cand is None or not _is_runnable_rustc(env_cand, timeout_sec):
            raise RuntimeError(
                f"RUSTC={env_rustc!r} does not point to a runnable rustc "
                "binary; pass a valid rustc or unset RUSTC"
            )
        resolved = _probe_rustc_candidate(
            env_cand, pinned_commit, timeout_sec, build_cwd=anneal_root
        )
        if resolved is None:
            raise RuntimeError(
                f"RUSTC={env_rustc!r} is not the pinned nightly rustc "
                f"({pinned_commit}) on an x86_64-unknown-linux-gnu host with "
                "rustc-dev artifacts and cargo; pass a valid rustc or unset RUSTC"
            )
        return resolved

    which_rustc = shutil.which("rustc")
    if which_rustc:
        cand = Path(os.path.abspath(which_rustc))
        resolved = _probe_rustc_candidate(
            cand, pinned_commit, timeout_sec, build_cwd=anneal_root
        )
        if resolved is not None:
            return resolved
    return None


def _add_unique_path(paths: list[Path], cand: Path) -> None:
    resolved = Path(os.path.abspath(cand))
    if resolved not in paths:
        paths.append(resolved)


def _parse_cargo_json_artifacts(
    stdout: str,
    extern_rlibs: dict[str, Path],
    deps_dirs: list[Path] | None = None,
) -> tuple[Path | None, Path | None]:
    """Extract direct-dep `.rlib` paths, `deps` dirs, and executables."""
    capture_bin: Path | None = None
    unit_bin: Path | None = None
    for line in stdout.splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        if msg.get("reason") != "compiler-artifact":
            continue
        target = msg.get("target", {})
        name = target.get("name")
        kinds = target.get("kind", [])
        is_test = bool(msg.get("profile", {}).get("test"))
        filenames = msg.get("filenames")
        if isinstance(filenames, list) and deps_dirs is not None:
            for fname in filenames:
                if not isinstance(fname, str) or not fname:
                    continue
                fpath = Path(os.path.abspath(fname))
                if fpath.parent.name == "deps":
                    _add_unique_path(deps_dirs, fpath.parent)
        if name in EXTRACT_DIRECT_DEPS and not is_test:
            for fname in filenames if isinstance(filenames, list) else []:
                if isinstance(fname, str) and fname.endswith(".rlib"):
                    rpath = Path(os.path.abspath(fname))
                    extern_rlibs[name] = rpath
                    if deps_dirs is not None:
                        _add_unique_path(deps_dirs, rpath.parent)
                    break
        elif name in ("anneal-rustc-capture", "anneal_rustc_capture"):
            exe = msg.get("executable")
            if exe:
                exe_path = Path(os.path.abspath(exe))
                if deps_dirs is not None:
                    if exe_path.parent.name == "deps":
                        _add_unique_path(deps_dirs, exe_path.parent)
                    elif (exe_path.parent / "deps").is_dir():
                        _add_unique_path(deps_dirs, exe_path.parent / "deps")
                if "lib" in kinds and is_test:
                    unit_bin = exe_path
                elif "bin" in kinds and not is_test:
                    capture_bin = exe_path
    return capture_bin, unit_bin


def _build_extract_baseline(
    *,
    anneal_root: Path,
    rustc_bin: Path,
    cargo_bin: Path,
    sysroot: str,
    host_triple: str,
    base_target_dir: Path,
    need_capture: bool,
    need_unit: bool,
    timeout_sec: int,
) -> tuple[Path | None, Path | None, tuple[Path, ...], dict[str, Path]]:
    """Build unmodified `anneal-rustc-capture` bin/lib-tests and dep rlibs."""
    _assert_no_ambient_toolchain_configs(
        anneal_root, check_root_dot_cargo=True, check_cargo_home=True
    )
    base_target_dir.mkdir(parents=True, exist_ok=True)
    env = _extract_subprocess_env(
        rustc_bin, sysroot, base_target_dir, host_triple, cargo_cwd=anneal_root
    )
    manifest_path = anneal_root / "Cargo.toml"
    build_timeout = max(timeout_sec, 180)
    extern_rlibs: dict[str, Path] = {}
    deps_dirs: list[Path] = []
    capture_bin: Path | None = None
    unit_bin: Path | None = None

    if need_unit:
        try:
            proc = subprocess.run(
                [
                    str(cargo_bin),
                    "test",
                    "--locked",
                    "--offline",
                    "--no-run",
                    "--manifest-path",
                    str(manifest_path),
                    "-p",
                    "anneal-rustc-capture",
                    "--lib",
                    "--target",
                    host_triple,
                    "--config",
                    'profile.dev.panic="unwind"',
                    "--target-dir",
                    str(base_target_dir),
                    "--message-format=json",
                ],
                capture_output=True,
                text=True,
                env=env,
                cwd=str(anneal_root),
                timeout=build_timeout,
            )
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(
                "baseline anneal-rustc-capture lib-test build timed out after "
                f"{build_timeout}s"
            ) from exc
        except OSError as exc:
            raise RuntimeError(
                "failed to execute cargo for baseline anneal-rustc-capture "
                f"lib-test build: {exc}"
            ) from exc
        if proc.returncode != 0:
            raise RuntimeError(
                "baseline anneal-rustc-capture lib-test build failed:\n"
                f"{proc.stderr[-1000:]}"
            )
        _, parsed_unit = _parse_cargo_json_artifacts(
            proc.stdout, extern_rlibs, deps_dirs
        )
        unit_bin = parsed_unit
        if unit_bin is None or not unit_bin.is_file():
            raise RuntimeError(
                "baseline cargo test --lib produced no test executable"
            )

    if need_capture:
        try:
            proc = subprocess.run(
                [
                    str(cargo_bin),
                    "build",
                    "--locked",
                    "--offline",
                    "--manifest-path",
                    str(manifest_path),
                    "-p",
                    "anneal-rustc-capture",
                    "--bin",
                    "anneal-rustc-capture",
                    "--target",
                    host_triple,
                    "--config",
                    'profile.dev.panic="unwind"',
                    "--target-dir",
                    str(base_target_dir),
                    "--message-format=json",
                ],
                capture_output=True,
                text=True,
                env=env,
                cwd=str(anneal_root),
                timeout=build_timeout,
            )
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(
                "baseline anneal-rustc-capture binary build timed out after "
                f"{build_timeout}s"
            ) from exc
        except OSError as exc:
            raise RuntimeError(
                "failed to execute cargo for baseline anneal-rustc-capture "
                f"binary build: {exc}"
            ) from exc
        if proc.returncode != 0:
            raise RuntimeError(
                "baseline anneal-rustc-capture binary build failed:\n"
                f"{proc.stderr[-1000:]}"
            )
        parsed_cap, _ = _parse_cargo_json_artifacts(
            proc.stdout, extern_rlibs, deps_dirs
        )
        capture_bin = parsed_cap
        if capture_bin is None or not capture_bin.is_file():
            raise RuntimeError(
                "baseline cargo build --bin produced no capture executable"
            )

    missing_deps = [d for d in EXTRACT_DIRECT_DEPS if d not in extern_rlibs]
    if missing_deps:
        raise RuntimeError(
            f"baseline cargo build missing direct dep rlibs: {missing_deps}"
        )
    host_deps_dir = Path(os.path.abspath(base_target_dir / "debug" / "deps"))
    if host_deps_dir.is_dir():
        _add_unique_path(deps_dirs, host_deps_dir)
    if not deps_dirs:
        _add_unique_path(deps_dirs, host_deps_dir)
    return capture_bin, unit_bin, tuple(deps_dirs), extern_rlibs


def _extract_diag_text(parsed: dict[str, object] | None) -> str:
    """Flatten top-level diagnostics and per-item unsupported reasons."""
    if not isinstance(parsed, dict):
        return ""
    parts: list[str] = []
    diags = parsed.get("diagnostics")
    if isinstance(diags, list):
        parts.extend(str(d) for d in diags)
    unsup = parsed.get("unsupported")
    if isinstance(unsup, list):
        for item in unsup:
            if isinstance(item, dict) and "reason" in item:
                parts.append(str(item["reason"]))
    return "\n".join(parts)


def _run_extract_capture(
    capture_bin: Path,
    source_text: str,
    *,
    capture_scope: str,
    select_root: str,
    instantiate_json: str,
    allow_unstable_features: tuple[str, ...] = (),
    allow_foreign_exports: bool = False,
    stdlib_crate: str = "",
    panic_strategy: str = "",
    exclude_traits: tuple[str, ...] = (),
    work_dir: Path,
    tag: str,
    sysroot: str,
    host_triple: str,
    env: dict[str, str],
    timeout_sec: int,
) -> tuple[int, dict[str, object] | None, str]:
    """Run `anneal-rustc-capture capture` on an isolated temporary crate."""
    src_file = work_dir / f"{tag}_lib.rs"
    src_file.write_text(source_text, encoding="utf-8")
    out_dir = work_dir / f"{tag}_out"
    crate_name = stdlib_crate or "demo"
    cmd = [
        str(capture_bin),
        "capture",
        "--crate-root",
        str(src_file),
        "--crate-name",
        crate_name,
        "--edition",
        "2024",
        "--target",
        host_triple,
        "--out-dir",
        str(out_dir),
        "--sysroot",
        sysroot,
        "--source-file",
        str(src_file),
    ]
    if stdlib_crate:
        cmd.extend(["--stdlib-crate", stdlib_crate])
    if allow_foreign_exports:
        cmd.append("--allow-foreign-exports")
    if panic_strategy:
        cmd.extend(["--panic", panic_strategy])
    for feat in allow_unstable_features:
        cmd.extend(["--allow-unstable-feature", feat])
    for trait_path in exclude_traits:
        cmd.extend(["--exclude-trait", trait_path])
    if capture_scope == "crate":
        cmd.extend(["--scope", "crate"])
    elif capture_scope == "instantiate":
        cmd.extend(["--instantiate", instantiate_json])
    else:
        cmd.extend(["--select", select_root])

    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            env=env,
            cwd=str(work_dir),
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        return -1, None, f"capture timed out after {timeout_sec}s"
    except OSError as exc:
        return -1, None, f"capture launch failed: {exc}"

    parsed: dict[str, object] | None = None
    for line in reversed(proc.stdout.splitlines()):
        stripped = line.strip()
        if stripped.startswith("{"):
            try:
                obj = json.loads(stripped)
                if isinstance(obj, dict):
                    parsed = obj
                    break
            except json.JSONDecodeError:
                continue
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    return proc.returncode, parsed, combined


def _classify_lean_needle_capture(
    rc: int, parsed: dict[str, object] | None, needle: str
) -> str:
    """Classify a capture for a `mutant_lean_needle` extract guard.

    Returns `"present"` or `"absent"` for a successful capture whose
    Captured.lean does or does not contain `needle`, and `"failed"` when the
    capture did not succeed or its Captured.lean cannot be read.
    """
    if rc != 0 or not isinstance(parsed, dict) or parsed.get("status") != "captured":
        return "failed"
    lean_path = parsed.get("lean")
    if not isinstance(lean_path, str):
        return "failed"
    try:
        lean = Path(lean_path).read_text(encoding="utf-8")
    except OSError:
        return "failed"
    return "present" if needle in lean else "absent"


def _run_extract_unit_test(
    unit_bin: Path,
    test_name: str,
    *,
    work_dir: Path,
    env: dict[str, str],
    timeout_sec: int,
) -> tuple[int, str]:
    """Execute one exact Rust unit test from `anneal-rustc-capture`."""
    try:
        proc = subprocess.run(
            [str(unit_bin), "--exact", test_name, "--nocapture"],
            capture_output=True,
            text=True,
            env=env,
            cwd=str(work_dir),
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        return -1, f"unit test timed out after {timeout_sec}s"
    except OSError as exc:
        return -1, f"unit test launch failed: {exc}"
    return proc.returncode, (proc.stdout + "\n" + proc.stderr).strip()


def _copy_mutated_extract_src(
    anneal_root: Path,
    guard: ExtractGuard,
    mut_src_dir: Path,
) -> str | None:
    """Copy `trusted/rustc-capture/src/**/*.rs` and apply one guard mutation."""
    src_root = anneal_root / "trusted/rustc-capture/src"
    if src_root.is_symlink() or not src_root.is_dir():
        return f"source root {src_root} is missing or a symlink"
    mut_src_dir.mkdir(parents=True, exist_ok=True)
    try:
        target_rel = Path(guard.target_file).relative_to(
            "trusted/rustc-capture/src"
        )
    except ValueError:
        return (
            f"target file {guard.target_file} is outside "
            "trusted/rustc-capture/src"
        )
    found_target = False
    for dirpath, dirnames, filenames in os.walk(src_root, followlinks=False):
        dir_p = Path(dirpath)
        dirnames.sort()
        for dname in dirnames:
            dpath = dir_p / dname
            if dpath.is_symlink():
                return f"refusing symlinked directory under {src_root}: {dpath}"
        for fname in sorted(filenames):
            if not fname.endswith(".rs"):
                continue
            rs_file = dir_p / fname
            if rs_file.is_symlink() or not rs_file.is_file():
                return f"refusing non-regular source under {src_root}: {rs_file}"
            rel = rs_file.relative_to(src_root)
            text = rs_file.read_text(encoding="utf-8")
            if rel == target_rel:
                found_target = True
                try:
                    text = apply_single_guard_mutation(
                        text,
                        guard.anchor,
                        guard.replacement,
                        guard_id=guard.guard_id,
                    )
                except ValueError as exc:
                    return str(exc)
            dst = mut_src_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(text, encoding="utf-8")
    if not found_target:
        return f"target file {guard.target_file} not found under {src_root}"
    return None


def _compile_mutated_extract_unit(
    rustc_bin: Path,
    mut_src_dir: Path,
    out_bin: Path,
    *,
    host_triple: str,
    deps_dirs: tuple[Path, ...],
    extern_rlibs: dict[str, Path],
    sysroot: str,
    env: dict[str, str],
    timeout_sec: int,
) -> tuple[bool, str]:
    """Compile mutated `anneal-rustc-capture` lib unit tests directly."""
    cmd = [
        str(rustc_bin),
        "--crate-name",
        "anneal_rustc_capture",
        "--edition=2024",
        "--target",
        host_triple,
        "--test",
        "-C",
        "panic=unwind",
        "-C",
        "debuginfo=0",
    ]
    for d_dir in deps_dirs:
        cmd.extend(["-L", f"dependency={d_dir}"])
    for dep_name in EXTRACT_DIRECT_DEPS:
        cmd.extend(["--extern", f"{dep_name}={extern_rlibs[dep_name]}"])
    cmd.extend([
        "-L",
        f"native={Path(sysroot) / 'lib'}",
        "-C",
        f"link-arg=-Wl,-rpath,{Path(sysroot) / 'lib'}",
        str(mut_src_dir / "lib.rs"),
        "-o",
        str(out_bin),
    ])
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            env=env,
            cwd=str(out_bin.parent),
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        return False, f"mutated unit-test rustc timed out after {timeout_sec}s"
    if proc.returncode != 0:
        return False, (
            f"mutated unit-test build failed (rc={proc.returncode}): "
            f"{(proc.stdout + proc.stderr).strip()[:300]}"
        )
    return True, ""


def _compile_mutated_extract_capture(
    rustc_bin: Path,
    mut_src_dir: Path,
    tmp_path: Path,
    out_bin: Path,
    *,
    host_triple: str,
    deps_dirs: tuple[Path, ...],
    extern_rlibs: dict[str, Path],
    sysroot: str,
    env: dict[str, str],
    timeout_sec: int,
) -> tuple[bool, str]:
    """Compile mutated `anneal-rustc-capture` library + binary directly."""
    mut_rlib = tmp_path / "libanneal_rustc_capture.rlib"
    lib_cmd = [
        str(rustc_bin),
        "--crate-name",
        "anneal_rustc_capture",
        "--edition=2024",
        "--target",
        host_triple,
        "--crate-type",
        "lib",
        "-C",
        "panic=unwind",
        "-C",
        "debuginfo=0",
    ]
    for d_dir in deps_dirs:
        lib_cmd.extend(["-L", f"dependency={d_dir}"])
    for dep_name in EXTRACT_DIRECT_DEPS:
        lib_cmd.extend(["--extern", f"{dep_name}={extern_rlibs[dep_name]}"])
    lib_cmd.extend([str(mut_src_dir / "lib.rs"), "-o", str(mut_rlib)])

    try:
        lib_proc = subprocess.run(
            lib_cmd,
            capture_output=True,
            text=True,
            env=env,
            cwd=str(tmp_path),
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        return False, f"mutated lib rustc timed out after {timeout_sec}s"
    if lib_proc.returncode != 0:
        return False, (
            f"mutated lib build failed (rc={lib_proc.returncode}): "
            f"{(lib_proc.stdout + lib_proc.stderr).strip()[:300]}"
        )

    bin_cmd = [
        str(rustc_bin),
        "--crate-name",
        "anneal_rustc_capture",
        "--edition=2024",
        "--target",
        host_triple,
        "--crate-type",
        "bin",
        "-C",
        "panic=unwind",
        "-C",
        "debuginfo=0",
    ]
    for d_dir in deps_dirs:
        bin_cmd.extend(["-L", f"dependency={d_dir}"])
    bin_cmd.extend([
        "--extern",
        f"anneal_rustc_capture={mut_rlib}",
        "-L",
        f"native={Path(sysroot) / 'lib'}",
        "-C",
        f"link-arg=-Wl,-rpath,{Path(sysroot) / 'lib'}",
        str(mut_src_dir / "main.rs"),
        "-o",
        str(out_bin),
    ])
    try:
        bin_proc = subprocess.run(
            bin_cmd,
            capture_output=True,
            text=True,
            env=env,
            cwd=str(tmp_path),
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        return False, f"mutated bin rustc timed out after {timeout_sec}s"
    if bin_proc.returncode != 0:
        return False, (
            f"mutated bin build failed (rc={bin_proc.returncode}): "
            f"{(bin_proc.stdout + bin_proc.stderr).strip()[:300]}"
        )
    return True, ""


def _check_one_extract_guard(
    guard: ExtractGuard,
    *,
    anneal_root: Path,
    rustc_bin: Path,
    sysroot: str,
    host_triple: str,
    deps_dirs: tuple[Path, ...],
    extern_rlibs: dict[str, Path],
    timeout_sec: int,
) -> GuardResult:
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(
        prefix=f"anneal-gmut-{guard.guard_id}-"
    ) as tmp:
        tmp_path = Path(tmp)
        env = _extract_subprocess_env(
            rustc_bin, sysroot, tmp_path, host_triple
        )
        mut_src_dir = tmp_path / "src"
        mut_err = _copy_mutated_extract_src(anneal_root, guard, mut_src_dir)
        if mut_err is not None:
            return GuardResult(
                suite="extract_guards",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="ERROR",
                duration_sec=time.monotonic() - t0,
                detail=mut_err,
            )

        if guard.mode == "unit":
            mut_unit_bin = tmp_path / "mut_unit"
            ok, err = _compile_mutated_extract_unit(
                rustc_bin,
                mut_src_dir,
                mut_unit_bin,
                host_triple=host_triple,
                deps_dirs=deps_dirs,
                extern_rlibs=extern_rlibs,
                sysroot=sysroot,
                env=env,
                timeout_sec=timeout_sec,
            )
            if not ok:
                return GuardResult(
                    suite="extract_guards",
                    guard_id=guard.guard_id,
                    target_file=guard.target_file,
                    status="ERROR",
                    duration_sec=time.monotonic() - t0,
                    detail=err,
                )

            s_rc, s_out = _run_extract_unit_test(
                mut_unit_bin,
                guard.sanity_unit_test,
                work_dir=tmp_path,
                env=env,
                timeout_sec=timeout_sec,
            )
            if s_rc != 0 or "1 passed; 0 failed" not in s_out:
                return GuardResult(
                    suite="extract_guards",
                    guard_id=guard.guard_id,
                    target_file=guard.target_file,
                    status="ERROR",
                    duration_sec=time.monotonic() - t0,
                    detail=(
                        f"positive unit sanity {guard.sanity_unit_test} broke "
                        f"(rc={s_rc}): {s_out[:220]}"
                    ),
                )

            rc, out = _run_extract_unit_test(
                mut_unit_bin,
                guard.unit_test_name,
                work_dir=tmp_path,
                env=env,
                timeout_sec=timeout_sec,
            )
            if rc == 0 and "1 passed; 0 failed" in out:
                return GuardResult(
                    suite="extract_guards",
                    guard_id=guard.guard_id,
                    target_file=guard.target_file,
                    status="SURVIVED",
                    duration_sec=time.monotonic() - t0,
                    detail=f"unit test {guard.unit_test_name} still passed on mutant",
                )
            if (
                rc == 101
                and f"test {guard.unit_test_name} ... FAILED" in out
                and "0 passed; 1 failed" in out
            ):
                return GuardResult(
                    suite="extract_guards",
                    guard_id=guard.guard_id,
                    target_file=guard.target_file,
                    status="KILLED",
                    duration_sec=time.monotonic() - t0,
                    detail=f"unit test {guard.unit_test_name} failed as expected",
                )
            return GuardResult(
                suite="extract_guards",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="ERROR",
                duration_sec=time.monotonic() - t0,
                detail=f"unexpected unit-test outcome rc={rc}: {out[:240]}",
            )

        # mode == "capture"
        mut_cap_bin = tmp_path / "mut_capture"
        ok, err = _compile_mutated_extract_capture(
            rustc_bin,
            mut_src_dir,
            tmp_path,
            mut_cap_bin,
            host_triple=host_triple,
            deps_dirs=deps_dirs,
            extern_rlibs=extern_rlibs,
            sysroot=sysroot,
            env=env,
            timeout_sec=timeout_sec,
        )
        if not ok:
            return GuardResult(
                suite="extract_guards",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="ERROR",
                duration_sec=time.monotonic() - t0,
                detail=err,
            )

        sanity_scope = "crate" if guard.capture_scope == "crate" else "select"
        sanity_source = EXTRACT_POSITIVE_SANITY_SOURCE
        sanity_exclude: tuple[str, ...] = ()
        if guard.exclude_traits:
            sanity_scope = "crate"
            sanity_source = EXCLUDE_TRAIT_POSITIVE_SANITY_SOURCE
            sanity_exclude = EXCLUDE_TRAIT_POSITIVE_SANITY_TRAITS
        s_rc, s_parsed, s_out = _run_extract_capture(
            mut_cap_bin,
            sanity_source,
            capture_scope=sanity_scope,
            select_root="selected",
            instantiate_json="",
            exclude_traits=sanity_exclude,
            work_dir=tmp_path,
            tag="sanity",
            sysroot=sysroot,
            host_triple=host_triple,
            env=env,
            timeout_sec=timeout_sec,
        )
        if (
            s_rc != 0
            or not isinstance(s_parsed, dict)
            or s_parsed.get("status") != "captured"
        ):
            return GuardResult(
                suite="extract_guards",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="ERROR",
                duration_sec=time.monotonic() - t0,
                detail=(
                    f"positive capture sanity broke on mutant "
                    f"(rc={s_rc}, parsed={s_parsed!r}): {s_out[:200]}"
                ),
            )

        rc, parsed, out = _run_extract_capture(
            mut_cap_bin,
            guard.negative_source,
            capture_scope=guard.capture_scope,
            select_root=guard.select_root,
            instantiate_json=guard.instantiate_json,
            allow_unstable_features=guard.allow_unstable_features,
            allow_foreign_exports=guard.allow_foreign_exports,
            stdlib_crate=guard.stdlib_crate,
            panic_strategy=guard.panic_strategy,
            exclude_traits=guard.exclude_traits,
            work_dir=tmp_path,
            tag="neg",
            sysroot=sysroot,
            host_triple=host_triple,
            env=env,
            timeout_sec=timeout_sec,
        )
        status_field = parsed.get("status") if isinstance(parsed, dict) else None
        if guard.mutant_lean_needle:
            verdict = _classify_lean_needle_capture(
                rc, parsed, guard.mutant_lean_needle
            )
            return GuardResult(
                suite="extract_guards",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status={"present": "KILLED", "absent": "SURVIVED"}.get(
                    verdict, "ERROR"
                ),
                duration_sec=time.monotonic() - t0,
                detail=(
                    f"mutant capture {verdict} for Captured.lean needle "
                    f"{guard.mutant_lean_needle!r} (rc={rc}, "
                    f"status={status_field!r}): {out[:160]}"
                ),
            )
        if rc == 0 and status_field == "captured":
            return GuardResult(
                suite="extract_guards",
                guard_id=guard.guard_id,
                target_file=guard.target_file,
                status="KILLED",
                duration_sec=time.monotonic() - t0,
                detail="negative capture witness flipped from unsupported to captured",
            )
        if rc == 1 and status_field == guard.expected_baseline_status:
            diag_text = (
                out
                if status_field == "compiler_failed"
                else _extract_diag_text(parsed)
            )
            if (
                not guard.expected_baseline_diagnostic
                or guard.expected_baseline_diagnostic in diag_text
            ):
                return GuardResult(
                    suite="extract_guards",
                    guard_id=guard.guard_id,
                    target_file=guard.target_file,
                    status="SURVIVED",
                    duration_sec=time.monotonic() - t0,
                    detail=(
                        "mutant still rejected witness: "
                        f"{diag_text[:200]!r}"
                    ),
                )
        if (
            guard.allow_downstream_fallback
            and rc == 1
            and status_field == "unsupported"
        ):
            fallback_diag = _extract_diag_text(parsed)
            if (
                (
                    not guard.expected_baseline_diagnostic
                    or guard.expected_baseline_diagnostic not in fallback_diag
                )
                and guard.expected_fallback_diagnostic
                and guard.expected_fallback_diagnostic in fallback_diag
            ):
                return GuardResult(
                    suite="extract_guards",
                    guard_id=guard.guard_id,
                    target_file=guard.target_file,
                    status="KILLED",
                    duration_sec=time.monotonic() - t0,
                    detail=(
                        "precedence guard bypassed; fell through to downstream "
                        f"refusal: {fallback_diag[:160]!r}"
                    ),
                )
        return GuardResult(
            suite="extract_guards",
            guard_id=guard.guard_id,
            target_file=guard.target_file,
            status="ERROR",
            duration_sec=time.monotonic() - t0,
            detail=(
                f"unexpected capture result rc={rc} status={status_field!r} "
                f"out={out[:220]}"
            ),
        )


FORBIDDEN_FIXTURE_TOKENS_RE = re.compile(
    r"\b(?:sorry|admit|native_decide|ofReduceBool|axiom|unsafe)\b"
)
LEAN_CHAR_LIT_RE = re.compile(
    r"'(?:[^'\\\r\n]|\\(?:[\\\"'ntr0]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}))'"
)
LEAN_IMPORT_HEADER_RE = re.compile(
    r"(?:^|(?<=[\s;]))(?:(?:public|meta)\s+)*"
    r"import(?![A-Za-z0-9_'!?»])(?:\s+all(?![A-Za-z0-9_'!?»]))?"
)
_LEAN_MOD_SEGMENT_PATTERN = r"(?:«[^»\r\n]+»|[A-Za-z_][A-Za-z0-9_'!?]*)"
LEAN_IDENT_RE = re.compile(
    rf"{_LEAN_MOD_SEGMENT_PATTERN}(?:\.{_LEAN_MOD_SEGMENT_PATTERN})*"
)
_LEAN_QUOTED_SEG_RE = re.compile(r"«([^»\r\n]+)»")
LEAN_IMPORT_STOP_KEYWORDS = frozenset({
    "prelude",
    "module",
    "public",
    "meta",
    "import",
    "all",
    "theorem",
    "def",
    "lemma",
    "abbrev",
    "opaque",
    "axiom",
    "inductive",
    "structure",
    "class",
    "instance",
    "example",
    "namespace",
    "section",
    "end",
    "open",
    "export",
    "variable",
    "universe",
    "set_option",
    "attribute",
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "deriving",
    "initialize",
    "builtin_initialize",
    "macro",
    "macro_rules",
    "syntax",
    "elab",
    "elab_rules",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "mutual",
    "reducible",
    "scoped",
    "local",
    "sorry",
    "admit",
    "native_decide",
    "ofReduceBool",
    "run_cmd",
    "eval",
    "check",
    "print",
    "reduce",
    "guard_msgs",
    "unseal",
    "seal",
    "irreducible_def",
})


_BARREL_ALLOWED_LINE_RE = re.compile(
    r"^(?:module|prelude|(?:public\s+)?import\s+"
    r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)$"
)


def _strip_lean_comments_only(text: str) -> str:
    """Strip Lean line and nested block comments while preserving newlines.

    Unlike `_strip_lean_comments_and_strings`, string and char literals are not
    stripped so they cannot conceal content in declaration-free barrels. Raises
    `ValueError` on an unclosed block comment.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    out.append(" ")
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    if block_depth > 0:
        raise ValueError("unclosed Lean block comment")
    return "".join(out)


def _validate_declaration_free_barrel(text: str, module_name: str) -> list[str]:
    """Verify a barrel module contains only headers, imports, and comments."""
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    try:
        stripped = _strip_lean_comments_only(normalized)
    except ValueError as exc:
        return [f"{module_name}: {exc}"]
    errors: list[str] = []
    import_count = 0
    for lineno, raw_line in enumerate(stripped.splitlines(), start=1):
        line = raw_line.strip()
        if not line:
            continue
        if not _BARREL_ALLOWED_LINE_RE.match(line):
            errors.append(
                f"{module_name}:{lineno}: non-barrel statement forbidden in "
                f"declaration-free barrel: {line!r}"
            )
            continue
        if re.match(r"^(?:public\s+)?import\s+", line):
            import_count += 1
    if import_count == 0 and not errors:
        errors.append(
            f"{module_name}: declaration-free barrel must contain at least one "
            "import directive"
        )
    return errors


def _strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean comments, string literals, and char literals for linting."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    out.append(" ")
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                if text[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if ch == '"':
                in_str = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "r" and (
            i == 0
            or not (text[i - 1].isalnum() or text[i - 1] in ("_", "'", "»"))
        ):
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                close_seq = '"' + ("#" * (j - (i + 1)))
                k = j + 1
                while k < n:
                    if text.startswith(close_seq, k):
                        out.append(" ")
                        i = k + len(close_seq)
                        break
                    if text[k] == "\n":
                        out.append("\n")
                    k += 1
                else:
                    i = n
                continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if ch == "'" and (
            i == 0 or not (text[i - 1].isalnum() or text[i - 1] in ("_", "'"))
        ):
            m_char = LEAN_CHAR_LIT_RE.match(text, i)
            if m_char is not None:
                out.append(" ")
                i = m_char.end()
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _find_forbidden_fixture_tokens(text: str) -> list[str]:
    cleaned = _strip_lean_comments_and_strings(text)
    return sorted(set(FORBIDDEN_FIXTURE_TOKENS_RE.findall(cleaned)))


def _normalize_lean_module_token(raw_tok: str) -> str:
    """Strip Lean guillemet quotes (`«...»`) from module name segments."""
    return _LEAN_QUOTED_SEG_RE.sub(r"\1", raw_tok)


def _extract_lean_imports(text: str) -> list[str]:
    """Extract imported Lean modules across multiline/`public`/`meta`/`all`.

    Parses both plain identifiers and guillemet-quoted (`«...»`) hierarchical
    segments and raises `ValueError` fail-closed if an `import` clause contains
    an unrecognized or unclosed token.
    """
    cleaned = _strip_lean_comments_and_strings(text)
    cleaned = cleaned.replace("\r\n", "\n").replace("\r", "\n")
    imports: list[str] = []
    n = len(cleaned)
    pos = 0
    while pos < n:
        m = LEAN_IMPORT_HEADER_RE.search(cleaned, pos)
        if m is None:
            break
        cur = m.end()
        pos = cur
        if cur >= n or not cleaned[cur].isspace():
            raise ValueError(
                f"unrecognized Lean import syntax near "
                f"{cleaned[m.start():m.end() + 24]!r}"
            )
        parsed_any = False
        while True:
            while cur < n and cleaned[cur].isspace():
                cur += 1
            if cur >= n or cleaned[cur] == ";":
                break
            if parsed_any and cleaned[cur] in ("#", "@"):
                break
            tok = LEAN_IDENT_RE.match(cleaned, cur)
            if tok is None:
                raise ValueError(
                    f"unrecognized Lean import token near {cleaned[cur:cur + 40]!r}"
                )
            raw_mod = tok.group(0)
            end = tok.end()
            if end < n and not (
                cleaned[end].isspace() or cleaned[end] == ";"
            ):
                raise ValueError(
                    f"unrecognized Lean import token near {cleaned[cur:end + 24]!r}"
                )
            if (
                "." not in raw_mod
                and "«" not in raw_mod
                and raw_mod in LEAN_IMPORT_STOP_KEYWORDS
            ):
                break
            imports.append(_normalize_lean_module_token(raw_mod))
            parsed_any = True
            pos = end
            cur = end
        if not parsed_any:
            raise ValueError(
                f"import clause yielded no module name near "
                f"{cleaned[m.start():m.start() + 40]!r}"
            )
    return imports


def _compute_true_semantics_downstream(
    trusted_lean_dir: Path,
) -> dict[str, set[str]]:
    """Compute true transitive downstream closure across `BASELINE_SEMANTICS_MODULES`."""
    sem_set = set(BASELINE_SEMANTICS_MODULES)
    direct_importers: dict[str, set[str]] = {
        m: set() for m in BASELINE_SEMANTICS_MODULES
    }
    for mod in BASELINE_SEMANTICS_MODULES:
        mod_path = trusted_lean_dir / f"{mod}.lean"
        if not mod_path.is_file():
            continue
        for mod_tok in _extract_lean_imports(
            mod_path.read_text(encoding="utf-8")
        ):
            imp = mod_tok.replace(".", "/")
            if imp in sem_set:
                direct_importers[imp].add(mod)
    closure: dict[str, set[str]] = {}
    for mod in BASELINE_SEMANTICS_MODULES:
        visited = {mod}
        stack = [mod]
        while stack:
            cur = stack.pop()
            for nxt in direct_importers.get(cur, ()):
                if nxt not in visited:
                    visited.add(nxt)
                    stack.append(nxt)
        closure[mod] = visited
    return closure


def _collect_fixture_semantics_imports(
    fixtures_dir: Path,
    mod: str,
    cache: dict[str, set[str]],
) -> set[str]:
    """Return all `Trusted/MirSemantics/*` modules transitively imported."""
    if mod in cache:
        return cache[mod]
    sem_set = set(BASELINE_SEMANTICS_MODULES)
    found: set[str] = set()
    cache[mod] = found
    path = fixtures_dir / f"{mod}.lean"
    if not path.is_file():
        return found
    for mod_tok in _extract_lean_imports(path.read_text(encoding="utf-8")):
        imp_slash = mod_tok.replace(".", "/")
        if imp_slash in sem_set:
            found.add(imp_slash)
        elif (fixtures_dir / f"{imp_slash}.lean").is_file():
            found.update(
                _collect_fixture_semantics_imports(
                    fixtures_dir, imp_slash, cache
                )
            )
    cache[mod] = found
    return found


def validate_catalog_invariants(
    anneal_root: Path,
    *,
    lean_only: bool = False,
) -> list[str]:
    """Check static catalog invariants without invoking Lean or rustc.

    When `lean_only` is True (used by `ci-core` Lean-only sandboxes that omit
    `trusted/rustc-capture/src/`), metadata invariants across all four suites
    and source anchors across the three Lean suites are checked without reading
    `trusted/rustc-capture/src/**/*.rs`.

    Returns a list of error strings (empty when all invariants hold).
    """
    errors: list[str] = _validate_guard_shards_dir(GUARD_SHARDS_DIR)
    if not errors:
        try:
            _load_guard_catalog(GUARD_SHARDS_DIR)
        except ValueError as exc:
            errors.append(str(exc))
    root_shards_dir = anneal_root / "ci/guard_mutation"
    if root_shards_dir.is_symlink() or (
        root_shards_dir.exists()
        and root_shards_dir.resolve() != GUARD_SHARDS_DIR
    ):
        root_dir_errors = _validate_guard_shards_dir(root_shards_dir)
        if root_dir_errors:
            errors.extend(root_dir_errors)
        else:
            try:
                _load_guard_catalog(root_shards_dir)
            except ValueError as exc:
                errors.append(str(exc))
    seen_ids: set[str] = set()
    fixtures_dir = anneal_root / "ci/fixtures/guard_mutation"
    trusted_lean_dir = anneal_root / "trusted/lean"
    semantics_dir = trusted_lean_dir / "Trusted/MirSemantics"
    if semantics_dir.is_dir():
        discovered_sem = {
            f"Trusted/MirSemantics/{p.relative_to(semantics_dir).with_suffix('').as_posix()}"
            for p in semantics_dir.rglob("*.lean")
        }
        overlap = set(SEMANTICS_MODULES) & set(NON_GUARD_SEMANTICS_MODULES)
        if overlap:
            errors.append(
                "SEMANTICS_MODULES and NON_GUARD_SEMANTICS_MODULES overlap: "
                f"{sorted(overlap)}"
            )
        missing_exclusions = (
            set(NON_GUARD_SEMANTICS_MODULES) - discovered_sem
        )
        if missing_exclusions:
            errors.append(
                "NON_GUARD_SEMANTICS_MODULES references missing file(s): "
                f"{sorted(missing_exclusions)}"
            )
        uncovered_dir_mods = (
            discovered_sem
            - set(SEMANTICS_MODULES)
            - set(NON_GUARD_SEMANTICS_MODULES)
        )
        if uncovered_dir_mods:
            errors.append(
                "Trusted/MirSemantics/ has modules outside SEMANTICS_MODULES "
                f"and NON_GUARD_SEMANTICS_MODULES: {sorted(uncovered_dir_mods)}"
            )
        unlisted_barrels = (
            set(BARREL_SEMANTICS_MODULES) - set(NON_GUARD_SEMANTICS_MODULES)
        )
        if unlisted_barrels:
            errors.append(
                "BARREL_SEMANTICS_MODULES must be a subset of "
                f"NON_GUARD_SEMANTICS_MODULES: {sorted(unlisted_barrels)}"
            )
        for barrel_mod in BARREL_SEMANTICS_MODULES:
            barrel_path = trusted_lean_dir / f"{barrel_mod}.lean"
            if not barrel_path.is_file() or barrel_path.is_symlink():
                errors.append(
                    f"BARREL_SEMANTICS_MODULES missing regular file: "
                    f"{barrel_path}"
                )
            else:
                errors.extend(
                    _validate_declaration_free_barrel(
                        barrel_path.read_text(encoding="utf-8"), barrel_mod
                    )
                )
    if len(BASELINE_SEMANTICS_MODULES) != len(set(BASELINE_SEMANTICS_MODULES)):
        errors.append(
            "BASELINE_SEMANTICS_MODULES contains duplicate entries"
        )
    expected_baseline = set(SEMANTICS_MODULES) | set(BARREL_SEMANTICS_MODULES)
    actual_baseline = set(BASELINE_SEMANTICS_MODULES)
    if actual_baseline != expected_baseline:
        missing_base = sorted(expected_baseline - actual_baseline)
        extra_base = sorted(actual_baseline - expected_baseline)
        errors.append(
            "BASELINE_SEMANTICS_MODULES must equal SEMANTICS_MODULES | "
            f"BARREL_SEMANTICS_MODULES (missing={missing_base}, "
            f"extra={extra_base})"
        )
    baseline_idx = {
        mod: idx for idx, mod in enumerate(BASELINE_SEMANTICS_MODULES)
    }
    for idx, mod in enumerate(BASELINE_SEMANTICS_MODULES):
        mod_path = trusted_lean_dir / f"{mod}.lean"
        if not mod_path.is_file():
            continue
        for mod_tok in _extract_lean_imports(
            mod_path.read_text(encoding="utf-8")
        ):
            imp = mod_tok.replace(".", "/")
            imp_idx = baseline_idx.get(imp)
            if imp_idx is not None and imp_idx >= idx:
                errors.append(
                    "BASELINE_SEMANTICS_MODULES is not topologically ordered: "
                    f"{mod} (index {idx}) imports {imp} (index {imp_idx})"
                )
    try:
        true_downstream = _compute_true_semantics_downstream(trusted_lean_dir)
    except ValueError as exc:
        errors.append(str(exc))
        true_downstream = {}
    fixture_import_cache: dict[str, set[str]] = {}
    checked_fixture_files: set[Path] = set()
    for helper in FIXTURE_HELPERS_END_TO_END:
        hp = fixtures_dir / f"{helper}.lean"
        if hp.is_file():
            checked_fixture_files.add(hp)
            bad_toks = _find_forbidden_fixture_tokens(
                hp.read_text(encoding="utf-8")
            )
            if bad_toks:
                errors.append(
                    f"{helper}.lean: forbidden fixture tokens {bad_toks}"
                )

    for guard in MIR_SEMANTICS_GUARDS:
        if guard.guard_id in seen_ids:
            errors.append(f"duplicate guard_id: {guard.guard_id}")
        seen_ids.add(guard.guard_id)
        if guard.target_module not in SEMANTICS_DOWNSTREAM:
            errors.append(
                f"{guard.guard_id}: unknown target_module {guard.target_module}"
            )
        target_path = anneal_root / guard.target_file
        if not target_path.is_file():
            errors.append(f"{guard.guard_id}: missing target_file {target_path}")
        else:
            text = target_path.read_text(encoding="utf-8")
            try:
                apply_single_guard_mutation(
                    text, guard.anchor, guard.replacement, guard_id=guard.guard_id
                )
            except ValueError as exc:
                errors.append(str(exc))
        fixture_path = fixtures_dir / f"{guard.fixture_module}.lean"
        if not fixture_path.is_file():
            errors.append(
                f"{guard.guard_id}: missing fixture_module {fixture_path}"
            )
        else:
            ftext = fixture_path.read_text(encoding="utf-8")
            if fixture_path not in checked_fixture_files:
                checked_fixture_files.add(fixture_path)
                bad_toks = _find_forbidden_fixture_tokens(ftext)
                if bad_toks:
                    errors.append(
                        f"{guard.fixture_module}.lean: forbidden fixture "
                        f"tokens {bad_toks}"
                    )
            try:
                find_theorem_line_span(ftext, guard.theorem_name)
            except ValueError as exc:
                errors.append(f"{guard.guard_id}: {exc}")

        sanity_path = fixtures_dir / f"{guard.sanity_module}.lean"
        if not sanity_path.is_file():
            errors.append(
                f"{guard.guard_id}: missing sanity_module {sanity_path}"
            )
        elif sanity_path not in checked_fixture_files:
            checked_fixture_files.add(sanity_path)
            bad_toks = _find_forbidden_fixture_tokens(
                sanity_path.read_text(encoding="utf-8")
            )
            if bad_toks:
                errors.append(
                    f"{guard.sanity_module}.lean: forbidden fixture "
                    f"tokens {bad_toks}"
                )

        if guard.target_module in SEMANTICS_DOWNSTREAM:
            rebuilt = set(SEMANTICS_DOWNSTREAM[guard.target_module])
            omitted_downstream = (
                true_downstream.get(guard.target_module, set()) - rebuilt
            )
            for mod_label, mod_name in (
                ("fixture_module", guard.fixture_module),
                ("sanity_module", guard.sanity_module),
            ):
                try:
                    trans_imps = _collect_fixture_semantics_imports(
                        fixtures_dir, mod_name, fixture_import_cache
                    )
                except ValueError as exc:
                    errors.append(
                        f"{guard.guard_id}: {mod_label} {mod_name}: {exc}"
                    )
                    continue
                stale_imps = sorted(trans_imps & omitted_downstream)
                if stale_imps:
                    errors.append(
                        f"{guard.guard_id}: {mod_label} {mod_name} "
                        f"transitively imports {stale_imps} outside "
                        f"SEMANTICS_DOWNSTREAM[{guard.target_module!r}]"
                    )

    for guard in (*AUDIT_HEADER_GUARDS, *AUDIT_BOUNDARY_GUARDS):
        if guard.guard_id in seen_ids:
            errors.append(f"duplicate guard_id: {guard.guard_id}")
        seen_ids.add(guard.guard_id)
        if isinstance(guard, AuditBoundaryGuard):
            if guard.mode == "spec-preflight":
                if guard.fixture_id not in VALID_SPEC_BOUNDARY_FIXTURE_IDS:
                    errors.append(
                        f"{guard.guard_id}: unknown spec-preflight fixture_id "
                        f"{guard.fixture_id!r}"
                    )
            elif guard.mode == "target-audit":
                if guard.fixture_id not in VALID_TARGET_BOUNDARY_FIXTURE_IDS:
                    errors.append(
                        f"{guard.guard_id}: unknown target-audit fixture_id "
                        f"{guard.fixture_id!r}"
                    )
            elif guard.mode == "audit":
                if guard.fixture_id not in VALID_AUDIT_BOUNDARY_FIXTURE_IDS:
                    errors.append(
                        f"{guard.guard_id}: unknown audit fixture_id "
                        f"{guard.fixture_id!r}"
                    )
            else:
                errors.append(f"{guard.guard_id}: invalid mode {guard.mode!r}")
        target_path = anneal_root / guard.target_file
        if not target_path.is_file():
            errors.append(f"{guard.guard_id}: missing target_file {target_path}")
        else:
            text = target_path.read_text(encoding="utf-8")
            try:
                apply_single_guard_mutation(
                    text, guard.anchor, guard.replacement, guard_id=guard.guard_id
                )
            except ValueError as exc:
                errors.append(str(exc))

    for guard in EXTRACT_GUARDS:
        if guard.guard_id in seen_ids:
            errors.append(f"duplicate guard_id: {guard.guard_id}")
        seen_ids.add(guard.guard_id)
        if guard.mode not in ("capture", "unit"):
            errors.append(f"{guard.guard_id}: invalid mode {guard.mode!r}")
        elif guard.mode == "unit":
            if not guard.unit_test_name:
                errors.append(f"{guard.guard_id}: missing unit_test_name")
            if guard.mutant_lean_needle:
                errors.append(
                    f"{guard.guard_id}: mutant_lean_needle requires capture mode"
                )
        else:
            if not guard.negative_source.strip():
                errors.append(f"{guard.guard_id}: missing negative_source")
            if guard.capture_scope not in ("select", "crate", "instantiate"):
                errors.append(
                    f"{guard.guard_id}: invalid capture_scope {guard.capture_scope!r}"
                )
            if guard.expected_baseline_status not in (
                "unsupported",
                "compiler_failed",
            ):
                errors.append(
                    f"{guard.guard_id}: invalid expected_baseline_status "
                    f"{guard.expected_baseline_status!r}"
                )
            if guard.capture_scope == "instantiate" and not guard.instantiate_json:
                errors.append(f"{guard.guard_id}: missing instantiate_json")
            if guard.stdlib_crate not in ("", "core"):
                errors.append(
                    f"{guard.guard_id}: invalid stdlib_crate {guard.stdlib_crate!r}"
                )
            if guard.stdlib_crate and guard.allow_unstable_features:
                errors.append(
                    f"{guard.guard_id}: stdlib_crate and allow_unstable_features "
                    "are mutually exclusive"
                )
            if guard.stdlib_crate and guard.allow_foreign_exports:
                errors.append(
                    f"{guard.guard_id}: stdlib_crate and allow_foreign_exports "
                    "are mutually exclusive"
                )
            if guard.allow_unstable_features and (
                guard.allow_unstable_features
                != tuple(sorted(set(guard.allow_unstable_features)))
                or any(
                    not re.fullmatch(r"[a-z][a-z0-9_]*", f)
                    for f in guard.allow_unstable_features
                )
            ):
                errors.append(
                    f"{guard.guard_id}: invalid or unsorted "
                    f"allow_unstable_features {guard.allow_unstable_features!r}"
                )
            if guard.allow_downstream_fallback and (
                not guard.expected_baseline_diagnostic
                or not guard.expected_fallback_diagnostic
            ):
                errors.append(
                    f"{guard.guard_id}: allow_downstream_fallback requires "
                    "expected_baseline_diagnostic and "
                    "expected_fallback_diagnostic"
                )
        if not lean_only:
            target_path = anneal_root / guard.target_file
            if not target_path.is_file():
                errors.append(
                    f"{guard.guard_id}: missing target_file {target_path}"
                )
            else:
                text = target_path.read_text(encoding="utf-8")
                try:
                    apply_single_guard_mutation(
                        text,
                        guard.anchor,
                        guard.replacement,
                        guard_id=guard.guard_id,
                    )
                except ValueError as exc:
                    errors.append(str(exc))

    return errors


DIFF_CONE_ALL_FALLBACK_FILES: frozenset[str] = frozenset(
    {
        "ci/check_guard_mutation.py",
        "flake.nix",
        "flake.lock",
        "trusted/root-manifest.sha256",
        "trusted/toolchain-epoch-lock.json",
    }
)
DIFF_CONE_ALL_FALLBACK_PREFIXES: tuple[str, ...] = ("trusted/locks/",)
DIFF_CONE_LEAN_ALL_FALLBACK_FILES: frozenset[str] = frozenset(
    {
        "trusted/lean/lean-toolchain",
        "trusted/lean/foundation-lock.json",
    }
)
DIFF_CONE_EXTRACT_FALLBACK_FILES: frozenset[str] = frozenset(
    {
        ".cargo",
        "Cargo.toml",
        "Cargo.lock",
        "rust-toolchain",
        "rust-toolchain.toml",
        "trusted/rustc-capture/Cargo.toml",
    }
)
DIFF_CONE_EXTRACT_CORE_FILES: frozenset[str] = frozenset(
    {
        "trusted/rustc-capture/src/lib.rs",
        "trusted/rustc-capture/src/main.rs",
        "trusted/rustc-capture/src/driver.rs",
        "trusted/rustc-capture/src/extract/mod.rs",
    }
)
DIFF_CONE_EXTRACT_CORE_PREFIXES: tuple[str, ...] = (
    "trusted/rustc-capture/src/ir/",
    "trusted/rustc-capture/src/capture/",
)
DIFF_CONE_KNOWN_NON_GUARD_TRUSTED_PREFIXES: tuple[str, ...] = (
    "trusted/anneal-tcb-verify/",
    "trusted/audit/src/",
    "trusted/cargo-anneal/",
    "trusted/core-verified/",
    "trusted/correspondence/",
    "trusted/mir-ir/",
)
DIFF_CONE_KNOWN_NON_GUARD_TRUSTED_FILES: frozenset[str] = frozenset(
    {"trusted/audit/Cargo.toml"}
)
DIFF_CONE_KNOWN_NON_MIR_LEAN_PREFIXES: tuple[str, ...] = (
    "Trusted/Framework/",
)
DIFF_CONE_KNOWN_NON_MIR_LEAN_MODULES: frozenset[str] = frozenset(
    {
        "Trusted/Framework",
        "Trusted/MirAst/TargetProfile",
        "Trusted/MirSemantics/CanaryFixtures",
        "Trusted/MirSemantics",
    }
)
DIFF_CONE_ROOT_BUILD_FILES: frozenset[str] = frozenset(
    {
        ".cargo",
        "Cargo.toml",
        "Cargo.lock",
        "flake.nix",
        "flake.lock",
        "rust-toolchain",
        "rust-toolchain.toml",
    }
)
DIFF_CONE_ROOT_BUILD_PREFIXES: tuple[str, ...] = (".cargo/",)

_GIT_SHA_RE = re.compile(r"[0-9a-f]{40,64}")


@dataclass(frozen=True)
class DiffConeSelection:
    """Fail-closed guard selection derived from a `--diff-base` git diff."""

    diff_base: str
    base_sha: str
    merge_base_sha: str
    committed_only: bool
    suite: str
    changed_files: tuple[str, ...]
    mir_guards: tuple[MirSemanticsGuard, ...]
    audit_guards: tuple[AuditHeaderGuard, ...]
    boundary_guards: tuple[AuditBoundaryGuard, ...]
    extract_guards: tuple[ExtractGuard, ...]
    catalog_totals: dict[str, int]
    full_fallback_suites: tuple[str, ...]
    reasons: tuple[str, ...]
    guard_reasons: dict[str, tuple[str, ...]]
    file_reasons: dict[str, tuple[str, ...]]
    excluded_by_suite: dict[str, int]

    def selected_total(self, *, lean_only: bool = False) -> int:
        ext_count = 0 if lean_only else len(self.extract_guards)
        return (
            len(self.mir_guards)
            + len(self.audit_guards)
            + len(self.boundary_guards)
            + ext_count
        )

    def catalog_total(self, *, lean_only: bool = False) -> int:
        ext_total = 0 if lean_only else self.catalog_totals["extract_guards"]
        return (
            self.catalog_totals["mir_semantics"]
            + self.catalog_totals["audit_headers"]
            + self.catalog_totals["audit_boundary"]
            + ext_total
        )

    def to_report_dict(self, *, lean_only: bool = False) -> dict[str, object]:
        ext_selected = 0 if lean_only else len(self.extract_guards)
        effective_totals = dict(self.catalog_totals)
        if lean_only:
            effective_totals["extract_guards"] = 0
        return {
            "diff_base": self.diff_base,
            "base_sha": self.base_sha,
            "merge_base_sha": self.merge_base_sha,
            "committed_only": self.committed_only,
            "lean_only": lean_only,
            "suite": self.suite,
            "changed_files": list(self.changed_files),
            "selected_total": self.selected_total(lean_only=lean_only),
            "catalog_total": self.catalog_total(lean_only=lean_only),
            "selected_by_suite": {
                "mir_semantics": len(self.mir_guards),
                "audit_headers": len(self.audit_guards),
                "audit_boundary": len(self.boundary_guards),
                "extract_guards": ext_selected,
            },
            "catalog_totals": effective_totals,
            "full_fallback_suites": list(self.full_fallback_suites),
            "reasons": list(self.reasons),
            "file_reasons": {
                k: list(v) for k, v in sorted(self.file_reasons.items())
            },
            "excluded_by_suite": dict(self.excluded_by_suite),
        }


def _validate_git_ref(ref: str) -> str:
    """Validate `--diff-base` git ref fail-closed against flag injection."""
    if not isinstance(ref, str) or not ref:
        raise ValueError("--diff-base must be a non-empty git ref")
    if ref.startswith("-"):
        raise ValueError(
            f"invalid --diff-base ref {ref!r}: must not start with '-'"
        )
    if any(ch.isspace() or ord(ch) < 32 or ord(ch) == 127 for ch in ref):
        raise ValueError(
            f"invalid --diff-base ref {ref!r}: must not contain whitespace "
            "or control characters"
        )
    if ".." in ref:
        raise ValueError(
            f"invalid --diff-base ref {ref!r}: revision ranges ('..') are "
            "not allowed"
        )
    return ref


def _run_git_bytes(
    anneal_root: Path,
    git_args: list[str],
    *,
    timeout_sec: int,
) -> subprocess.CompletedProcess[bytes]:
    """Run git without shell interpolation and immune to ambient path config."""
    try:
        return subprocess.run(
            [
                "git",
                "-c",
                "diff.relative=false",
                "-c",
                "core.quotepath=false",
                "-C",
                str(anneal_root),
                *git_args,
            ],
            capture_output=True,
            check=False,
            timeout=timeout_sec,
        )
    except OSError as exc:
        raise RuntimeError(f"failed to execute git: {exc}") from exc


def _parse_git_nul_paths(raw: bytes, *, context: str) -> list[str]:
    """Decode NUL-delimited git output strictly as POSIX relative paths."""
    if not raw:
        return []
    paths: list[str] = []
    for entry in raw.split(b"\x00"):
        if not entry:
            continue
        try:
            decoded = entry.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise RuntimeError(
                f"git {context} emitted non-UTF-8 path bytes: {entry!r}"
            ) from exc
        paths.append(decoded)
    return paths


def _collect_diff_changed_files(
    anneal_root: Path,
    diff_base: str,
    *,
    committed_only: bool = False,
    timeout_sec: int = 60,
) -> tuple[str, str, tuple[str, ...]]:
    """Return `(base_sha, merge_base_sha, changed_paths)` relative to `anneal_root`.

    Fails closed (`ValueError` on invalid ref, `RuntimeError` on git failure)
    rather than silently falling back to an empty diff.
    """
    _validate_git_ref(diff_base)
    top_res = _run_git_bytes(
        anneal_root, ["rev-parse", "--show-toplevel"], timeout_sec=timeout_sec
    )
    if top_res.returncode != 0:
        err = top_res.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(
            f"failed to locate git repository for {anneal_root}: {err}"
        )
    git_toplevel = Path(
        top_res.stdout.decode("utf-8", errors="strict").strip()
    ).resolve()
    resolved_root = anneal_root.resolve()
    try:
        root_prefix_path = resolved_root.relative_to(git_toplevel)
    except ValueError as exc:
        raise RuntimeError(
            f"--anneal-root {resolved_root} is outside git toplevel "
            f"{git_toplevel}"
        ) from exc
    root_prefix = (
        ""
        if root_prefix_path == Path(".")
        else f"{root_prefix_path.as_posix().rstrip('/')}/"
    )

    rev_res = _run_git_bytes(
        anneal_root,
        ["rev-parse", "--verify", "--end-of-options", f"{diff_base}^{{commit}}"],
        timeout_sec=timeout_sec,
    )
    if rev_res.returncode != 0:
        err = rev_res.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError(
            f"invalid or unknown --diff-base ref {diff_base!r}: {err}"
        )
    base_sha = rev_res.stdout.decode("utf-8", errors="replace").strip()
    if not _GIT_SHA_RE.fullmatch(base_sha):
        raise ValueError(
            f"unexpected git rev-parse output for --diff-base {diff_base!r}: "
            f"{base_sha!r}"
        )

    mb_res = _run_git_bytes(
        anneal_root, ["merge-base", base_sha, "HEAD"], timeout_sec=timeout_sec
    )
    if mb_res.returncode != 0:
        err = mb_res.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(
            f"failed to compute git merge-base between {diff_base!r} and HEAD: "
            f"{err}"
        )
    merge_base_sha = mb_res.stdout.decode("utf-8", errors="replace").strip()
    if not _GIT_SHA_RE.fullmatch(merge_base_sha):
        raise RuntimeError(
            f"unexpected git merge-base output for {diff_base!r}: "
            f"{merge_base_sha!r}"
        )

    git_cmds: list[tuple[str, list[str]]] = [
        (
            "committed branch diff",
            [
                "diff",
                "--no-renames",
                "--name-only",
                "-z",
                merge_base_sha,
                "HEAD",
                "--",
            ],
        ),
    ]
    if not committed_only:
        git_cmds.extend(
            [
                (
                    "staged working-tree diff",
                    [
                        "diff",
                        "--no-renames",
                        "--name-only",
                        "-z",
                        "--cached",
                        "HEAD",
                        "--",
                    ],
                ),
                (
                    "unstaged working-tree diff",
                    ["diff", "--no-renames", "--name-only", "-z", "--"],
                ),
                (
                    "untracked files",
                    [
                        "ls-files",
                        "--others",
                        "--exclude-standard",
                        "--full-name",
                        "-z",
                        "--",
                    ],
                ),
            ]
        )

    repo_paths: set[str] = set()
    for label, cmd in git_cmds:
        res = _run_git_bytes(git_toplevel, cmd, timeout_sec=timeout_sec)
        if res.returncode != 0:
            err = res.stderr.decode("utf-8", errors="replace").strip()
            raise RuntimeError(f"git {label} failed (rc={res.returncode}): {err}")
        repo_paths.update(_parse_git_nul_paths(res.stdout, context=label))

    rel_paths: set[str] = set()
    for p in repo_paths:
        norm = p
        while norm.startswith("./"):
            norm = norm[2:]
        if not root_prefix:
            rel_paths.add(norm)
        elif norm.startswith(root_prefix):
            rel_paths.add(norm[len(root_prefix):])
        elif norm in DIFF_CONE_ROOT_BUILD_FILES or norm.startswith(
            DIFF_CONE_ROOT_BUILD_PREFIXES
        ):
            rel_paths.add(norm)
    return base_sha, merge_base_sha, tuple(sorted(rel_paths))


def _build_lean_reverse_import_graph(
    root_dir: Path,
) -> tuple[dict[str, set[str]], set[str], list[str]]:
    """Build reverse-import adjacency map across all `*.lean` files in `root_dir`."""
    rev: dict[str, set[str]] = {}
    all_mods: set[str] = set()
    errors: list[str] = []
    if root_dir.is_symlink() or not root_dir.is_dir():
        return rev, all_mods, [f"directory missing or symlink: {root_dir}"]
    for p in sorted(root_dir.rglob("*.lean")):
        mod = p.relative_to(root_dir).with_suffix("").as_posix()
        if p.is_symlink() or not p.is_file():
            errors.append(f"non-regular or symlinked Lean file: {p}")
            continue
        all_mods.add(mod)
        rev.setdefault(mod, set())
        try:
            text = p.read_text(encoding="utf-8")
            imps = _extract_lean_imports(text)
        except (OSError, UnicodeDecodeError, ValueError) as exc:
            errors.append(f"failed to parse imports in {mod}.lean: {exc}")
            continue
        for imp_tok in imps:
            imp_mod = imp_tok.replace(".", "/")
            rev.setdefault(imp_mod, set()).add(mod)
    return rev, all_mods, errors


def _reverse_import_closure(
    rev_graph: dict[str, set[str]],
    start: str,
) -> set[str]:
    """Return `{start}` union all modules transitively importing `start`."""
    visited = {start}
    stack = [start]
    while stack:
        cur = stack.pop()
        for nxt in rev_graph.get(cur, ()):
            if nxt not in visited:
                visited.add(nxt)
                stack.append(nxt)
    return visited


def _load_shard_guard_map(
    anneal_root: Path,
) -> tuple[dict[str, tuple[str, tuple[str, ...]]], list[str]]:
    """Map `ci/guard_mutation/<shard>.toml` paths to `(suite_name, guard_ids)`."""
    cand_dir = anneal_root / "ci/guard_mutation"
    if cand_dir.is_symlink():
        return {}, [f"guard_mutation directory is a symlink: {cand_dir}"]
    shards_dir = cand_dir if cand_dir.is_dir() else GUARD_SHARDS_DIR
    dir_errs = _validate_guard_shards_dir(shards_dir)
    if dir_errs:
        return {}, dir_errs
    shard_map: dict[str, tuple[str, tuple[str, ...]]] = {}
    errors: list[str] = []
    for p in sorted(shards_dir.iterdir()):
        if not p.name.endswith(".toml"):
            continue
        rel = f"ci/guard_mutation/{p.name}"
        try:
            if p.name.startswith("mir_"):
                guards = _load_shard_file(p, MirSemanticsGuard)
                suite_name = "mir_semantics"
            elif p.name == "audit_header.toml":
                guards = _load_shard_file(p, AuditHeaderGuard)
                suite_name = "audit_headers"
            elif p.name == "audit_boundary.toml":
                guards = _load_shard_file(p, AuditBoundaryGuard)
                suite_name = "audit_boundary"
            elif p.name.startswith("extract_"):
                guards = _load_shard_file(
                    p,
                    ExtractGuard,
                    tuple_fields=("allow_unstable_features", "exclude_traits"),
                )
                suite_name = "extract_guards"
            else:
                continue
        except ValueError as exc:
            errors.append(str(exc))
            continue
        shard_map[rel] = (suite_name, tuple(g.guard_id for g in guards))
    return shard_map, errors


def select_guards_for_changed_files(
    *,
    anneal_root: Path,
    changed_files: tuple[str, ...] | list[str],
    diff_base: str = "<synthetic>",
    base_sha: str = "",
    merge_base_sha: str = "",
    committed_only: bool = False,
    suite: str = "all",
) -> DiffConeSelection:
    """Conservatively map `changed_files` to the fail-closed guard cone."""
    anneal_root = Path(os.path.abspath(anneal_root))
    all_suites: dict[str, tuple] = {
        "mir_semantics": MIR_SEMANTICS_GUARDS,
        "audit_headers": AUDIT_HEADER_GUARDS,
        "audit_boundary": AUDIT_BOUNDARY_GUARDS,
        "extract_guards": EXTRACT_GUARDS,
    }
    catalog_totals = {k: len(v) for k, v in all_suites.items()}
    guard_lookup = {
        sname: {g.guard_id: g for g in seq} for sname, seq in all_suites.items()
    }
    selected_ids: dict[str, set[str]] = {sname: set() for sname in all_suites}
    full_fallback_suites: set[str] = set()
    guard_reasons_acc: dict[str, list[str]] = {}
    file_reasons_acc: dict[str, list[str]] = {}
    reasons_acc: list[str] = []

    def _record_reason(target: list[str], reason: str) -> None:
        if reason not in target:
            target.append(reason)

    def _add_file_reason(rel: str, reason: str) -> None:
        _record_reason(file_reasons_acc.setdefault(rel, []), reason)

    def _select_guard_list(
        suite_name: str,
        guards: list | tuple,
        rel: str,
        reason: str,
    ) -> None:
        _add_file_reason(rel, reason)
        _record_reason(reasons_acc, f"{rel}: {reason}")
        for g in guards:
            selected_ids[suite_name].add(g.guard_id)
            _record_reason(
                guard_reasons_acc.setdefault(g.guard_id, []),
                f"{rel} ({reason})",
            )

    def _fallback_suite(suite_name: str, rel: str, reason: str) -> None:
        full_fallback_suites.add(suite_name)
        _select_guard_list(suite_name, all_suites[suite_name], rel, reason)

    def _fallback_all(rel: str, reason: str) -> None:
        for sname in all_suites:
            _fallback_suite(sname, rel, reason)

    def _normalize_rel(raw: str) -> str:
        rel = raw
        while rel.startswith("./"):
            rel = rel[2:]
        return rel

    normalized_files = tuple(sorted({_normalize_rel(p) for p in changed_files}))

    # Lazily compute reverse-import graphs and shard map only when needed.
    lean_graph_cache: tuple[dict[str, set[str]], set[str], list[str]] | None = None
    fixture_graph_cache: tuple[dict[str, set[str]], set[str], list[str]] | None = None
    audit_graph_cache: tuple[dict[str, set[str]], set[str], list[str]] | None = None
    shard_map_cache: tuple[dict[str, tuple[str, tuple[str, ...]]], list[str]] | None = None

    def _get_lean_graph() -> tuple[dict[str, set[str]], set[str], list[str]]:
        nonlocal lean_graph_cache
        if lean_graph_cache is None:
            lean_graph_cache = _build_lean_reverse_import_graph(
                anneal_root / "trusted/lean"
            )
        return lean_graph_cache

    def _get_fixture_graph() -> tuple[dict[str, set[str]], set[str], list[str]]:
        nonlocal fixture_graph_cache
        if fixture_graph_cache is None:
            fixture_graph_cache = _build_lean_reverse_import_graph(
                anneal_root / "ci/fixtures/guard_mutation"
            )
        return fixture_graph_cache

    def _get_audit_graph() -> tuple[dict[str, set[str]], set[str], list[str]]:
        nonlocal audit_graph_cache
        if audit_graph_cache is None:
            audit_dir = anneal_root / "trusted/audit"
            rev: dict[str, set[str]] = {}
            mods: set[str] = set()
            errs: list[str] = []
            if audit_dir.is_symlink() or not audit_dir.is_dir():
                errs.append(f"directory missing or symlink: {audit_dir}")
            else:
                audit_lean_files = list(sorted(audit_dir.glob("*.lean")))
                tb_sub_dir = audit_dir / "TrustedBoundary"
                if tb_sub_dir.is_symlink():
                    errs.append(f"symlinked audit directory: {tb_sub_dir}")
                elif tb_sub_dir.is_dir():
                    audit_lean_files.extend(sorted(tb_sub_dir.glob("*.lean")))
                for p in audit_lean_files:
                    mod = p.relative_to(audit_dir).as_posix().removesuffix(".lean")
                    if p.is_symlink() or not p.is_file():
                        errs.append(f"non-regular or symlinked audit file: {p}")
                        continue
                    mods.add(mod)
                    rev.setdefault(mod, set())
                    try:
                        imps = _extract_lean_imports(p.read_text(encoding="utf-8"))
                    except (OSError, UnicodeDecodeError, ValueError) as exc:
                        errs.append(f"failed to parse imports in {p.name}: {exc}")
                        continue
                    for imp_tok in imps:
                        rev.setdefault(imp_tok.replace(".", "/"), set()).add(mod)
            audit_graph_cache = (rev, mods, errs)
        return audit_graph_cache

    def _get_shard_map() -> tuple[dict[str, tuple[str, tuple[str, ...]]], list[str]]:
        nonlocal shard_map_cache
        if shard_map_cache is None:
            shard_map_cache = _load_shard_guard_map(anneal_root)
        return shard_map_cache

    base_trusted_set = set(BASE_TRUSTED_MODULES)
    sem_mod_set = set(SEMANTICS_MODULES)

    for rel in normalized_files:
        parts = Path(rel).parts
        if not rel or rel.startswith("/") or ".." in parts:
            _fallback_all(
                rel,
                "fail-closed full fallback: suspicious or relative-traversal path",
            )
            continue

        if rel in DIFF_CONE_ALL_FALLBACK_FILES or rel.startswith(
            DIFF_CONE_ALL_FALLBACK_PREFIXES
        ):
            _fallback_all(
                rel,
                "fail-closed full fallback: guard-mutation harness or root lock/toolchain changed",
            )
            continue

        if rel in DIFF_CONE_LEAN_ALL_FALLBACK_FILES:
            for sname in ("mir_semantics", "audit_headers", "audit_boundary"):
                _fallback_suite(
                    sname,
                    rel,
                    "fail-closed Lean fallback: Lean toolchain or foundation lock changed",
                )
            continue

        if rel in DIFF_CONE_EXTRACT_FALLBACK_FILES or rel.startswith(".cargo/"):
            _fallback_suite(
                "extract_guards",
                rel,
                "fail-closed extract_guards fallback: Rust/Cargo build config changed",
            )
            continue

        if rel.startswith("ci/guard_mutation/"):
            shard_map, shard_errs = _get_shard_map()
            if shard_errs:
                _fallback_all(
                    rel,
                    "fail-closed full fallback: guard shard directory failed to load "
                    f"({shard_errs[0]})",
                )
            elif rel in shard_map:
                shard_suite, shard_gids = shard_map[rel]
                matched = [
                    guard_lookup[shard_suite][gid]
                    for gid in shard_gids
                    if gid in guard_lookup[shard_suite]
                ]
                if not matched or len(matched) != len(shard_gids):
                    _fallback_suite(
                        shard_suite,
                        rel,
                        f"fail-closed {shard_suite} fallback: shard {Path(rel).name} "
                        "diverges from loaded catalog",
                    )
                else:
                    _select_guard_list(
                        shard_suite,
                        matched,
                        rel,
                        f"guard catalog shard {Path(rel).name} changed ({len(matched)} guards)",
                    )
            else:
                fname = Path(rel).name
                if fname.startswith("mir_"):
                    _fallback_suite(
                        "mir_semantics",
                        rel,
                        "fail-closed mir_semantics fallback: deleted or unmapped mir_* shard",
                    )
                elif fname.startswith("extract_"):
                    _fallback_suite(
                        "extract_guards",
                        rel,
                        "fail-closed extract_guards fallback: deleted or unmapped extract_* shard",
                    )
                elif fname == "audit_header.toml":
                    _fallback_suite(
                        "audit_headers",
                        rel,
                        "fail-closed audit_headers fallback: deleted or unmapped audit_header.toml",
                    )
                elif fname == "audit_boundary.toml":
                    _fallback_suite(
                        "audit_boundary",
                        rel,
                        "fail-closed audit_boundary fallback: deleted or unmapped audit_boundary.toml",
                    )
                else:
                    _fallback_all(
                        rel,
                        "fail-closed full fallback: unexpected file under ci/guard_mutation/",
                    )
            continue

        if rel.startswith("ci/fixtures/guard_mutation/"):
            fix_rev, fix_mods, fix_errs = _get_fixture_graph()
            if fix_errs:
                _fallback_suite(
                    "mir_semantics",
                    rel,
                    "fail-closed mir_semantics fallback: failed to parse fixture imports "
                    f"({fix_errs[0]})",
                )
            elif rel.endswith(".lean"):
                fix_mod = rel.removeprefix("ci/fixtures/guard_mutation/").removesuffix(".lean")
                if fix_mod not in fix_mods:
                    _fallback_suite(
                        "mir_semantics",
                        rel,
                        "fail-closed mir_semantics fallback: missing or deleted guard fixture",
                    )
                else:
                    affected_fix = _reverse_import_closure(fix_rev, fix_mod)
                    hits_wf_helper = bool(
                        affected_fix & set(FIXTURE_HELPERS_END_TO_END)
                    )
                    matched_mir = [
                        g
                        for g in MIR_SEMANTICS_GUARDS
                        if g.fixture_module in affected_fix
                        or g.sanity_module in affected_fix
                        or (g.needs_wf_helper and hits_wf_helper)
                    ]
                    if not matched_mir:
                        _fallback_suite(
                            "mir_semantics",
                            rel,
                            f"fail-closed mir_semantics fallback: unreferenced fixture {fix_mod}.lean",
                        )
                    else:
                        dep_cnt = len(affected_fix) - 1
                        _select_guard_list(
                            "mir_semantics",
                            matched_mir,
                            rel,
                            f"guard fixture {fix_mod}.lean (+ {dep_cnt} dependent fixture(s))",
                        )
            else:
                _fallback_suite(
                    "mir_semantics",
                    rel,
                    "fail-closed mir_semantics fallback: non-Lean file under ci/fixtures/guard_mutation/",
                )
            continue

        if rel.startswith("trusted/lean/"):
            if not rel.endswith(".lean"):
                for sname in ("mir_semantics", "audit_headers", "audit_boundary"):
                    _fallback_suite(
                        sname,
                        rel,
                        "fail-closed Lean fallback: unmapped non-Lean file under trusted/lean/",
                    )
                continue
            lean_rev, lean_mods, lean_errs = _get_lean_graph()
            if lean_errs:
                _fallback_suite(
                    "mir_semantics",
                    rel,
                    "fail-closed mir_semantics fallback: failed to parse trusted/lean imports "
                    f"({lean_errs[0]})",
                )
                continue
            fix_rev, _fix_mods, fix_errs = _get_fixture_graph()
            if fix_errs:
                _fallback_suite(
                    "mir_semantics",
                    rel,
                    "fail-closed mir_semantics fallback: failed to parse fixture imports "
                    f"({fix_errs[0]})",
                )
                continue
            mod = rel.removeprefix("trusted/lean/").removesuffix(".lean")
            if mod in base_trusted_set:
                _fallback_suite(
                    "mir_semantics",
                    rel,
                    f"fail-closed mir_semantics fallback: base trusted Lean module {mod} changed",
                )
            elif mod not in lean_mods:
                _fallback_suite(
                    "mir_semantics",
                    rel,
                    f"fail-closed mir_semantics fallback: missing or deleted trusted/lean module {mod}",
                )
            else:
                closure = _reverse_import_closure(lean_rev, mod)
                if closure & base_trusted_set:
                    _fallback_suite(
                        "mir_semantics",
                        rel,
                        f"fail-closed mir_semantics fallback: {mod} reaches base trusted Lean module",
                    )
                else:
                    affected_fixtures: set[str] = set()
                    for c_mod in closure:
                        for direct_fix in fix_rev.get(c_mod, ()):
                            if direct_fix not in affected_fixtures:
                                affected_fixtures.update(
                                    _reverse_import_closure(fix_rev, direct_fix)
                                )
                    hits_wf_helper = bool(
                        affected_fixtures & set(FIXTURE_HELPERS_END_TO_END)
                    )
                    matched_mir = [
                        g
                        for g in MIR_SEMANTICS_GUARDS
                        if g.target_module in closure
                        or bool(
                            closure
                            & set(SEMANTICS_DOWNSTREAM.get(g.target_module, ()))
                        )
                        or g.fixture_module in affected_fixtures
                        or g.sanity_module in affected_fixtures
                        or (g.needs_wf_helper and hits_wf_helper)
                    ]
                    if matched_mir:
                        dep_mods = sorted(
                            m for m in closure if m in sem_mod_set and m != mod
                        )
                        extra_mods = sorted(
                            {g.target_module for g in matched_mir}
                            - closure
                        )
                        detail_parts: list[str] = []
                        if dep_mods:
                            detail_parts.append(
                                f"{len(dep_mods)} transitive dependent semantics "
                                f"module(s): {', '.join(dep_mods)}"
                            )
                        if extra_mods:
                            detail_parts.append(
                                f"{len(extra_mods)} fixture/downstream-dependent "
                                f"module(s): {', '.join(extra_mods)}"
                            )
                        if detail_parts:
                            reason = f"Lean module {mod} + " + "; ".join(detail_parts)
                        else:
                            reason = f"direct target Lean module {mod}"
                        _select_guard_list("mir_semantics", matched_mir, rel, reason)
                    elif mod in DIFF_CONE_KNOWN_NON_MIR_LEAN_MODULES or mod.startswith(
                        DIFF_CONE_KNOWN_NON_MIR_LEAN_PREFIXES
                    ):
                        _add_file_reason(
                            rel,
                            "known non-MIR trusted/lean module with no MIR semantics importers (0 guards)",
                        )
                    else:
                        _fallback_suite(
                            "mir_semantics",
                            rel,
                            f"fail-closed mir_semantics fallback: unmapped Lean module {mod} under trusted/lean/",
                        )
            continue

        if rel.startswith("trusted/audit/"):
            if rel in DIFF_CONE_KNOWN_NON_GUARD_TRUSTED_FILES or rel.startswith(
                "trusted/audit/src/"
            ):
                _add_file_reason(
                    rel,
                    "no Lean audit guard impact (Rust audit CLI source)",
                )
                continue
            if (
                rel
                in (
                    "trusted/audit/SpecPreflight.lean",
                    "trusted/audit/TrustedBoundary.lean",
                )
                or (
                    rel.startswith("trusted/audit/TrustedBoundary/")
                    and rel.endswith(".lean")
                )
            ):
                audit_rev, audit_mods, audit_errs = _get_audit_graph()
                mod = rel.removeprefix("trusted/audit/").removesuffix(".lean")
                if audit_errs or mod not in audit_mods:
                    detail = audit_errs[0] if audit_errs else f"{rel} missing on disk"
                    for sname in ("audit_headers", "audit_boundary"):
                        _fallback_suite(
                            sname,
                            rel,
                            f"fail-closed audit fallback: {detail}",
                        )
                else:
                    if mod == "TrustedBoundary" or mod.startswith("TrustedBoundary/"):
                        # Editing `TrustedBoundary.lean` or any submodule can
                        # affect header and boundary guards anchored in sibling
                        # or callee submodules across the audit pipeline.
                        target_files = {
                            f"trusted/audit/{m}.lean"
                            for m in audit_mods
                            if m == "TrustedBoundary"
                            or m.startswith("TrustedBoundary/")
                        }
                        closure = {
                            m
                            for m in audit_mods
                            if m == "TrustedBoundary"
                            or m.startswith("TrustedBoundary/")
                        }
                    else:
                        closure = _reverse_import_closure(audit_rev, mod)
                        target_files = {f"trusted/audit/{m}.lean" for m in closure}
                    matched_hdr = [
                        g for g in AUDIT_HEADER_GUARDS if g.target_file in target_files
                    ]
                    matched_bnd = [
                        g for g in AUDIT_BOUNDARY_GUARDS if g.target_file in target_files
                    ]
                    if not matched_hdr and not matched_bnd:
                        for sname in ("audit_headers", "audit_boundary"):
                            _fallback_suite(
                                sname,
                                rel,
                                f"fail-closed audit fallback: {rel} matched 0 audit guards",
                            )
                    else:
                        dep_audit = sorted(m for m in closure if m != mod)
                        suffix = (
                            f" + transitive audit importer(s): {', '.join(dep_audit)}"
                            if dep_audit
                            else ""
                        )
                        if matched_hdr:
                            _select_guard_list(
                                "audit_headers",
                                matched_hdr,
                                rel,
                                f"audit Lean module {mod}{suffix}",
                            )
                        if matched_bnd:
                            _select_guard_list(
                                "audit_boundary",
                                matched_bnd,
                                rel,
                                f"audit Lean module {mod}{suffix}",
                            )
            else:
                for sname in ("audit_headers", "audit_boundary"):
                    _fallback_suite(
                        sname,
                        rel,
                        f"fail-closed audit fallback: unmapped file under trusted/audit/ ({rel})",
                    )
            continue

        if rel.startswith("trusted/rustc-capture/"):
            if rel in DIFF_CONE_EXTRACT_CORE_FILES or rel.startswith(
                DIFF_CONE_EXTRACT_CORE_PREFIXES
            ):
                reason = (
                    "fail-closed extract_guards fallback: core shared rustc-capture "
                    f"module changed ({rel})"
                )
            else:
                reason = (
                    "fail-closed extract_guards fallback: rustc-capture file changed "
                    f"({rel})"
                )
            _fallback_suite("extract_guards", rel, reason)
            continue

        if rel in DIFF_CONE_KNOWN_NON_GUARD_TRUSTED_FILES or rel.startswith(
            DIFF_CONE_KNOWN_NON_GUARD_TRUSTED_PREFIXES
        ):
            _add_file_reason(
                rel,
                "no guard-mutation coverage for this trusted/ crate",
            )
            continue

        if rel.startswith("trusted/"):
            _fallback_all(
                rel,
                f"fail-closed full fallback: unmapped trusted/ path changed ({rel})",
            )
            continue

        _add_file_reason(rel, "no guard-bearing TCB or harness impact")

    selected_by_suite: dict[str, tuple] = {
        sname: tuple(
            g for g in all_suites[sname] if g.guard_id in selected_ids[sname]
        )
        for sname in all_suites
    }
    excluded_by_suite: dict[str, int] = {}
    if suite != "all":
        for sname in list(selected_by_suite):
            if sname != suite:
                if selected_by_suite[sname]:
                    excluded_by_suite[sname] = len(selected_by_suite[sname])
                selected_by_suite[sname] = ()

    kept_ids = {
        g.guard_id for seq in selected_by_suite.values() for g in seq
    }
    filtered_guard_reasons = {
        gid: tuple(rlist)
        for gid, rlist in guard_reasons_acc.items()
        if gid in kept_ids
    }
    filtered_fallbacks = tuple(
        s
        for s in (
            "mir_semantics",
            "audit_headers",
            "audit_boundary",
            "extract_guards",
        )
        if s in full_fallback_suites and (suite == "all" or suite == s)
    )

    return DiffConeSelection(
        diff_base=diff_base,
        base_sha=base_sha,
        merge_base_sha=merge_base_sha,
        committed_only=committed_only,
        suite=suite,
        changed_files=normalized_files,
        mir_guards=selected_by_suite["mir_semantics"],
        audit_guards=selected_by_suite["audit_headers"],
        boundary_guards=selected_by_suite["audit_boundary"],
        extract_guards=selected_by_suite["extract_guards"],
        catalog_totals=catalog_totals,
        full_fallback_suites=filtered_fallbacks,
        reasons=tuple(reasons_acc),
        guard_reasons=filtered_guard_reasons,
        file_reasons={k: tuple(v) for k, v in sorted(file_reasons_acc.items())},
        excluded_by_suite=excluded_by_suite,
    )


def select_guards_for_diff_base(
    *,
    anneal_root: Path,
    diff_base: str,
    suite: str = "all",
    committed_only: bool = False,
    timeout_sec: int = 60,
) -> DiffConeSelection:
    """Compute changed files vs `diff_base` and return the fail-closed guard cone."""
    anneal_root = Path(os.path.abspath(anneal_root))
    base_sha, merge_base_sha, changed_files = _collect_diff_changed_files(
        anneal_root,
        diff_base,
        committed_only=committed_only,
        timeout_sec=timeout_sec,
    )
    return select_guards_for_changed_files(
        anneal_root=anneal_root,
        changed_files=changed_files,
        diff_base=diff_base,
        base_sha=base_sha,
        merge_base_sha=merge_base_sha,
        committed_only=committed_only,
        suite=suite,
    )


def _format_diff_cone_summary(
    selection: DiffConeSelection,
    *,
    lean_only: bool = False,
) -> str:
    """Format a human-readable summary of `--diff-base` guard-cone selection."""
    mode = "committed-only" if selection.committed_only else "committed+working-tree"
    base_short = selection.base_sha[:12] if selection.base_sha else "n/a"
    mb_short = selection.merge_base_sha[:12] if selection.merge_base_sha else "n/a"
    selected_total = selection.selected_total(lean_only=lean_only)
    catalog_total = selection.catalog_total(lean_only=lean_only)
    ext_selected = 0 if lean_only else len(selection.extract_guards)
    ext_total = 0 if lean_only else selection.catalog_totals["extract_guards"]
    lines: list[str] = [
        f"Diff-base cone selection (--diff-base {selection.diff_base}, "
        f"base={base_short}, merge-base={mb_short}, mode={mode}):",
        f"  Changed files ({len(selection.changed_files)}):",
    ]
    if not selection.changed_files:
        lines.append("    (none)")
    else:
        for rel in selection.changed_files:
            freasons = selection.file_reasons.get(rel, ())
            reason_str = "; ".join(freasons) if freasons else "unclassified"
            lines.append(f"    - {rel}: {reason_str}")
    if selection.full_fallback_suites:
        lines.append(
            "  Fail-closed full-suite fallback: "
            + ", ".join(selection.full_fallback_suites)
        )
    if selection.excluded_by_suite:
        excl = ", ".join(
            f"{k}={v}" for k, v in sorted(selection.excluded_by_suite.items())
        )
        lines.append(
            f"  Excluded by --suite {selection.suite}: {excl}"
        )
    lines.append(
        f"  Selected guards: {selected_total}/{catalog_total} "
        f"(mir_semantics={len(selection.mir_guards)}/{selection.catalog_totals['mir_semantics']}, "
        f"audit_headers={len(selection.audit_guards)}/{selection.catalog_totals['audit_headers']}, "
        f"audit_boundary={len(selection.boundary_guards)}/{selection.catalog_totals['audit_boundary']}, "
        f"extract_guards={ext_selected}/{ext_total})"
    )
    if lean_only and selection.extract_guards:
        lines.append(
            f"  Note: {len(selection.extract_guards)} extract_guards affected "
            "(excluded under --lean-only)"
        )
    return "\n".join(lines)


def _parse_shard_spec(spec: str) -> tuple[int, int]:
    """Parse a 1-based `<index>/<total>` shard specification."""
    parts = spec.strip().split("/")
    if (
        len(parts) != 2
        or not (parts[0].isascii() and parts[0].isdigit())
        or not (parts[1].isascii() and parts[1].isdigit())
    ):
        raise ValueError(
            f"invalid --shard specification {spec!r}: expected <index>/<total>"
        )
    index, total = int(parts[0]), int(parts[1])
    if total < 1 or index < 1 or index > total:
        raise ValueError(
            f"invalid --shard specification {spec!r}: require 1 <= index <= total"
        )
    return index, total


def _shard_slice(items: list, shard: tuple[int, int] | None) -> list:
    if shard is None:
        return items
    index, total = shard
    return [item for pos, item in enumerate(items) if pos % total == index - 1]


def _select_guards(
    suite: str,
    name_filter: str | None,
    shard: tuple[int, int] | None = None,
) -> tuple[
    list[MirSemanticsGuard],
    list[AuditHeaderGuard],
    list[AuditBoundaryGuard],
    list[ExtractGuard],
]:
    mir_guards = (
        list(MIR_SEMANTICS_GUARDS)
        if suite in ("all", "mir_semantics")
        else []
    )
    audit_guards = (
        list(AUDIT_HEADER_GUARDS)
        if suite in ("all", "audit_headers")
        else []
    )
    boundary_guards = (
        list(AUDIT_BOUNDARY_GUARDS)
        if suite in ("all", "audit_boundary")
        else []
    )
    extract_guards = (
        list(EXTRACT_GUARDS)
        if suite in ("all", "extract_guards")
        else []
    )
    if name_filter:
        mir_guards = [g for g in mir_guards if name_filter in g.guard_id]
        audit_guards = [g for g in audit_guards if name_filter in g.guard_id]
        boundary_guards = [
            g for g in boundary_guards if name_filter in g.guard_id
        ]
        extract_guards = [
            g for g in extract_guards if name_filter in g.guard_id
        ]
    if shard is not None:
        mir_guards = _shard_slice(mir_guards, shard)
        audit_guards = _shard_slice(audit_guards, shard)
        boundary_guards = _shard_slice(boundary_guards, shard)
        extract_guards = _shard_slice(extract_guards, shard)
    return mir_guards, audit_guards, boundary_guards, extract_guards


def run_guard_mutation_suite(
    *,
    anneal_root: Path,
    lean_bin: Path | None,
    rustc_bin: str | Path | None = None,
    suite: str = "all",
    lean_only: bool = False,
    name_filter: str | None = None,
    shard: tuple[int, int] | None = None,
    diff_base: str | None = None,
    committed_only: bool = False,
    _precomputed_cone: DiffConeSelection | None = None,
    jobs: int = 4,
    timeout_sec: int = 60,
) -> dict[str, object]:
    """Run baseline verification and all selected single-guard mutations."""
    t_start = time.monotonic()
    if committed_only and diff_base is None:
        raise ValueError("--committed-only requires --diff-base")
    if diff_base is not None and shard is not None:
        raise ValueError("--diff-base cannot be combined with --shard")
    if diff_base is not None and name_filter is not None:
        raise ValueError("--diff-base cannot be combined with --filter")
    if lean_only and suite == "extract_guards":
        raise RuntimeError(
            "--lean-only cannot be combined with --suite extract_guards"
        )
    anneal_root = Path(os.path.abspath(anneal_root))
    if lean_bin is not None:
        lean_bin = Path(os.path.abspath(lean_bin))
    catalog_errors = validate_catalog_invariants(
        anneal_root, lean_only=lean_only
    )
    if catalog_errors:
        raise RuntimeError(
            "guard catalog validation failed:\n  - "
            + "\n  - ".join(catalog_errors)
        )

    cone: DiffConeSelection | None = None
    if diff_base is not None:
        cone = (
            _precomputed_cone
            if _precomputed_cone is not None
            else select_guards_for_diff_base(
                anneal_root=anneal_root,
                diff_base=diff_base,
                suite=suite,
                committed_only=committed_only,
                timeout_sec=timeout_sec,
            )
        )
        mir_guards = list(cone.mir_guards)
        audit_guards = list(cone.audit_guards)
        boundary_guards = list(cone.boundary_guards)
        extract_guards = list(cone.extract_guards)
    else:
        mir_guards, audit_guards, boundary_guards, extract_guards = _select_guards(
            suite, name_filter, shard=shard
        )
    need_lean = bool(mir_guards or audit_guards or boundary_guards)
    if diff_base is not None:
        assert cone is not None
        if lean_only and not need_lean and extract_guards:
            raise RuntimeError(
                f"--diff-base selected {len(extract_guards)} extract_guards "
                "and 0 Lean guards, which cannot run under --lean-only"
            )
        if not need_lean and not extract_guards:
            report: dict[str, object] = {
                "total": 0,
                "killed": 0,
                "survived": 0,
                "errors": 0,
                "kill_rate_pct": 0.0,
                "baseline_sec": 0.0,
                "total_sec": round(time.monotonic() - t_start, 3),
                "skipped_suites": [],
                "skipped_reason": None,
                "results": [],
                "diff_cone": cone.to_report_dict(lean_only=lean_only),
            }
            return report
    else:
        if lean_only and not need_lean:
            raise RuntimeError(
                f"no Lean guards matched suite={suite!r} filter={name_filter!r} "
                "under --lean-only"
            )
        if not need_lean and not extract_guards:
            raise RuntimeError(
                f"no guards matched suite={suite!r} filter={name_filter!r}"
            )

    if need_lean and lean_bin is None:
        raise RuntimeError(
            "Lean binary is required for mir_semantics / audit_* suites"
        )

    trusted_lean_dir = anneal_root / "trusted/lean"
    fixtures_dir = anneal_root / "ci/fixtures/guard_mutation"
    results: list[GuardResult] = []
    skipped_suites: list[str] = []
    baseline_sec = 0.0

    with tempfile.TemporaryDirectory(prefix="anneal-gmut-base-") as base_tmp:
        base_path = Path(base_tmp)
        base_olean_dir = base_path / "olean"
        base_olean_dir.mkdir()

        # --------------------------------------------------------------
        # Suite 1: Trusted/MirSemantics/ baseline + mutants
        # --------------------------------------------------------------
        if mir_guards:
            assert lean_bin is not None
            t_base = time.monotonic()
            for mod in (*BASE_TRUSTED_MODULES, *BASELINE_SEMANTICS_MODULES):
                res = _compile_module(
                    lean_bin,
                    trusted_lean_dir,
                    mod,
                    base_olean_dir,
                    lean_path=[base_olean_dir],
                    timeout_sec=timeout_sec,
                )
                if res.returncode != 0:
                    raise RuntimeError(
                        f"baseline trusted module {mod} failed to compile:\n"
                        f"{res.stdout}\n{res.stderr}"
                    )

            # Verify baseline helpers, positive sanity checks, and every
            # negative refutation module pass cleanly on unmodified TCB.
            needed_fixtures = sorted({g.fixture_module for g in mir_guards})
            needed_sanity = sorted({g.sanity_module for g in mir_guards})
            baseline_fixture_mods: list[str] = [
                *FIXTURE_HELPERS_END_TO_END,
                *needed_sanity,
                *needed_fixtures,
            ]
            for mod in baseline_fixture_mods:
                f_src = (fixtures_dir / f"{mod}.lean").read_text(
                    encoding="utf-8"
                )
                bad_toks = _find_forbidden_fixture_tokens(f_src)
                if bad_toks:
                    raise RuntimeError(
                        f"baseline fixture {mod}.lean contains forbidden "
                        f"tokens: {bad_toks}"
                    )
                res = _compile_module(
                    lean_bin,
                    fixtures_dir,
                    mod,
                    base_olean_dir,
                    lean_path=[base_olean_dir],
                    timeout_sec=timeout_sec,
                )
                combined = res.stdout + "\n" + res.stderr
                if res.returncode != 0 or "uses 'sorry'" in combined:
                    raise RuntimeError(
                        f"baseline fixture {mod} failed on unmodified TCB "
                        f"(rc={res.returncode}):\n{combined}"
                    )
            baseline_sec += time.monotonic() - t_base

            worker_count = max(1, min(jobs, len(mir_guards)))
            with ThreadPoolExecutor(max_workers=worker_count) as pool:
                future_map = {
                    pool.submit(
                        _check_one_mir_guard,
                        guard,
                        anneal_root=anneal_root,
                        lean_bin=lean_bin,
                        base_olean_dir=base_olean_dir,
                        fixtures_dir=fixtures_dir,
                        timeout_sec=timeout_sec,
                    ): guard
                    for guard in mir_guards
                }
                mir_by_id: dict[str, GuardResult] = {}
                for fut in as_completed(future_map):
                    res = fut.result()
                    mir_by_id[res.guard_id] = res
            results.extend(mir_by_id[g.guard_id] for g in mir_guards)

        # --------------------------------------------------------------
        # Suite 2 & 3: Audit header and boundary guards
        # --------------------------------------------------------------
        if audit_guards or boundary_guards:
            assert lean_bin is not None
            t_audit_base = time.monotonic()
            sysroot = _query_lean_sysroot(lean_bin, timeout_sec)
            tb_olean_dir = base_path / "tb_olean"
            tb_olean_dir.mkdir()
            tb_src_dir = anneal_root / "trusted/audit"
            compiled_mods: set[str] = set()
            for guard in audit_guards:
                mod_name = _audit_entry_module_for_target(guard.target_file)
                if mod_name not in compiled_mods:
                    _compile_baseline_audit_module(
                        lean_bin,
                        tb_src_dir,
                        mod_name,
                        tb_olean_dir,
                        timeout_sec=timeout_sec,
                    )
                    compiled_mods.add(mod_name)
                check_dir = base_path / f"base_{guard.guard_id}"
                check_dir.mkdir()
                rc, parsed, out = _run_audit_headers(
                    lean_bin,
                    tb_olean_dir,
                    sysroot,
                    guard.negative_source,
                    check_dir,
                    module_name=mod_name,
                    timeout_sec=timeout_sec,
                )
                if not (
                    rc == 1
                    and isinstance(parsed, dict)
                    and parsed.get("ok") is False
                    and parsed.get("category") == "policy"
                ):
                    raise RuntimeError(
                        f"baseline {mod_name} did not policy-reject "
                        f"{guard.guard_id}: rc={rc} parsed={parsed!r} out={out}"
                    )

            spec_reqs: dict[str, dict[str, object]] = {}
            target_reqs: dict[str, dict[str, object]] = {}
            audit_reqs: dict[str, dict[str, object]] = {}
            if boundary_guards:
                if "TrustedBoundary" not in compiled_mods:
                    _compile_baseline_audit_module(
                        lean_bin,
                        tb_src_dir,
                        "TrustedBoundary",
                        tb_olean_dir,
                        timeout_sec=timeout_sec,
                    )
                    compiled_mods.add("TrustedBoundary")
                fixtures_root = base_path / "boundary_fixtures"
                fixtures_root.mkdir()
                spec_reqs, target_reqs, audit_reqs = _build_boundary_fixtures(
                    anneal_root=anneal_root,
                    lean_bin=lean_bin,
                    tb_olean_dir=tb_olean_dir,
                    sysroot=sysroot,
                    fixtures_root=fixtures_root,
                    timeout_sec=timeout_sec,
                )
                for sanity_name, sanity_req in (
                    ("spec_sanity", spec_reqs["spec_sanity"]),
                    ("target_sanity", target_reqs["target_sanity"]),
                    ("audit_sanity", audit_reqs["audit_sanity"]),
                ):
                    s_dir = base_path / f"base_{sanity_name}"
                    s_dir.mkdir()
                    s_rc, s_parsed, s_out = _run_tb_request(
                        lean_bin,
                        tb_olean_dir,
                        sanity_req,
                        s_dir,
                        tag=sanity_name,
                        timeout_sec=timeout_sec,
                    )
                    if (
                        s_rc != 0
                        or not isinstance(s_parsed, dict)
                        or s_parsed.get("ok") is not True
                    ):
                        raise RuntimeError(
                            f"baseline boundary sanity {sanity_name} failed: "
                            f"rc={s_rc} parsed={s_parsed!r} out={s_out}"
                        )
                for guard in boundary_guards:
                    req_map = (
                        spec_reqs
                        if guard.mode == "spec-preflight"
                        else target_reqs
                        if guard.mode == "target-audit"
                        else audit_reqs
                    )
                    neg_req = req_map[guard.fixture_id]
                    b_dir = base_path / f"base_{guard.guard_id}"
                    b_dir.mkdir()
                    rc, parsed, out = _run_tb_request(
                        lean_bin,
                        tb_olean_dir,
                        neg_req,
                        b_dir,
                        tag="base_neg",
                        timeout_sec=timeout_sec,
                    )
                    if not (
                        rc == 1
                        and isinstance(parsed, dict)
                        and parsed.get("ok") is False
                        and parsed.get("category") == "policy"
                    ):
                        raise RuntimeError(
                            f"baseline TrustedBoundary did not policy-reject "
                            f"{guard.guard_id}: rc={rc} parsed={parsed!r} "
                            f"out={out}"
                        )
            baseline_sec += time.monotonic() - t_audit_base

            # Cap concurrent `TrustedBoundary.lean` compilations to 2 workers
            # to keep peak memory bounded on 4-vCPU CI runners.
            total_tb = len(audit_guards) + len(boundary_guards)
            audit_workers = max(1, min(jobs, 2, total_tb))
            with ThreadPoolExecutor(max_workers=audit_workers) as pool:
                if audit_guards:
                    future_map = {
                        pool.submit(
                            _check_one_audit_guard,
                            guard,
                            anneal_root=anneal_root,
                            lean_bin=lean_bin,
                            sysroot=sysroot,
                            base_olean_dir=tb_olean_dir,
                            timeout_sec=timeout_sec,
                        ): guard
                        for guard in audit_guards
                    }
                    audit_by_id: dict[str, GuardResult] = {}
                    for fut in as_completed(future_map):
                        res = fut.result()
                        audit_by_id[res.guard_id] = res
                    results.extend(audit_by_id[g.guard_id] for g in audit_guards)
                if boundary_guards:
                    b_future_map = {
                        pool.submit(
                            _check_one_boundary_guard,
                            guard,
                            anneal_root=anneal_root,
                            lean_bin=lean_bin,
                            sanity_req=(
                                spec_reqs["spec_sanity"]
                                if guard.mode == "spec-preflight"
                                else target_reqs["target_sanity"]
                                if guard.mode == "target-audit"
                                else audit_reqs["audit_sanity"]
                            ),
                            negative_req=(
                                spec_reqs[guard.fixture_id]
                                if guard.mode == "spec-preflight"
                                else target_reqs[guard.fixture_id]
                                if guard.mode == "target-audit"
                                else audit_reqs[guard.fixture_id]
                            ),
                            base_olean_dir=tb_olean_dir,
                            timeout_sec=timeout_sec,
                        ): guard
                        for guard in boundary_guards
                    }
                    boundary_by_id: dict[str, GuardResult] = {}
                    for fut in as_completed(b_future_map):
                        res = fut.result()
                        boundary_by_id[res.guard_id] = res
                    results.extend(
                        boundary_by_id[g.guard_id] for g in boundary_guards
                    )

        # --------------------------------------------------------------
        # Suite 4: trusted/rustc-capture/src/ extraction & profile guards
        # --------------------------------------------------------------
        if extract_guards:
            if lean_only:
                print(
                    "NOTE: skipping extract_guards suite (--lean-only "
                    "requested)",
                    file=sys.stderr,
                )
                skipped_suites.append("extract_guards")
                toolchain = None
            else:
                toolchain = _resolve_extract_toolchain(
                    anneal_root, rustc_bin, timeout_sec
                )
                if toolchain is None:
                    if (
                        suite == "extract_guards"
                        or rustc_bin is not None
                        or not need_lean
                    ):
                        raise RuntimeError(
                            "pinned nightly rustc with rustc-dev (matching "
                            "trusted/rustc-capture/src/ir/mod.rs COMPILER_COMMIT) "
                            "and cargo on an x86_64-unknown-linux-gnu host "
                            "are required for extract_guards; pass --rustc "
                            "<path> or set RUSTC"
                        )
                    print(
                        "NOTE: skipping extract_guards suite (pinned "
                        "x86_64-unknown-linux-gnu nightly rustc with "
                        "rustc-dev not available in environment)",
                        file=sys.stderr,
                    )
                    skipped_suites.append("extract_guards")
            if toolchain is not None:
                r_bin, c_bin, r_sysroot, host_triple = toolchain
                t_ext_base = time.monotonic()
                need_capture = any(g.mode == "capture" for g in extract_guards)
                need_unit = any(g.mode == "unit" for g in extract_guards)
                base_target_dir = base_path / "extract_target"
                cap_bin, unit_bin, deps_dirs, extern_rlibs = (
                    _build_extract_baseline(
                        anneal_root=anneal_root,
                        rustc_bin=r_bin,
                        cargo_bin=c_bin,
                        sysroot=r_sysroot,
                        host_triple=host_triple,
                        base_target_dir=base_target_dir,
                        need_capture=need_capture,
                        need_unit=need_unit,
                        timeout_sec=timeout_sec,
                    )
                )
                ext_env = _extract_subprocess_env(
                    r_bin, r_sysroot, base_target_dir, host_triple
                )

                if need_unit:
                    assert unit_bin is not None
                    needed_tests = sorted(
                        {
                            t
                            for g in extract_guards
                            if g.mode == "unit"
                            for t in (g.sanity_unit_test, g.unit_test_name)
                        }
                    )
                    for test_name in needed_tests:
                        u_rc, u_out = _run_extract_unit_test(
                            unit_bin,
                            test_name,
                            work_dir=base_target_dir,
                            env=ext_env,
                            timeout_sec=timeout_sec,
                        )
                        if u_rc != 0 or "1 passed; 0 failed" not in u_out:
                            raise RuntimeError(
                                f"baseline rustc-capture unit test {test_name} "
                                f"failed (rc={u_rc}):\n{u_out[-500:]}"
                            )

                if need_capture:
                    assert cap_bin is not None
                    ext_base_work = base_path / "extract_base_work"
                    ext_base_work.mkdir()
                    for s_scope in sorted(
                        {
                            "crate" if g.capture_scope == "crate" else "select"
                            for g in extract_guards
                            if g.mode == "capture"
                        }
                    ):
                        s_rc, s_parsed, s_out = _run_extract_capture(
                            cap_bin,
                            EXTRACT_POSITIVE_SANITY_SOURCE,
                            capture_scope=s_scope,
                            select_root="selected",
                            instantiate_json="",
                            work_dir=ext_base_work,
                            tag=f"sanity_{s_scope}",
                            sysroot=r_sysroot,
                            host_triple=host_triple,
                            env=ext_env,
                            timeout_sec=timeout_sec,
                        )
                        if (
                            s_rc != 0
                            or not isinstance(s_parsed, dict)
                            or s_parsed.get("status") != "captured"
                        ):
                            raise RuntimeError(
                                f"baseline capture sanity ({s_scope}) failed "
                                f"(rc={s_rc}, parsed={s_parsed!r}):\n"
                                f"{s_out[-400:]}"
                            )
                    if any(
                        g.exclude_traits
                        for g in extract_guards
                        if g.mode == "capture"
                    ):
                        x_rc, x_parsed, x_out = _run_extract_capture(
                            cap_bin,
                            EXCLUDE_TRAIT_POSITIVE_SANITY_SOURCE,
                            capture_scope="crate",
                            select_root="selected",
                            instantiate_json="",
                            exclude_traits=EXCLUDE_TRAIT_POSITIVE_SANITY_TRAITS,
                            work_dir=ext_base_work,
                            tag="sanity_exclude_trait",
                            sysroot=r_sysroot,
                            host_triple=host_triple,
                            env=ext_env,
                            timeout_sec=timeout_sec,
                        )
                        if (
                            x_rc != 0
                            or not isinstance(x_parsed, dict)
                            or x_parsed.get("status") != "captured"
                        ):
                            raise RuntimeError(
                                "baseline capture sanity (exclude-trait) failed "
                                f"(rc={x_rc}, parsed={x_parsed!r}):\n"
                                f"{x_out[-400:]}"
                            )
                    capture_guards = [
                        g for g in extract_guards if g.mode == "capture"
                    ]
                    base_workers = max(1, min(jobs, len(capture_guards)))

                    def _verify_base_capture(guard: ExtractGuard) -> None:
                        b_rc, b_parsed, b_out = _run_extract_capture(
                            cap_bin,
                            guard.negative_source,
                            capture_scope=guard.capture_scope,
                            select_root=guard.select_root,
                            instantiate_json=guard.instantiate_json,
                            allow_unstable_features=guard.allow_unstable_features,
                            allow_foreign_exports=guard.allow_foreign_exports,
                            stdlib_crate=guard.stdlib_crate,
            panic_strategy=guard.panic_strategy,
                            exclude_traits=guard.exclude_traits,
                            work_dir=ext_base_work,
                            tag=f"neg_{guard.guard_id}",
                            sysroot=r_sysroot,
                            host_triple=host_triple,
                            env=ext_env,
                            timeout_sec=timeout_sec,
                        )
                        b_status = (
                            b_parsed.get("status")
                            if isinstance(b_parsed, dict)
                            else None
                        )
                        if guard.mutant_lean_needle:
                            b_verdict = _classify_lean_needle_capture(
                                b_rc, b_parsed, guard.mutant_lean_needle
                            )
                            if b_verdict != "absent":
                                raise RuntimeError(
                                    f"baseline anneal-rustc-capture did not "
                                    f"capture {guard.guard_id} without "
                                    f"{guard.mutant_lean_needle!r} in "
                                    f"Captured.lean ({b_verdict}, rc={b_rc}, "
                                    f"status={b_status!r}):\n{b_out[-400:]}"
                                )
                            return
                        b_diag = _extract_diag_text(b_parsed)
                        if b_rc != 1 or b_status != guard.expected_baseline_status:
                            raise RuntimeError(
                                f"baseline anneal-rustc-capture did not "
                                f"reject {guard.guard_id} with exit code 1 "
                                f"and status "
                                f"{guard.expected_baseline_status!r} "
                                f"(rc={b_rc}, status={b_status!r}):\n"
                                f"{b_out[-400:]}"
                            )
                        diag_haystack = (
                            b_out
                            if guard.expected_baseline_status == "compiler_failed"
                            else b_diag
                        )
                        if (
                            guard.expected_baseline_diagnostic
                            and guard.expected_baseline_diagnostic
                            not in diag_haystack
                        ):
                            raise RuntimeError(
                                f"baseline rejection for {guard.guard_id} "
                                f"lacked expected diagnostic "
                                f"{guard.expected_baseline_diagnostic!r}; "
                                f"got: {diag_haystack[:300]!r}"
                            )

                    with ThreadPoolExecutor(max_workers=base_workers) as pool:
                        futs = [
                            pool.submit(_verify_base_capture, g)
                            for g in capture_guards
                        ]
                        for fut in as_completed(futs):
                            fut.result()
                baseline_sec += time.monotonic() - t_ext_base

                ext_workers = max(1, min(jobs, len(extract_guards)))
                with ThreadPoolExecutor(max_workers=ext_workers) as pool:
                    e_future_map = {
                        pool.submit(
                            _check_one_extract_guard,
                            guard,
                            anneal_root=anneal_root,
                            rustc_bin=r_bin,
                            sysroot=r_sysroot,
                            host_triple=host_triple,
                            deps_dirs=deps_dirs,
                            extern_rlibs=extern_rlibs,
                            timeout_sec=timeout_sec,
                        ): guard
                        for guard in extract_guards
                    }
                    ext_by_id: dict[str, GuardResult] = {}
                    for fut in as_completed(e_future_map):
                        res = fut.result()
                        ext_by_id[res.guard_id] = res
                results.extend(ext_by_id[g.guard_id] for g in extract_guards)

    total = len(results)
    killed = sum(1 for r in results if r.status == "KILLED")
    survived = sum(1 for r in results if r.status == "SURVIVED")
    errors = sum(1 for r in results if r.status == "ERROR")
    report: dict[str, object] = {
        "total": total,
        "killed": killed,
        "survived": survived,
        "errors": errors,
        "kill_rate_pct": (100.0 * killed / total) if total else 0.0,
        "baseline_sec": round(baseline_sec, 3),
        "total_sec": round(time.monotonic() - t_start, 3),
        "skipped_suites": skipped_suites,
        "skipped_reason": (
            "--lean-only requested"
            if lean_only and skipped_suites
            else ("toolchain unavailable" if skipped_suites else None)
        ),
        "results": [asdict(r) for r in results],
    }
    if shard is not None:
        report["shard"] = f"{shard[0]}/{shard[1]}"
    if cone is not None:
        report["diff_cone"] = cone.to_report_dict(lean_only=lean_only)
    return report


def _default_anneal_root() -> Path:
    return Path(__file__).resolve().parent.parent


def _resolve_lean_binary(explicit: str | Path | None) -> Path:
    if explicit is not None:
        cand = _resolve_executable_token(explicit)
        if cand is None:
            raise SystemExit(f"Lean binary not found: {explicit}")
        return cand
    env_lean = os.environ.get("ANNEAL_LEAN")
    if env_lean:
        cand = _resolve_executable_token(env_lean)
        if cand is not None:
            return cand
    found = shutil.which("lean")
    if found:
        return Path(os.path.abspath(found))
    raise SystemExit(
        "Lean binary not specified; pass --lean <path> or set ANNEAL_LEAN"
    )


def _format_summary(report: dict[str, object]) -> str:
    lines: list[str] = []
    diff_cone = report.get("diff_cone")
    if isinstance(diff_cone, dict):
        mode = (
            "committed-only"
            if diff_cone.get("committed_only")
            else "committed+working-tree"
        )
        base_sha = str(diff_cone.get("base_sha") or "")
        mb_sha = str(diff_cone.get("merge_base_sha") or "")
        sel_by_suite = diff_cone.get("selected_by_suite", {})
        cat_totals = diff_cone.get("catalog_totals", {})
        lines.append(
            f"Diff-base cone selection (--diff-base {diff_cone.get('diff_base')}, "
            f"base={base_sha[:12] or 'n/a'}, merge-base={mb_sha[:12] or 'n/a'}, "
            f"mode={mode}):"
        )
        changed = diff_cone.get("changed_files", [])
        file_reasons = diff_cone.get("file_reasons", {})
        if isinstance(changed, list):
            lines.append(f"  Changed files ({len(changed)}):")
            if not changed:
                lines.append("    (none)")
            else:
                for rel in changed:
                    freasons = (
                        file_reasons.get(rel, [])
                        if isinstance(file_reasons, dict)
                        else []
                    )
                    rtxt = "; ".join(freasons) if freasons else "unclassified"
                    lines.append(f"    - {rel}: {rtxt}")
        fallbacks = diff_cone.get("full_fallback_suites", [])
        if isinstance(fallbacks, list) and fallbacks:
            lines.append(
                "  Fail-closed full-suite fallback: " + ", ".join(fallbacks)
            )
        excluded_by_suite = diff_cone.get("excluded_by_suite", {})
        if isinstance(excluded_by_suite, dict) and excluded_by_suite:
            excl = ", ".join(
                f"{k}={v}" for k, v in sorted(excluded_by_suite.items())
            )
            lines.append(
                f"  Excluded by --suite {diff_cone.get('suite')}: {excl}"
            )
        if isinstance(sel_by_suite, dict) and isinstance(cat_totals, dict):
            lines.append(
                f"  Selected guards: {diff_cone.get('selected_total')}/"
                f"{diff_cone.get('catalog_total')} "
                f"(mir_semantics={sel_by_suite.get('mir_semantics', 0)}/"
                f"{cat_totals.get('mir_semantics', 0)}, "
                f"audit_headers={sel_by_suite.get('audit_headers', 0)}/"
                f"{cat_totals.get('audit_headers', 0)}, "
                f"audit_boundary={sel_by_suite.get('audit_boundary', 0)}/"
                f"{cat_totals.get('audit_boundary', 0)}, "
                f"extract_guards={sel_by_suite.get('extract_guards', 0)}/"
                f"{cat_totals.get('extract_guards', 0)})"
            )
    for entry in report["results"]:  # type: ignore[index]
        lines.append(
            f"[{entry['status']:8s}] ({entry['suite']:14s}) "
            f"{entry['guard_id']:42s} {entry['duration_sec']:5.2f}s  "
            f"{entry['detail']}"
        )
    skipped = report.get("skipped_suites")
    if isinstance(skipped, list) and skipped:
        reason = report.get("skipped_reason") or "toolchain unavailable"
        lines.append(f"Skipped suites ({reason}): {', '.join(skipped)}")
    if isinstance(diff_cone, dict) and report["total"] == 0:
        lines.append(
            "Guard-mutation summary: 0/0 guards selected by --diff-base "
            f"(no affected guards; baseline {report['baseline_sec']:.2f}s, "
            f"total {report['total_sec']:.2f}s)"
        )
    else:
        lines.append(
            f"Guard-mutation summary: {report['killed']}/{report['total']} killed "
            f"({report['kill_rate_pct']:.1f}%), {report['survived']} survived, "
            f"{report['errors']} errors "
            f"(baseline {report['baseline_sec']:.2f}s, total {report['total_sec']:.2f}s)"
        )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Run single-guard mutation checks against Trusted/MirSemantics/, "
            "TrustedBoundary.lean, and trusted/rustc-capture/src/."
        )
    )
    parser.add_argument(
        "--anneal-root",
        type=Path,
        default=_default_anneal_root(),
        help="Path to the `anneal/` directory (defaults to script parent).",
    )
    parser.add_argument(
        "--lean",
        type=str,
        default=None,
        help="Path to the pinned `lean` executable (falls back to ANNEAL_LEAN / PATH).",
    )
    parser.add_argument(
        "--rustc",
        type=str,
        default=None,
        help=(
            "Path to the pinned nightly `rustc` with `rustc-dev` for "
            "extract_guards (falls back to RUSTC / PATH)."
        ),
    )
    parser.add_argument(
        "--suite",
        choices=(
            "all",
            "mir_semantics",
            "audit_headers",
            "audit_boundary",
            "extract_guards",
        ),
        default="all",
        help="Which guard-mutation suite(s) to execute.",
    )
    parser.add_argument(
        "--filter",
        dest="name_filter",
        default=None,
        help="Optional substring filter on guard_id.",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=min(4, os.cpu_count() or 1),
        help="Maximum parallel worker threads (default: min(4, CPU count)).",
    )
    parser.add_argument(
        "--timeout-sec",
        type=int,
        default=60,
        help="Per-invocation timeout in seconds (default: 60).",
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional file path to write the structured JSON report.",
    )
    parser.add_argument(
        "--lean-only",
        action="store_true",
        help=(
            "Execute only the Lean suites (mir_semantics, audit_headers, "
            "audit_boundary) without probing rustc or reading "
            "trusted/rustc-capture/src/."
        ),
    )
    parser.add_argument(
        "--shard",
        type=str,
        default=None,
        help=(
            "Optional 1-based `<index>/<total>` deterministic round-robin shard "
            "partition applied independently within each selected suite."
        ),
    )
    parser.add_argument(
        "--diff-base",
        type=str,
        default=None,
        help=(
            "Developer-only option: select only the fail-closed guard cone "
            "affected by changes relative to <git-ref> (`<git-ref>...HEAD` "
            "plus uncommitted/untracked working-tree files unless "
            "--committed-only is set). Cannot be combined with --shard or "
            "--filter."
        ),
    )
    parser.add_argument(
        "--committed-only",
        action="store_true",
        help=(
            "With --diff-base, ignore uncommitted/untracked working-tree "
            "changes and inspect only `<diff-base>...HEAD`."
        ),
    )
    parser.add_argument(
        "--list-selected",
        action="store_true",
        help=(
            "With --diff-base, validate static catalog invariants, print the "
            "selected guard cone and selection reasons, and exit 0."
        ),
    )
    parser.add_argument(
        "--list",
        action="store_true",
        help="Validate static catalog invariants, list all guards, and exit.",
    )
    args = parser.parse_args(argv)
    if args.committed_only and args.diff_base is None:
        print(
            "ERROR: --committed-only requires --diff-base",
            file=sys.stderr,
        )
        return 2
    if args.list_selected and args.diff_base is None:
        print(
            "ERROR: --list-selected requires --diff-base",
            file=sys.stderr,
        )
        return 2
    if args.diff_base is not None and args.shard is not None:
        print(
            "ERROR: --diff-base cannot be combined with --shard",
            file=sys.stderr,
        )
        return 2
    if args.diff_base is not None and args.name_filter is not None:
        print(
            "ERROR: --diff-base cannot be combined with --filter",
            file=sys.stderr,
        )
        return 2
    if args.diff_base is not None:
        try:
            _validate_git_ref(args.diff_base)
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
    shard: tuple[int, int] | None = None
    if args.shard is not None:
        try:
            shard = _parse_shard_spec(args.shard)
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
    anneal_root = Path(os.path.abspath(args.anneal_root))
    json_out = (
        Path(os.path.abspath(args.json_out))
        if args.json_out is not None
        else None
    )

    if args.diff_base is not None and (args.list_selected or args.list):
        if args.lean_only and args.suite == "extract_guards":
            print(
                "ERROR: --lean-only cannot be combined with "
                "--suite extract_guards",
                file=sys.stderr,
            )
            return 1
        errors = validate_catalog_invariants(
            anneal_root, lean_only=args.lean_only
        )
        if errors:
            for err in errors:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        try:
            cone = select_guards_for_diff_base(
                anneal_root=anneal_root,
                diff_base=args.diff_base,
                suite=args.suite,
                committed_only=args.committed_only,
                timeout_sec=args.timeout_sec,
            )
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
        except (RuntimeError, subprocess.SubprocessError) as exc:
            print(f"FAIL: {exc}", file=sys.stderr)
            return 1
        print(_format_diff_cone_summary(cone, lean_only=args.lean_only))
        need_lean_cone = bool(
            cone.mir_guards or cone.audit_guards or cone.boundary_guards
        )
        if args.lean_only and not need_lean_cone and cone.extract_guards:
            print(
                f"ERROR: --diff-base selected {len(cone.extract_guards)} "
                "extract_guards and 0 Lean guards, which cannot run under "
                "--lean-only",
                file=sys.stderr,
            )
            return 1
        listed_ext = () if args.lean_only else cone.extract_guards
        for suite_label, seq in (
            ("mir_semantics", cone.mir_guards),
            ("audit_headers", cone.audit_guards),
            ("audit_boundary", cone.boundary_guards),
            ("extract_guards", listed_ext),
        ):
            for g in seq:
                greasons = cone.guard_reasons.get(g.guard_id, ())
                rtxt = f"  [{'; '.join(greasons)}]" if greasons else ""
                print(f"{suite_label:14s} {g.guard_id:42s} {g.target_file}{rtxt}")
        if args.lean_only and cone.extract_guards:
            print("Skipped suites (--lean-only requested): extract_guards")
        print(
            f"Selected guards: {cone.selected_total(lean_only=args.lean_only)}/"
            f"{cone.catalog_total(lean_only=args.lean_only)}"
        )
        return 0

    if args.list:
        if args.lean_only and args.suite == "extract_guards":
            print(
                "ERROR: --lean-only cannot be combined with "
                "--suite extract_guards",
                file=sys.stderr,
            )
            return 1
        errors = validate_catalog_invariants(
            anneal_root, lean_only=args.lean_only
        )
        if errors:
            for err in errors:
                print(f"ERROR: {err}", file=sys.stderr)
            return 1
        mir_guards, audit_guards, boundary_guards, extract_guards = (
            _select_guards(args.suite, args.name_filter, shard=shard)
        )
        if args.lean_only:
            extract_guards = []
        total = (
            len(mir_guards)
            + len(audit_guards)
            + len(boundary_guards)
            + len(extract_guards)
        )
        if total == 0:
            print(
                f"ERROR: no guards matched suite={args.suite!r} "
                f"filter={args.name_filter!r} shard={args.shard!r}",
                file=sys.stderr,
            )
            return 1
        for g in mir_guards:
            print(f"mir_semantics  {g.guard_id:42s} {g.target_file}")
        for g in audit_guards:
            print(f"audit_headers  {g.guard_id:42s} {g.target_file}")
        for g in boundary_guards:
            print(f"audit_boundary {g.guard_id:42s} {g.target_file}")
        for g in extract_guards:
            print(f"extract_guards {g.guard_id:42s} {g.target_file}")
        print(f"Total cataloged guards: {total}")
        return 0

    precomputed_cone: DiffConeSelection | None = None
    if args.diff_base is not None:
        if args.lean_only and args.suite == "extract_guards":
            print(
                "FAIL: --lean-only cannot be combined with "
                "--suite extract_guards",
                file=sys.stderr,
            )
            return 1
        try:
            precomputed_cone = select_guards_for_diff_base(
                anneal_root=anneal_root,
                diff_base=args.diff_base,
                suite=args.suite,
                committed_only=args.committed_only,
                timeout_sec=args.timeout_sec,
            )
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
        except (RuntimeError, subprocess.SubprocessError) as exc:
            print(f"FAIL: {exc}", file=sys.stderr)
            return 1
        need_lean = bool(
            precomputed_cone.mir_guards
            or precomputed_cone.audit_guards
            or precomputed_cone.boundary_guards
        )
    else:
        mir_g, audit_g, boundary_g, _ = _select_guards(
            args.suite, args.name_filter, shard=shard
        )
        need_lean = bool(mir_g or audit_g or boundary_g)
    lean_bin = _resolve_lean_binary(args.lean) if need_lean else None
    try:
        report = run_guard_mutation_suite(
            anneal_root=anneal_root,
            lean_bin=lean_bin,
            rustc_bin=args.rustc,
            suite=args.suite,
            lean_only=args.lean_only,
            name_filter=args.name_filter,
            shard=shard,
            diff_base=args.diff_base,
            committed_only=args.committed_only,
            _precomputed_cone=precomputed_cone,
            jobs=args.jobs,
            timeout_sec=args.timeout_sec,
        )
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    except (RuntimeError, subprocess.SubprocessError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1

    print(_format_summary(report))
    if json_out is not None:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(
            json.dumps(report, indent=2) + "\n", encoding="utf-8"
        )

    if report["killed"] != report["total"] or report["errors"] != 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
