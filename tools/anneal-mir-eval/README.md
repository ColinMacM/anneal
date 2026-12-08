<!--
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-->

# `anneal-mir-eval`

Pure, `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]` concrete evaluator and
pre-proof counterexample stepper for captured Anneal MIR JSON manifests
(`anneal-rustc-capture` schema version 5, Profile v1 and Profile v2).

## Purpose

`anneal-mir-eval` lives outside `trusted/` and adds zero bytes to
Anneal's soundness trusted computing base (`TCB`). Its role is developer and
CI ergonomics:

1. **Fast pre-proof counterexample discovery**: Exercise captured MIR functions
   on boundary and deterministic pseudorandom inputs before running full Lean
   theorem proving.
2. **Concrete execution trace inspection**: Inspect step-by-step control flow,
   arithmetic/overflow/shift/division UB faults, Profile v1 intra-crate and
   pinned `core::num` calls, and Profile v2 pointer/reference/slice operations
   without spawning a solver or Lean process.
3. **1:1 `Trusted.MirSemantics` alignment and witness classification**:
   - Profile v1 matches `Trusted.MirSemantics.{State,Step,Boundary}` including
     multi-frame intra-crate `Call` (refusing `unsafe fn` callees), pinned
     `SysrootCall`, and unchecked arithmetic.
   - Profile v2 matches `Trusted.MirSemantics.{Layout,Memory,Bytes,Step}`
     including `CallerMemory`, thin and wide slice pointers, `PtrMetadata`,
     `BinOp::Offset`, `CastKind::{PtrToPtr,IntToPtr}`,
     `Rvalue::{UseRetag,Ref,AddressOf,AggregateRangeTo,AggregateRangeFrom}`,
     `CoreCallOp`, multi-frame intra-crate `Call` / `CallNe` /
     `CallVia::{RefPartialEq, BoxClone}` (safe and `unsafe fn` callees, plus
     `-Cpanic=unwind` cleanup and `UnwindResume` propagation and pending
     `BoxClone` heap-buffer retirement) and non-root `Return`, `Assert`
     (`MisalignedPtrDeref`/`NullPtrDeref` -> `Unsupported`; safe panicking
     asserts (`BoundsCheck`, `DivByZero`, `RemByZero`, `Overflow(Div|Rem)`,
     plus `Overflow(Add|Sub|Mul|Shl|Shr)` and `OverflowNeg` when
     `overflow_checks` is enabled) match `evalAssertFailure` without a
     crate-local `#[panic_handler]`, routing `-Cpanic=abort` to `Aborted`,
     `-Cpanic=unwind` `Continue`/`Terminate`/`Unreachable`/`Cleanup` to
     `Unwound`/`Aborted`/`Undefined`/cleanup blocks, and `Unsupported`
     otherwise), chained `Deref` + `Index`/`ConstantIndex`/`Field` place
     projections (reads, writes, `Ref`, `AddressOf`, and copy-hazard spans),
     single-level `PartialTuple` moves, and allocation-checked zero-sized
     memory reads/writes.
   - Shared `&str` (`Ty::Str`) matches `refValidInMem`, `PtrMetadata`, and the
     `&str` arm of `evalRodataRefConstV2`; initialized non-UTF-8 bytes fail
     closed with `Unsupported`, checked with `core::str::from_utf8`. Diverging
     `CoreCallOp::PanicAbort` (`core::panicking::{panic, panic_nounwind}`)
     matches `validatePanicAbortArgs` and `evalCorePanicAbort`, routing
     panics via `eval_unwind_panic_v2` / `propagate_unwind_v2` without a
     crate-local `#[panic_handler]`, and failing closed as `Unsupported`
     otherwise.
   - `Option<T>` locals (`T` one of `()`, `bool`, a reference, an integer,
     or a raw pointer, per `isOptionPayloadSupportedV2`) match
     `Rvalue::AggregateOption`, `Discriminant` (an `isize` variant index),
     the `.downcast 1` then `.field 0` payload copy (`Undefined` on `None`),
     and the `NumChecked{Add,Sub,Mul}` and `OptionUnwrap` core calls. On
     `None`, `OptionUnwrap` checks destination liveness first (`Undefined` on
     a dead destination) and otherwise matches `eval_unwind_panic_v2` /
     `propagate_unwind_v2`. Full-body Profile v2 evaluation reaches
     `ScalarClone`, scalar `MemReplace`, `SliceIndexRangeFrom`,
     `SliceSplitAt`, `SliceIsEmpty`, `SliceGetUncheckedIndex` on integer
     slices, `RefIntPartialEq`, `UnitPartialEq`, and scalar `PartialEqNe`.
     Direct calls via `exec_core_call_with_mem_outcome` also evaluate
     `Option{IsSome,IsNone,Take}`, `TryBranch*`, `FromResidual*`,
     `SliceIndexRange`, `SliceGetUncheckedRange*`, and `ArrayEq` (and
     `&Option<T>`, `Range`, `&[T; N]`, and `AdtEnum` forms of the other
     core calls), while full-body evaluation still fails closed until those
     local types are admitted. `Option` values remain immediate under
     strict Profile v1.
   - Pure `core` scalar and byte helpers (`NumIsMultipleOf`,
     `NumNextMultipleOf`, `NumDivCeil`, `NumChecked{Add,Mul,Sub,Shl}`,
     `NumSaturatingAdd`, `NumWrapping{Shl,Shr}`, `NumLeadingZeros`,
     `NumCountOnes`, `NumTrailingZeros`, `NumNextPowerOfTwo`,
     `NumOverflowing{Add,Sub,Mul}`, `Cmp{Min,Max}`, `MemSizeOf`,
     `DefaultVal` for integers and booleans, and `Int{To,From}LeBytes`)
     evaluate under Profile v2 matching `Trusted.MirSemantics.CoreContracts`.
   - Profile v2 evaluates `ProjectionElem::{Index, ConstantIndex}` reads,
     borrows, copy-hazard checks, and projected discriminants across slices,
     fixed-size arrays, structs, recursive ADTs, and payload enums; projected
     writes across slices, fixed-size arrays, structs, and recursive ADTs
     (rejecting `Downcast` destinations); and projected drops on fixed-size
     arrays, structs, recursive ADTs, and payload enums (slice-element drops
     remain deferred).
   - Captured constructs that full-body evaluation does not model yet
     (array aggregates and repeats, `Range` locals and `AggregateRange`,
     `Unsize` casts, and read-only data constants other than `&str`) still
     parse, and evaluating them fails closed with `Unsupported`.
   - Every `Undefined` counterexample is explicitly classified as either
     `replayable_miri_ub` (concrete Rust/Miri UB) or `model_only_unreplayed`
     (documented conservative `Trusted.MirSemantics` over-approximation or
     synthetic artifact) so replay gates never bypass or misreport unreplayed
     witness classes.
4. **Portable core library**: Zero OS/filesystem dependencies in the library
   crate (`cargo check --lib --target wasm32-unknown-unknown`).

## CLI Usage

By default, CLI subcommands auto-select Profile v1 or Profile v2 from
`program.mir_profile_version` (overrideable with `--strict-v1` or
`--profile-v2`) and skip `unsafe fn` bodies during `probe` unless
`--include-unsafe` is passed (because `probe` explores unconstrained boundary
and random inputs without caller safety preconditions).

```bash
# List bodies in a captured manifest
cargo run --manifest-path tools/anneal-mir-eval/Cargo.toml -- \
  list path/to/capture.json

# Evaluate a specific body with concrete arguments (or --query <query.json>)
cargo run --manifest-path tools/anneal-mir-eval/Cargo.toml -- \
  eval path/to/capture.json --body 0 --arg "[10,20,30,40]" --arg 2 \
  [--endian big|little] [--strict-v1 | --profile-v2] \
  [--panic abort|unwind] [--overflow-checks] [--trace]

# Probe bodies for concrete undefined behavior counterexamples
cargo run --manifest-path tools/anneal-mir-eval/Cargo.toml -- \
  probe path/to/capture.json --all --cases 256 \
  [--endian big|little] [--strict-v1 | --profile-v2] \
  [--panic abort|unwind] [--overflow-checks] \
  [--find-panic] [--include-unsafe] [--json]

# Shorthand for panic-counterexample synthesis (`probe --find-panic`)
cargo run --manifest-path tools/anneal-mir-eval/Cargo.toml -- \
  --find-panic path/to/capture.json [--body <idx|identity> | --all] \
  [--panic abort|unwind] [--overflow-checks] [--json]
```

All `probe` runs (with or without `--find-panic`) use length-stratified
byte-slice sampling (`0..=128` bytes with protocol-boundary weights at
`0, 1, 19, 20, 24, 40, 60`, boundary candidates at lengths
`19, 20, 24, 40, 60, 64`, and `0..72` bounds for `RangeTo`/`RangeFrom`).
Passing `--find-panic` (either on `probe` or via the top-level shorthand)
additionally minimizes any discovered `.aborted` witness and emits a Rust
`#[test]` reproducer snippet. With `--json`, `--find-panic` serializes
`Vec<FindPanicReport>` (each entry carrying `report: ProbeReport` and optional
`panic_counterexample` (`PanicCounterexample`) with `body_id`, `identity`,
`counterexample`, and `reproducer_rust`).

For `Option<T>` parameters, non-byte-slice references, raw pointers, or
explicit caller memory (where `--arg` is unsupported), pass `--query
<query.json>` (control the step budget on the CLI via `--fuel <n>`). The file
deserializes `Query` (`args`: tagged `Val` array; optional `caller_mem`:
`CallerMemory` with `allocations` whose `bytes` entries are
`{ "kind": "init", "byte": <u8>, "prov": <u64|null> }` or
`{ "kind": "uninit" }`; thin pointers use `"kind": "ptr"`, and `Option<T>`
values use `"kind": "option_val"` with `"value": null` for `None` or the tagged
payload `Val` for `Some`):

```json
{
  "args": [
    {
      "kind": "slice_ptr",
      "value": {
        "ptr": { "alloc_id": 2, "offset_bytes": 0, "width": "isize" },
        "len": 3
      }
    },
    {
      "kind": "scalar",
      "value": { "width": "isize", "signed": false, "bits": "1" }
    },
    {
      "kind": "option_val",
      "value": null
    },
    {
      "kind": "option_val",
      "value": {
        "kind": "ptr",
        "value": { "alloc_id": 2, "offset_bytes": 0, "width": "isize" }
      }
    }
  ],
  "caller_mem": {
    "allocations": [
      {
        "alloc_id": 2,
        "align_log2": 0,
        "mutability": "shared",
        "bytes": [
          { "kind": "init", "byte": 1, "prov": null },
          { "kind": "init", "byte": 2, "prov": null },
          { "kind": "init", "byte": 3, "prov": null }
        ],
        "live": true
      }
    ]
  }
}
```

Non-returning `eval` and `probe` lines add `@ <site>` (`bbN:stmtM`,
`bbN:term`, or `entry`); `probe` also prints `caller_allocs=` and
`ub_class=`, and `--json` adds `fault_location` (`step`, `def_id`,
`block_idx`, `stmt_idx`, `is_terminator`, optional `is_sysroot`/
`body_identity`/`kind`) via `trace_location` / `from_trace_in_program`.

Exit codes for `eval` and `probe`:

- `0`: For `eval`, execution returned or unwound without UB (`Returned` or
  `Unwound`). For `probe`, no modeled Undefined Behavior, `Unsupported` fault,
  `OutOfFuel` timeout, or unprobed parameter shape occurred (inspect `cases=`,
  `ok=`, `ub=`, `replayable=`, `model_only_unreplayed=`, and `skipped_unsafe`
  entries).
- `1`: CLI usage, file I/O, or JSON/argument parse error.
- `2`: Modeled Rust Undefined Behavior (`FaultKind::Undefined`) encountered.
- `3`: `eval` or `probe` hit `FaultKind::Unsupported`, `Outcome::OutOfFuel`, or
  an unsupported parameter shape.
- `4`: `eval` hit `Outcome::Aborted` (from `CoreCallOp::PanicAbort`, a failing
  safe `Terminator::Assert`, or `CoreCallOp::OptionUnwrap(None)` under
  `-Cpanic=abort` without a crate-local `#[panic_handler]`), or
  `probe --find-panic` / `--find-panic` discovered a panic counterexample
  (precedence in `--find-panic` mode: `2` UB > `4` panic counterexample > `3`
  incomplete > `0`). Plain `probe` (without `--find-panic`) counts aborts
  (`aborted=`) without changing its exit code.

## Miri Witness-Replay Gate

`tests/witness_replay.rs` enforces the anti-bypass invariants of
`gate_witness_replay` (rejecting exit `0`, compiler errors, ordinary panics,
and promotion of `model_only_unreplayed` or unclassified witnesses) and runs
live Miri witness replay on a fixed set of five representative UB scenarios:
verbatim `zerocopy/proofs/08_byte_slice_split_at_unchecked`, `unchecked_add`
overflow, out-of-bounds `ptr.add`, null `raw_ptr_deref`, and misaligned `u32`
dereference (plus a `dead_ptr.add(0)` contrast classified as
`model_only_unreplayed`). Other `ReplayableMiriUb` classes (such as division by
zero, signed division overflow, dead-local access, and escaping stack
references) are covered by unit semantics tests rather than live Miri replay.

- **Default stable CI (`ci/scripts/run_anneal_mir_eval_check.sh`)**: runs all
  probe witness extractions and anti-bypass gate unit tests on every run, and
  automatically executes live Miri replay whenever one of the auto-detected
  candidate toolchains (`nightly-2026-05-31`, `nightly-2026-09-30`, or unpinned
  `nightly`) is already installed in `rustup toolchain list` with the `miri`
  component in `rustup component list --installed` and an offline-ready Miri
  sysroot. Other installed Miri nightlies are not auto-detected; select them
  explicitly via `ANNEAL_MIRI_TOOLCHAIN=<toolchain>`.
- **`ANNEAL_REQUIRE_MIRI_REPLAY=1`**: turns missing Miri into a hard test
  failure instead of skipping the live Miri subprocess check.
- **`ANNEAL_MIRI_TOOLCHAIN=<toolchain>`**: pins the exact `cargo +<toolchain>
  miri` toolchain to run (including dated nightlies outside the default
  auto-detection list, failing closed if that toolchain is uninstalled or
  unusable instead of falling back to another nightly).
