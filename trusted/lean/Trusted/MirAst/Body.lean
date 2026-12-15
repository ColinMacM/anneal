-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_ast
module
prelude
public import Init.NotationExtra
public import Init.Data.ByteArray.Bootstrap
public import Init.Data.List.Basic
public import Trusted.MirAst.Types
public import Trusted.MirAst.Statements
public import Trusted.MirAst.Terminators

@[expose] public section

namespace Trusted.MirAst

/-!
# MIR Basic Blocks, Bodies, and Programs (`Trusted.MirAst.Body`)

Control-flow blocks, function bodies, verification scope, and program containers
for captured `Runtime(PostCleanup)` MIR.
-/

/-- Function calling-convention ABI tag, corresponding to the admitted
`rustc_abi::ExternAbi` variants in `compiler/rustc_abi/src/extern_abi.rs`
(lines 20-32 of `rust-lang/rust` commit
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

```rust
pub enum ExternAbi {
    /* universal */
    /// presumed C ABI for the platform
    C {
        unwind: bool,
    },
    /// ABI of the "system" interface, e.g. the Win32 API, always "aliasing"
    System {
        unwind: bool,
    },

    /// that's us!
    Rust,
    ...
}
```

- `.rust`: `ExternAbi::Rust` (`extern "Rust"`).
- `.c unwind`: `ExternAbi::C { unwind }` (`extern "C"` when `unwind = false`,
  `extern "C-unwind"` when `unwind = true`).
- `.system unwind`: `ExternAbi::System { unwind }` (`extern "system"` when
  `unwind = false`, `extern "system-unwind"` when `unwind = true`), admitted
  only on targets where it matches `.c`.

Recorded on `Body.abi` (for `bodyMatchesMirSignature`, `bodyCallAdmittedV2`,
`bodyCallAdmittedTb`, and foreign-entry consumers) and mirrored by `CallAbi` on
`TerminatorKind.callIndirect` for call-site vs callee ABI compatibility
checking in `evalCallIndirectV2` / `evalCallIndirectTb`. -/
inductive AbiKind where
  | rust
  | c (unwind : Bool)
  | system (unwind : Bool)

/-- Structural equality on `AbiKind` without `Decidable` synthesis. -/
noncomputable def AbiKind.beq : AbiKind → AbiKind → Bool
  | .rust, .rust => true
  | .c u1, .c u2 => u1 == u2
  | .system u1, .system u2 => u1 == u2
  | _, _ => false

/-- Convert a call-site `CallAbi` tag (`TerminatorKind.callIndirect`) to
`AbiKind`. -/
noncomputable def CallAbi.toAbiKind : CallAbi → AbiKind
  | .rust => .rust
  | .c u => .c u
  | .system u => .system u

/-- A MIR basic block (`rustc_middle::mir::BasicBlockData` in
`compiler/rustc_middle/src/mir/mod.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub struct BasicBlockData<'tcx> {
>     pub statements: Vec<Statement<'tcx>>,
>     pub after_last_stmt_debuginfos: StmtDebugInfos<'tcx>,
>     pub terminator: Option<Terminator<'tcx>>,
>     pub is_cleanup: bool,
> }"

Sequential `statements` followed by a `terminator` and the `cleanup`
(`is_cleanup`) unwind-pad marker. -/
structure BasicBlock where
  statements : List StatementKind
  terminator : TerminatorKind
  cleanup : Bool := false

/-- Per-range freeze interval relative to a reborrowed pointee base `[0, size)`
for precise `UnsafeCell` / `&dyn Tr` layout maps (`vendor/lean-miri`
`Miri/TreeBorrows/RetagPipeline.lean:185-197`, commit
`c92d1d9754c9dd585b6b9d6949ae67e5e4665d6a`). All three fields are required
explicitly with no defaults. -/
structure MiriFreezeSpan where
  offset : Nat
  size : Nat
  frozen : Bool

/-- Pointee type facts governing Tree Borrows retagging (`vendor/lean-miri`
`Miri/TreeBorrows/RetagPolicy.lean:28-38`, `RetagPipeline.lean:146-153`, commit
`c92d1d9754c9dd585b6b9d6949ae67e5e4665d6a`). Defaults represent the strictest
ordinary `Freeze + Unpin` sized pointee (`isFreeze := true`, `isUnpin := true`,
`isUnsafeUnpin := true`, `freezeSpans := []`, `isDynTrait := false`), so an
omitted entry never weakens Tree Borrows aliasing checks. -/
structure MiriTypeFacts where
  isFreeze : Bool := true
  isUnpin : Bool := true
  isUnsafeUnpin : Bool := true
  freezeSpans : List MiriFreezeSpan := []
  isDynTrait : Bool := false

/-- Per-body type facts and policy configuration for Profile v3 Tree Borrows
execution (`MirProfileV3Tb`). Carried directly on `Body.tbMeta` so every
captured body binds its `!Freeze` / `UnsafeCell` local and struct-field freeze
maps inside `Trusted.MirAst.Program` rather than an external side table.
Defaults match the strictest ordinary `Freeze + Unpin` configuration
(`localFacts := []`, `pointeeSizes := []`, `structFieldFacts := []`,
`implicitWrites := true`, `retagSafeUse := true`), failing closed on any
`UnsafeCell`/`Cell` core operation unless explicit unfrozen facts are supplied.
-/
structure TbTypeMeta where
  localFacts : List (LocalId × MiriTypeFacts) := []
  pointeeSizes : List (LocalId × Nat) := []
  structFieldFacts : List ((Nat × Nat) × MiriTypeFacts) := []
  implicitWrites : Bool := true
  retagSafeUse : Bool := true

/-- A MIR function body (`rustc_middle::mir::Body` in
`compiler/rustc_middle/src/mir/mod.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub struct Body<'tcx> {
>     pub basic_blocks: BasicBlocks<'tcx>,
>     pub phase: MirPhase,
>     pub pass_count: usize,
>     pub source: MirSource<'tcx>,
>     pub source_scopes: IndexVec<SourceScope, SourceScopeData<'tcx>>,
>     pub coroutine: Option<Box<CoroutineInfo<'tcx>>>,
>     pub local_decls: IndexVec<Local, LocalDecl<'tcx>>,
>     pub user_type_annotations: ty::CanonicalUserTypeAnnotations<'tcx>,
>     pub arg_count: usize,
>     pub spread_arg: Option<Local>,
>     ...
> }"

Local slot layout (`compiler/rustc_middle/src/mir/mod.rs`):
- Local `0` (`_0`) is the return place (`locals[0]`).
- Locals `1 .. argumentCount` are the function parameters
  (`locals[1..=argumentCount]`).
- Locals `> argumentCount` are temporaries and user-declared locals.
- `isUnsafe` records whether the function signature has
  `rustc_hir::Safety::Unsafe` (`compiler/rustc_hir/src/hir.rs`, `rust-lang/rust`
  `8144389c895da997dbdecaa635e41d6a50be6ffd`):

  > "pub enum Safety {
  >     ...
  >     #[default]
  >     Unsafe,
  >     Safe,
  > }"

  Only bodies with `isUnsafe = true` may assume a caller-supplied safety
  precondition in `Trusted.MirSemantics.BodyVerified`.
- `identity` records a producer-supplied definition identity string (such as
  `TyCtxt::def_path_str` in `compiler/rustc_middle/src/ty/print/pretty.rs`,
  line 2193, `rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`, which
  is intended for user output rather than guaranteed unique) used to index
  `Trusted.MirSemantics.Specs.safety`. Single-body unit test fixtures that do
  not use `BodyVerified` / `ProgramVerified` may leave the default
  `identity := ""`; `BodyStaticAdmitted` rejects empty `identity` strings and
  `ProgramVerified` enforces pairwise-distinct identities across all bodies in
  `Program.bodies` (failing closed on any collision) so two functions can never
  silently alias in `Specs.safety`.
- `isExternal` records whether the body is an external stub (such as an item
  stubbed via `#[anneal::assume_stub(reason = "...")]` or `--assume-stub`)
  carrying only its signature (`locals` = `[retTy, paramTys...]`,
  `basicBlocks = []`) rather than a captured executable MIR body. Single-body
  unit test fixtures default `isExternal := false`; MIR producers (such as
  `anneal-rustc-capture`) MUST emit `isExternal` explicitly on every body.
  Profile v1 (`BodyStaticAdmitted`), `BodyStaticAdmittedV2`, and `initStateV2`
  fail closed on any `isExternal = true` body so an external stub can never be
  executed or verified as a `VerifiedEntry`, while `MirProfileV2` admits
  well-formed external stubs exclusively as `AssumedStub` entries requiring
  both `DisclosedGap.assumedExternalCallee` and
  `DisclosedGap.unverifiedDownstream "uninspected_stub_body"` in
  `VerificationEnvelope.gaps`. Because stubbed implementations are excluded
  from MIR capture and are not inspected for `unsafe` code or inline assembly,
  stubbed code may introduce unmodeled effects without any call edge from
  verified code (such as load-time `.init_array` constructors or linker-level
  `.globl` symbol definitions).
- `abi` records the function's calling convention (`AbiKind`). Single-body unit
  test fixtures default `abi := .rust`; MIR producers (such as
  `anneal-rustc-capture`) MUST emit `abi` explicitly on every body. `Body.abi`
  is checked by `Trusted.Framework.bodyMatchesMirSignature`, gated on admitted
  non-unwinding ABIs by `bodyCallAdmittedV2` / `bodyCallAdmittedTb`, and
  compared against the call-site ABI by `evalCallIndirectV2` /
  `evalCallIndirectTb` (faulting `.undefined` on Rust vs `C`/`system` ABI
  mismatch).
- `tbMeta` records per-body Tree Borrows type metadata (`TbTypeMeta`: local and
  struct-field `!Freeze` / `UnsafeCell` freeze maps, optional unsized pointee
  sizes, and retagging flags) consumed by Profile v3 Tree Borrows
  (`MirProfileV3Tb`) across `ValidEntryArgsTb`, `ValidMirReturnValTb`,
  `initStateTbWith`, `evalStepTbWith`, call/return transitions, and
  `stepAccessesV3Tb`. Single-body fixtures default
  `tbMeta := { localFacts := [] }` (treating all omitted locals as strictest
  `Freeze + Unpin`, failing closed on `UnsafeCell`/`Cell` core operations);
  MIR producers under Profile v3 (`anneal-rustc-capture`) MUST emit `tbMeta`
  explicitly whenever a body carries non-default `!Freeze` / `UnsafeCell` local
  or struct-field facts.
-/
structure Body where
  argumentCount : Nat
  locals : List MirTy
  basicBlocks : List BasicBlock
  isUnsafe : Bool := false
  identity : String := ""
  isExternal : Bool := false
  abi : AbiKind := .rust
  vtables : List VTableDesc := []
  tbMeta : TbTypeMeta := { localFacts := [] }

namespace Utf8CompatV435
/-- `List.utf8Encode` byte-list equality for Lean versions where
`List.utf8Encode l` is `(l.flatMap String.utf8EncodeChar).toByteArray`. -/
theorem encodeToList (m : List Char) :
    (List.toByteArray (m.flatMap String.utf8EncodeChar)).data.toList =
      m.flatMap String.utf8EncodeChar :=
  @List.toList_data_toByteArray (m.flatMap String.utf8EncodeChar)
end Utf8CompatV435

namespace Utf8CompatV437
/-- `List.utf8Encode` byte-list equality for Lean versions where
`List.utf8Encode l` is definitionally `⟨⟨l.flatMap String.utf8EncodeChar⟩⟩`. -/
theorem encodeToList (m : List Char) :
    (ByteArray.mk (Array.mk (m.flatMap String.utf8EncodeChar))).data.toList =
      m.flatMap String.utf8EncodeChar :=
  rfl
end Utf8CompatV437

open Utf8CompatV435 Utf8CompatV437 in
/-- Version-portable proof that `(List.utf8Encode m).data.toList` equals
`m.flatMap String.utf8EncodeChar` across Lean toolchains without expanding
`foundation-lock.json` or introducing tactics into `trusted/lean/`. -/
theorem utf8Encode_data_toList (m : List Char) :
    (List.utf8Encode m).data.toList = m.flatMap String.utf8EncodeChar :=
  (fun _ _ h => h) (@Utf8CompatV435.encodeToList) (@Utf8CompatV437.encodeToList)
    (encodeToList m)

/-- Structural extensionality for `Array UInt8` from underlying byte lists. -/
theorem arrayUInt8Ext :
    ∀ {x y : Array UInt8}, x.toList = y.toList → x = y
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Auxiliary lemma relating `List.reverseAux` with an arbitrary accumulator to
appending onto `List.reverseAux xs []`. -/
theorem reverseAuxEqAppend :
    ∀ (xs acc : List UInt8),
      List.reverseAux xs acc = List.reverseAux xs [] ++ acc
  | [], _ => rfl
  | x :: xs, acc =>
    Eq.trans (reverseAuxEqAppend xs (x :: acc))
      (Eq.trans
        (Eq.symm (List.append_assoc (List.reverseAux xs []) [x] acc))
        (congrArg (fun l => l ++ acc) (Eq.symm (reverseAuxEqAppend xs [x]))))

/-- Distributivity of `List.reverseAux` over list append. -/
theorem reverseAuxAppend :
    ∀ (xs ys acc : List UInt8),
      List.reverseAux (xs ++ ys) acc =
        List.reverseAux ys (List.reverseAux xs acc)
  | [], _, _ => rfl
  | x :: xs, ys, acc => reverseAuxAppend xs ys (x :: acc)

/-- Equivalence of computable `List.appendTR` (from `Init.Data.List.Basic`)
and `List.append` on `List UInt8`. -/
theorem appendTREqAppend :
    ∀ (xs ys : List UInt8), List.appendTR xs ys = xs ++ ys
  | [], _ => rfl
  | x :: xs, ys =>
    Eq.trans
      (congrArg (fun l => List.reverseAux l ys) (reverseAuxEqAppend xs [x]))
      (Eq.trans
        (reverseAuxAppend (List.reverseAux xs []) [x] ys)
        (congrArg (List.cons x) (appendTREqAppend xs ys)))

/-- Non-recursive computable list concatenation matching `List.append` on the
head element (`O(1)` WHNF head reduction for `stringIsEmpty` on balanced
`stringAppend` trees) and delegating the tail to `List.appendTR` (from locked
`Init.Data.List.Basic`). -/
def appendBytesLazy (xs ys : List UInt8) : List UInt8 :=
  match xs with
  | [] => ys
  | x :: xs' => x :: List.appendTR xs' ys

/-- Equivalence of `appendBytesLazy` and `List.append` on `List UInt8`. -/
theorem appendBytesLazyEqAppend :
    ∀ (xs ys : List UInt8), appendBytesLazy xs ys = xs ++ ys
  | [], _ => rfl
  | x :: xs', ys => congrArg (List.cons x) (appendTREqAppend xs' ys)

/-- Total, kernel-reducible UTF-8 string concatenation used by
`anneal-rustc-capture` to balance long function identities into `<= 16`-char
`String.ofList` leaves so Lean kernel reduction stays `O(log L)` instead of
hitting `maxRecDepth` inside `List.utf8Encode`.

Uses computable `appendBytesLazy` (built on locked `Init.Data.List.Basic`'s
`List.appendTR`) and intentionally omits `noncomputable` (with zero recursion
and zero `._unsafe_rec` helpers) so captured `Captured.body_*` constants remain
plain computable `def`s on Lean toolchains where `ByteArray.append` /
`List.append` are marked `noncomputable` in bootstrap modules. -/
def stringAppend (a b : String) : String :=
  ⟨⟨⟨appendBytesLazy a.toByteArray.data.toList b.toByteArray.data.toList⟩⟩,
    match a.isValidUTF8, b.isValidUTF8 with
    | ByteArray.IsValidUTF8.intro m1 hm1, ByteArray.IsValidUTF8.intro m2 hm2 =>
      ⟨m1 ++ m2,
        ByteArray.ext
          (arrayUInt8Ext
            (Eq.trans
              (appendBytesLazyEqAppend a.toByteArray.data.toList b.toByteArray.data.toList)
              (Eq.trans
                (congrArg (fun x => x ++ b.toByteArray.data.toList)
                  (Eq.trans (congrArg (fun ba => ba.data.toList) hm1)
                    (utf8Encode_data_toList m1)))
                (Eq.trans
                  (congrArg (fun y => m1.flatMap String.utf8EncodeChar ++ y)
                    (Eq.trans (congrArg (fun ba => ba.data.toList) hm2)
                      (utf8Encode_data_toList m2)))
                  (Eq.trans
                    (Eq.symm (@List.flatMap_append _ _ m1 m2 String.utf8EncodeChar))
                    (Eq.symm (utf8Encode_data_toList (m1 ++ m2))))))))⟩⟩

/-- Capture scope of a `Program`, distinguishing whole-crate verification
(`.crate`, covering every executable body in the compiled crate via
`Trusted.MirSemantics.CrateTheorem`) from selected proof-unit verification
(`.unit`, covering a designated root item and its captured dependencies via
`Trusted.MirSemantics.UnitTheorem`).

Whether a `.crate` capture actually includes every executable body and
reachable callee in the compiled crate is an external obligation of the
capture producer (such as a future `anneal-rustc-capture` emitter), not
checked by the Lean semantics alone.

The one sanctioned exception is `anneal-rustc-capture --exclude-trait`, which
may omit the local impls of `core::fmt::Debug`, `core::fmt::Display`, and
`core::error::Error` (and items nested in them) from a `.crate` capture. The
omitted items must contain no `unsafe` functions, user-written `unsafe`
blocks, or inline assembly, the producer must show that no included body,
constant, or promoted body can reach an omitted item, and the receipt must
list the excluded traits and items as unverified. Such a capture covers every
executable body except those omitted impls. -/
inductive VerificationScope where
  | unit
  | crate

/-- Panic handling strategy configured at MIR capture time, matching
`rustc_target::spec::PanicStrategy` in `compiler/rustc_target/src/spec/mod.rs`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub enum PanicStrategy {
>     Unwind = \"unwind\",
>     Abort = \"abort\",
>     ImmediateAbort = \"immediate-abort\",
> }"

Capture admits `Unwind` and `Abort` (mapped to `.unwind` and `.abort`):
passing `--panic abort` rejects `ImmediateAbort`, while `--panic unwind`
on an `ImmediateAbort` target captures as `.unwind`, where failing safe
`Assert` terminators fail closed as `.fault .unsupported`. -/
inductive PanicStrategy where
  | unwind
  | abort

/-- A complete MIR program unit: function bodies indexed by `DefId`, an entry
function `entryDefId`, the captured target's pointer width `pointerWidthBits`,
the MIR semantic profile version `mirProfileVersion`, the capture scope
`scope`, and whether the program was compiled with runtime overflow checks
`overflowChecks`.

1. **Target pointer width (`pointerWidthBits`):**
   `pointerWidthBits` records the target layout that `rustc` used when it
   lowered the program. `rustc` sizes `isize` and `usize` by the target data
   layout's pointer width (`compiler/rustc_middle/src/ty/layout.rs` and
   `compiler/rustc_abi/src/lib.rs`, `rust-lang/rust`
   `8144389c895da997dbdecaa635e41d6a50be6ffd`):

   > "ty::IntTy::Isize => cx.data_layout().ptr_sized_integer(),"
   > (`IntegerExt::from_int_ty`)
   >
   > "match self.pointer_offset().bits() { 16 => I16, 32 => I32, 64 => I64, ..."
   > (`TargetDataLayout::ptr_sized_integer`)

   `IntWidth.byteSize` fixes `isize`/`usize` at 8 bytes, so the semantics models
   only 64-bit targets. `Trusted.MirSemantics.initState` and
   `Trusted.Correspondence.initRefState` reject any program whose
   `pointerWidthBits` is not `64` with `FaultKind.unsupported` (`.blocked`).

2. **MIR semantic profile version (`mirProfileVersion`):**
   `mirProfileVersion` pins the contract version of the post-cleanup runtime MIR
   semantic profile shared between `anneal-rustc-capture` (`rust-lang/rust`
   `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), `Trusted.MirSemantics`, and
   `Trusted.Correspondence` (`vendor/lean-miri` upstream `rustc` reference
   `8144389c895da997dbdecaa635e41d6a50be6ffd`). Both `initState` and
   `initRefState` fail closed with `FaultKind.unsupported` (`.blocked`)
   whenever `p.mirProfileVersion ≠ 1`.

3. **Runtime overflow checks (`overflowChecks`):**
   `overflowChecks` records whether `rustc` lowered the program with
   `-Coverflow-checks=yes`, which guards each checked `+`, `-`, `*`, `<<`,
   `>>`, and unary `-` with an `Assert` terminator. `evalStepV2` reads it: a
   failed optional overflow check aborts under `--panic abort` (as the other
   safe panics do) only when `overflowChecks = true`, because codegen elides
   such checks when overflow checks are off. It also lets a specification
   state which compilation it describes.

**Producer obligations:** `Program.pointerWidthBits`,
`Program.mirProfileVersion`, and `Program.scope` carry no defaults so every
`Program` literal (both hand-written canaries and serialized captures) must
state the target layout, profile contract, and intended verification scope
explicitly rather than silently inheriting accepted or `.unit` values.
The remaining Lean field defaults across `Trusted.MirAst` exist solely for
concise hand-written canary literals. Defaults equal to empty, unprojected,
or non-cleanup values (`BasicBlock.cleanup := false`, `Place.projection := []`,
`Body.vtables := []`, `Body.tbMeta := { localFacts := [] }`, and
`Program.vtables := []`) fail closed on any missing vtable descriptor (`[]`
rejects all `dyn Trait` operations unless coherent non-empty vtable descriptors
are explicitly supplied) and default omitted Tree Borrows locals to strictest
`Freeze + Unpin` (`MiriTypeFacts` / `TbTypeMeta` defaults reject interior
mutation through shared references and `UnsafeCell`/`Cell` core ops unless
explicit unfrozen facts are supplied),
`Program.entryDefId := 0` selects body `0` as the entry point, and
`Program.overflowChecks := false` matches the default capture configuration.
The remaining defaults fail closed: `Body.isUnsafe := false` withholds
caller safety preconditions, `Body.identity := ""` is rejected by
`BodyStaticAdmitted`, `Body.isExternal := false` prevents accidental stub
waivers on non-external bodies, `Program.panicStrategy := .unwind` disables
abort modeling on failing safe assertions, and
`Program.hasLocalPanicHandler := true` likewise keeps failing safe assertions
`.fault .unsupported` unless both `panicStrategy := .abort` and
`hasLocalPanicHandler := false` are supplied explicitly. Any serializer or MIR
producer (such as `anneal-rustc-capture`) MUST explicitly populate all of these
fields—`pointerWidthBits` (from the compiled target's data layout),
`mirProfileVersion` (from the capture profile contract), `scope`, `entryDefId`,
`overflowChecks` (from the compiler session), `panicStrategy`,
`hasLocalPanicHandler`, `Body.isUnsafe`, `Body.identity`, `Body.isExternal`,
`Body.abi`, `Body.tbMeta` (under Profile v3 when any local or struct field is
`!Freeze`), `BasicBlock.cleanup` (from `BasicBlockData::is_cleanup`), and
`Place.projection` (from `Place::projection`). Likewise, when `scope = .crate`,
completeness of `bodies` (ensuring every executable body and reachable callee
in the crate is included, apart from the `--exclude-trait` impls described on
`VerificationScope`) is an external producer obligation, not checked by
`Trusted.MirSemantics` alone. -/
structure Program where
  bodies : List Body
  entryDefId : DefId := 0
  pointerWidthBits : Nat
  mirProfileVersion : Nat
  scope : VerificationScope
  overflowChecks : Bool := false
  panicStrategy : PanicStrategy := .unwind
  hasLocalPanicHandler : Bool := true
  vtables : List VTableDesc := []

end Trusted.MirAst

end
