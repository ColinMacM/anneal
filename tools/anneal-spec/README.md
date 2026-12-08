<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# `anneal-spec`: Rust-syntax Anneal specifications

This workspace lets Rust authors state Anneal function contracts in Rust syntax
and lowers them to a declarative `Spec.lean` built on
`Trusted.Framework.Bridge` (`FnContract`, `MirSignature`, `MirVerifiedEntry`,
`MirEnvelopeSpec`) paired with a deterministic `spec-surface.golden.json`
summary, emitting explicit `isUnsafe`, ABI, parameter `MirTy`, and return
`MirTy` signatures for every `MirVerifiedEntry`.

- `anneal/` (`anneal`): zero-dependency `#![no_std]` facade (target MSRV
  `1.56.0`, verified in CI on the pinned stable toolchain,
  `default = []`, optional `features = ["spec"]` re-exporting syntax-checking
  attributes `spec`, `pure`, `model`, `invariant` from `anneal-spec-macros`),
  and zero-cost `;`-terminated statement-position in-body proof hints
  (`loop_invariant!`, `proof_assert!`, `snapshot!`).
- `lower/` (`anneal-spec-lower`): the parser, checker, and emitter, plus a CLI
  that writes or checks `Spec.lean`, `spec_span_map.json`, and
  `spec-surface.golden.json` (or span-free per-claim Lean modules), and when
  `--hint-span-map` is given, lowers in-body hints to zero-TCB `Hints.lean`.
- `macros/` (`anneal-spec-macros`): inert procedural macro attributes that
  check clause and invariant syntax when `anneal` enables `features = ["spec"]`.
- `obligations/` (`anneal-obligations`): `cargo anneal-obligations`, which
  reports one evidence tier per function from receipts, requests, and these
  specifications (see its [README](obligations/README.md)).

Nothing here is part of Anneal's trusted computing base, but the lowering
decides what every Rust-syntax specification means. The generated `Spec.lean`
is therefore the authoritative review artifact: it is committed next to its
Rust source so reviewers read the exact Lean proposition, `cargo-anneal`'s
`spec-preflight` and target audit check it like any hand-written
specification, and `--check` rejects a stale file.

The workspace lives in Anneal's untrusted `tools/` zone
(`tools/anneal-spec/`), outside Anneal's `trusted/` TCB and `tests/`
suites. It does not depend on any Anneal workspace crate, and no `trusted/` or
`tests/` crate may depend on `tools/`. CI runs its unit tests and formatting
checks, and checks that every generated specification in `zerocopy/proofs` is
fresh.

## Attaching specifications

Both forms share one grammar and lower to byte-identical `Spec.lean`.

Out-of-tree companion file (no change to the specified crate):

```rust
anneal::external_spec! {
    impl PointerMetadata for usize {
        #[anneal::spec(ensures(|ret| ret == elems))]
        fn from_elem_count(elems: usize) -> Self;
    }
    mod util::macros {
        #[anneal::spec]
        unsafe fn __unsafe();
    }
}
```

Inline, without any dependency (`rustc` strips an inactive `cfg_attr` before
name resolution; add `--check-cfg=cfg(anneal)` to silence `unexpected_cfgs`):

```rust
#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == elems)))]
fn from_elem_count(elems: usize) -> usize { elems }
```

The `anneal` cfg may enable only these attributes, one per `cfg_attr`:
`#[cfg_attr(anneal, A)]` where `A` is in the closed set
`anneal::{spec,pure,model,invariant}` (plus legacy unadvertised `assume_stub`).
Bare zero-arg `#[anneal::spec]` specifies default total normal return.
`#[anneal::invariant(Expr)]`, `#[anneal::invariant(name: Expr)]`,
`#[anneal::model(...)]`, and bare `#[anneal::spec]` on traits are
syntax-checked by the optional `anneal` proc-macro (`features = ["spec"]`),
while `anneal-spec-lower` currently fails closed with
`E_ANNEAL_UNSUPPORTED_ATTRIBUTE` until semantic lowering into `Spec.lean` is
implemented. Retired attributes (`trait_spec`, `law`,
`lender_footprint`, `vacuous_ok`, `feature`) fail closed with
`E_ANNEAL_RETIRED_ATTRIBUTE`.

Anything else conditional on `anneal` (`#[cfg(anneal)]`, a compound predicate
such as `cfg_attr(any(anneal, test), ..)`, or `cfg!(anneal)`) would make the
crate the specifications describe differ from the crate users build, so it is
rejected in every input file. Because a macro can assemble a cfg predicate from
tokens that are never adjacent in the source, the identifier `anneal` is
reserved: it may appear only as such a `cfg_attr` predicate or at the start of
an item attribute, out-of-tree `anneal::external_spec!`, or one of the three
closed `;`-terminated statement-position proof hint macros:

- `anneal::loop_invariant!(P);` / `anneal::loop_invariant!(P, decreases: R);` /
  `anneal::loop_invariant!(decreases: R);` /
  `anneal::loop_invariant!(lean: "...");`
- `anneal::proof_assert!(P);` / `anneal::proof_assert!(P, by { ... });`
  (`anneal::proof_assert!(P, lean: "...");` is accepted as inert tokens by the
  facade, syntax-checked by `anneal-spec-lower`'s parser, and currently fails
  closed in `anneal-spec-lower` with `E_ANNEAL_UNSUPPORTED_HINT_CLAUSE` until
  tactic emission is implemented)
- `anneal::snapshot!(name = E);`

Hints expand to `{{}}` and must terminate with `;`; tail-position hints fail
closed with `E_ANNEAL_HINT_TAIL_POSITION`, and retired `assert_by!` /
`decreases!` fail closed with `E_ANNEAL_RETIRED_HINT_MACRO`. Zero-dependency
crates (such as `zerocopy`) can define a crate-local 3-macro shim
(`crate::anneal_hints`) and pass `--hint-marker-path <CANONICAL_PATH>` (and
optional `--hint-marker-verb <PATH>=<VERB>`) so `Spec.lean` remains the
human-reviewed Specification-role statement and `Hints.lean` stays zero-TCB
(`Hints.lean` — or `Proof/Hints/<crate>/<claim>.lean` under
`--format v2-module` — is emitted only when `--hint-span-map` and matching
`--capture-json` are provided; `Spec.lean` stays 100% hint-free and rejects
`lean: "..."` with `E_ANNEAL_RAW_LEAN_IN_SPEC`). Downstreams enabling
`-D unexpected_cfgs` on `rustc >= 1.80` should emit
`cargo:rustc-check-cfg=cfg(anneal)` from their own `build.rs`.

Lower a unit with:

```sh
cargo run -p anneal-spec-lower -- --src-root SRC --out-dir OUT FILE...
cargo run -p anneal-spec-lower -- --src-root SRC --check OUT FILE...
```

File-level parsing, `cfg(anneal)` soundness, duplicate-target, claim-collision,
and `--safety-docs` checks (on cleanly parsed items) run across every input
file. When `--target PATH` (repeatable) or `--claim C` is active, only the
selected items and the `#[anneal::pure]` helpers they transitively reach are
type-checked and lowered, so unselected items in other claims (even with
unsupported types, clauses, or expressions) do not block incremental lowering;
without a selection, every item and helper is checked and lowered.
`--list-targets` prints every specified item, its claim,
file, and kind (`inline` or `external`) as JSON, without type-checking clauses.
`--format v2-module --crate-slug S --claim C` writes the selection as the Lean
module `OUT/Specs/S/C.lean` in namespace `Specs.S.C` (spelled
`Specs.«S».«C»`), with no span map: it records no Rust source positions, so
edits elsewhere in the Rust file leave it unchanged. `--format v2-specs`
writes `Spec.lean` and `spec_span_map.json` (without a `MirEnvelopeSpec`
`spec-surface.golden.json`) targeting Profile v2 `SpecsV2` and
`SafeContractV2` (`EffectMaskV2.noAbort` by default, `{ allowAbort := true }`
under `may_abort` or `--panic abort` + `may_panic`,
`{ noUnwind := false, allowAbort := false }` under `--panic unwind` +
`may_unwind`, or `{ noUnwind := false, allowAbort := true }` under
`--panic unwind` + `may_panic`, with `postReturn` from `ensures`,
`¬ DivergesV2` / `max_steps` bounds, signature/`isUnsafe` pinning, direct
`DefId` binding when `--capture-json` resolves each item, and explicit
non-vacuity checks). The default `--format v1` writes `Spec.lean`
(namespace `Spec`), `spec_span_map.json`, and `spec-surface.golden.json`.
When `--capture-json` is given, every specified item must match a captured
`rust-path-v1::...` body identity or lowering fails closed.

## Clauses (profile v1)

| Clause | Meaning |
| :--- | :--- |
| `requires(P)` | Behavioral precondition. On an `unsafe fn` it is also the caller's safety obligation. On a safe `fn` it can never excuse undefined behavior. |
| `safety_requires(P)` | Caller safety obligation of an `unsafe fn` that does not restrict the behavioral domain. Rejected on safe functions. |
| `ensures(\|ret\| Q)` | Postcondition on normal return. |
| `may_diverge`, `may_unwind`, `may_panic`, `may_abort` | Negative effect opt-outs. Total, panic-free, abort-free normal return (`terminates := true`, `noUnwind := true`, `allowAbort := false`; Profile v2 `effects := EffectMaskV2.noAbort`, `postAbort := fun _ _ => False`) is the default (write bare `#[anneal::spec]` when no other clauses remain). `may_diverge` permits divergence (`terminates := false`); `may_abort` permits unconstrained aborts under `--format v2-specs` (`allowAbort := true`, `postAbort := fun _ _ => True`; rejected under `v1`/`v2-module`); `may_unwind` permits unwinding (`noUnwind := false`, `postUnwind := fun _ _ => True`; rejected under `--format v2-specs --panic abort`); `may_panic` permits unwinding in `v1`/`v2-module`, aborts under `--format v2-specs --panic abort`, and both unwinding and aborts under `--format v2-specs --panic unwind`. (Under `--panic unwind`, Profile v2 currently fails closed with `.fault .unsupported` on every panic, so `noUnwind := false` and `postUnwind` only become usable for panicking paths once unwinding semantics are modeled.) Positive default synonyms (`total`, `terminates`, `no_panic`, `no_unwind`, `no_abort`) fail closed with `E_ANNEAL_REDUNDANT_EFFECT_DEFAULT`. Bare specs on `-> !` without a precondition or effect opt-out are rejected. |
| `max_steps = E` | Upper bound (`Nat`) on deterministic MIR `Step` transitions over unsigned entry arguments (an algorithmic step budget, not physical wall-clock time or hardware cycles). Implies `terminates`, rejects `may_diverge`, and rejects signed values, unary `-`, and subtraction `-` so bounds never silently clamp below zero. |
| `target = "path"` | Overrides the derived item path, in both attachment forms. Required on inherent `impl` methods. Only characters of a Rust item path are accepted. |
| `claim = "C"` | Puts the item in verification claim `C`, which `--claim C` selects. `C` is 1 to 64 ASCII letters, digits, and `_`, starting with a letter, and not an Anneal module root, a reserved Lean name, or a name such as `panic` that specifications may not use. Without it, an item is alone in the claim derived from its path: `::` becomes `__`, `<T as Tr>` becomes `impl_Tr_for_T` (`impl_Tr_for_unit` for `()`), any other character becomes `_`, and a `c_` prefix is added if the result does not start with a letter. A derived claim may not coincide with another item's claim (`<usize as PointerMetadata>::from_elem_count` is in `impl_PointerMetadata_for_usize__from_elem_count`). |
| `instantiate = [["u8"], ...]` | Generic instantiations to verify. Parsed and validated, but rejected by profile v1, which has no generics. |
| `vacuous_ok = "..."` | Waives the check that the precondition (or `#[anneal::model(...)]` view) admits some input. |
| `#[anneal::pure]` | A non-recursive, side-effect-free helper usable in clauses. Its name must be an ASCII identifier other than `math`, `old`, or `no_overflow_*`, and its parameters may not be named `Int`, `Nat`, `True`, `False`, `Trusted`, `Min`, `Max`, `Spec`, `Specs`, `Proof`, `Hints`, or `_root_`. |
| `#[anneal::assume_stub(reason = "...")]` | Unadvertised legacy syntax- and conflict-checked marker for a function, associated function, or `extern "Rust"` declaration stubbed during MIR capture (`isExternal := true`). For stable crates, pass `--assume-stub <DEF_PATH>` to `cargo anneal verify` / `anneal-rustc-capture` (or set `scope.assumed_stubs` in `request.json`). Direct in-source HIR stubbing without `--assume-stub` requires a bare tool attribute under `#![feature(register_tool)] #![register_tool(anneal)]` with `--allow-unstable-feature=register_tool` (without importing the `anneal` proc-macro crate). |

Expressions: `true`/`false`, integer literals (with optional suffix), byte
literals such as `b'a'`, which are `u8`s as in Rust, the integer constants
`T::MIN`, `T::MAX`, and `T::BITS` for a fixed-width integer type `T`,
parameters, the `ensures` binder, `!`, unary `-`, `&&`, `||`, `==>`
(right-associative), `<==>`, comparisons, `+ - * / %`, `& | ^ << >>` and `!`
on integers, `e as T` casts to fixed-width integer types, the integer methods
below (including `.wrapping_{add,sub,mul,neg,shl,shr}`,
`.saturating_{add,sub,mul,neg,div}`, and `.abs_diff`), helper calls,
`math(e)`/`math { e }`, `no_overflow_{add,sub,mul,neg,div}`,
`if c { a } else { b }` (with `else if` chains), `match s { pat => e, .. }`,
`matches!(e, pat)`, blocks `{ let x = e; .. value }`, and field projections
(`x.field`, `x.0`, and nested projections such as `x.a.b` or `x.0.1`) on
file-local structs and tuple structs. Types: `bool`, `()`, fixed-width
integers, and non-generic acyclic file-local structs and tuple structs (enums,
`Option`, `Result`, unions, references, slices, raw pointers, and generics fail
closed).

By-value struct and tuple-struct values lower to `Trusted.MirSemantics.Val`
(`.tuple [f_0, ..., f_{n-1}]` in source field declaration order), and field
projections lower through a generated `specField` helper (qualified inside
`#[anneal::pure]` helper bodies so helper parameters cannot capture it). Under
`--format v2-specs` without `--capture-json`, struct signatures emit structural
`specTy_<Struct>` / `fn<k>_sigMatches` checks rather than guessing `rustc`'s
`StructLayout`; when Profile v2 `--capture-json` is provided,
`--format v2-specs`, `--format v1`, and `--format v2-module` validate every
struct field recursively against the captured body and pin `rustc`'s exact
`StructLayout` (without `--capture-json`, `v1`/`v2-module` fail closed on
struct signatures).

A struct name resolves within its file, through what `rustc` resolves it
through first: its definition in the same module, an import of its name
(`use path::Foo;`, possibly renamed with `as`), or its path (`inner::Foo`,
`self::`, `super::`, or `crate::`). A glob import (`use path::*`) is never
consulted: it ranks below items that a macro expands to, which the lowering
cannot see, and it skips a struct that is private to the globbed module, so
following it could name a struct other than the one `rustc` names, with other
field positions. A projection lowers to a field's position, so the lowering
also rejects whatever makes that position depend on the build configuration:
a struct with a field under `#[cfg(..)]`, and a struct whose definition,
import, or enclosing inline module is under `#[cfg(..)]`. A `cfg_attr` that
adds no `cfg`, such as one that adds a `derive` or a `repr`, is accepted.

Besides projecting its fields, a specification may bind a struct value with
`let`, pass it to and return it from a `#[anneal::pure]` helper, choose between
two values of one struct with `if`, and compare two with `==` or `!=`. A
comparison lowers to Lean's `=` on the two `Val`s, which compares the fields
structurally and consults no `PartialEq` impl; like equality of `()` values,
it is not decidable. `match`, casts, arithmetic, and ordering comparisons on a
struct value are rejected.

Every integer lowers to its mathematical `Int` value via `scalarAsInt`.
Arithmetic on machine integers must say what it means: `math(a) + math(b)` is
unbounded, `a.wrapping_add(b)` is modular, `a.saturating_add(b)` clamps the
sum to the type's range, and `no_overflow_add(a, b)` states that the
mathematical sum is in range. The `_neg` forms negate one operand, and
`a.saturating_neg()` takes only a signed operand, as in Rust. The `_div` forms
take the truncated quotient `intTdiv a b` and need a divisor guarded as for
`/`; only `MIN / -1` overflows, so `a.saturating_div(b)` gives `MAX` there and
is plain `intTdiv a b` on unsigned operands. `a.abs_diff(b)` is the distance
between `a` and `b`, of the unsigned type of their width, as `i8::abs_diff`
returns `u8`. Calling `wrapping_*`, `saturating_*`, or `abs_diff` as a free
function fails closed with `E_ANNEAL_USE_METHOD_SYNTAX` unless shadowed by a
user `#[anneal::pure]` helper. These operations take operands of one
fixed-width integer type, even inside `math`, where their result is
mathematical. A saturating result lowers to
`(let «saturating» : Int := e; if «saturating» < lo then lo else ..)`, which
binds the exact result `e` once, and `abs_diff` to
`(Int.ofNat (Int.natAbs (a - b)))`.

Bitwise operators have Rust's meaning and precedence. `&`, `|`, `^`, and `!`
act on the two's-complement bits of their operands, which must have one
fixed-width integer type; like the intrinsics, they take machine-typed
operands even inside `math`, except that `!` on an integer inside `math` is
rejected, since there it would apply to a mathematical integer. Unsigned
operands lower through `Int.toNat` to `Nat`'s `&&&`, `|||`, and `^^^`, signed
ones through their remainder modulo `2^bits`, and `!a` to `MAX - a` or
`-a - 1`. `a << k` and `a >> k` shift by a constant `k` of any integer type
below the bit width of `a`, through `Trusted.MirSemantics.intShiftLeft`
(reduced into the type's range) and `intShiftRight` (arithmetic on signed
types). Rust panics on, or masks, a larger or non-constant amount, so those
are rejected; `a.wrapping_shl(n)` and `a.wrapping_shr(n)` take a `u32` `n`
modulo the bit width, as in Rust. In `max_steps`, these operators may supply
unsigned step counts.

`e as T` casts an integer or a `bool` to the fixed-width integer type `T`, with
Rust's precedence: tighter than every binary operator, looser than prefix `!`
and `-`, and left-associative, so `x as u16 as i8` casts twice. As in Rust,
`<` or `<<` directly after the type is rejected, since Rust reads it as the
start of generic arguments; parenthesize the cast instead, and parenthesize
`if`, blocks, and `match` before `as`. The result is the value of `e` when it
fits in `T`, and otherwise that value reduced into `T`'s range modulo `2^bits`,
through `Trusted.MirSemantics.intEmod`. Like the bitwise operators, `e` keeps
its machine type inside `math`, where the result is mathematical; a
mathematical `e`, as in `math(a + b) as u8`, is reduced like any other value.
In `anneal-spec`, an unsuffixed literal in a cast defaults to `i32` (unlike
Rust, which infers it from `T`), so `-1 as u8` is `255` and
`3000000000 as u32` is rejected. A `bool` casts to `1` or `0` through Lean's
`if`, so it must be decidable, as the condition of an `if` that chooses an
integer must be. Any other target, including `bool` and `()`, is rejected. In
`max_steps`, a cast to an unsigned type is a step count.

A fixed-width integer has these methods, which bind tighter than every operator,
as in Rust, so `!a.min(b)` is `!(a.min(b))`. `no_overflow_*` also accepts
method syntax (`a.no_overflow_add(b)`), while `wrapping_*`, `saturating_*`,
and `abs_diff` use Rust method syntax exclusively (`a.wrapping_add(b)`).
`a.min(b)` and `a.max(b)` lower to Lean's `Min.min` and
`Max.max`, which evaluate each operand once. `a.clamp(lo, hi)` lowers to
`Min.min (Max.max a lo) hi`; Rust panics when `lo > hi`, so its bounds must be
constants in order, and `a.max(lo).min(hi)` states the same value for other
bounds when they are in order. `a.is_power_of_two()` takes an unsigned integer,
as in Rust, and lowers to the decidable `0 < p ∧ p &&& (p - 1) = 0`, where `p`
is `Int.toNat a`, bound once by `let «power_of_two»`. Like the intrinsics, these
methods take operands of one fixed-width integer type, even inside `math`, where
their integer results are mathematical, and in `max_steps` an unsigned result is
a step count. Field accesses on primitives and unsupported methods are rejected,
as is a method call directly after a cast, which Rust also rejects.

Four more methods follow Rust's definitions. `a.div_ceil(b)` takes unsigned
operands, as in Rust, and a divisor guarded as for `/`, and lowers to
`intTdiv (a + b - 1) b`. `a.is_multiple_of(b)` takes unsigned operands and
lowers to the decidable `intTmod a b = 0`, which needs no guard: as in Rust,
`a.is_multiple_of(0)` holds exactly when `a` is `0`, and `intTmod a 0` is `a`.
`a.rotate_left(n)` and `a.rotate_right(n)` take a `u32` `n` modulo the bit
width, rotate the `Nat` bits of `a` (its remainder modulo `2^bits`) with
`<<<`, `>>>`, and `|||`, and sign-extend a signed result. An operation that
needs an operand twice lowers to a Lean `fun` applied to the operands, as in
`((fun («n» «d» : Int) => ..) a b)`, so each operand is evaluated once and no
specification name is in the scope of the binders.

Signed integers also have `a.is_positive()` and `a.is_negative()`, which
lower to the decidable `0 < a` and `a < 0`, and `a.signum()`, which is `1`,
`0`, or `-1` through a `fun` that evaluates `a` once. `a.unsigned_abs()` is
the magnitude `Int.ofNat (Int.natAbs a)`, of the unsigned type of `a`'s width,
which holds the magnitude of `MIN`. `a.saturating_abs()` clamps that
magnitude to `MAX` with `Min.min`, and `a.wrapping_abs()` reduces it into
`a`'s range, so that the magnitude of `MIN` wraps back to `MIN`.
`a.cast_signed()` on an unsigned integer and `a.cast_unsigned()` on a signed
one reinterpret its bits as the same-width type of the other signedness,
exactly as `as` does. Each of these methods is rejected on an integer of the
other signedness, as Rust defines it only on one.

Rust's mixed-signedness methods take an operand of the receiver's width and the
other signedness: on an unsigned receiver, `wrapping_add_signed`,
`wrapping_sub_signed`, `saturating_add_signed`, and `saturating_sub_signed` take
a signed operand; on a signed receiver, `wrapping_add_unsigned`,
`wrapping_sub_unsigned`, `saturating_add_unsigned`, and
`saturating_sub_unsigned` take an unsigned one. They lower like the wrapping and
saturating intrinsics, reducing or clamping the exact sum or difference into the
receiver's type, and an untyped literal operand takes the operand type, so
`a.wrapping_add_signed(-1)` is accepted.

`a.unbounded_shl(n)` and `a.unbounded_shr(n)` take a `u32` `n` of any size, as
in Rust: below the bit width they shift as `<<` and `>>` do, and otherwise
every bit is shifted out, leaving `0`, or `-1` for a negative `a` shifted
right. They lower to a `fun` applied to `a` and `n` that chooses between the
two cases with Lean's `if`. `a.midpoint(b)` takes operands of one type and
lowers to `intTdiv (a + b) 2`: as in Rust, the average rounds toward zero, and
it lies between the operands, so it is in their type.

The division methods take operands of one type and a divisor guarded as for
`/`, since Rust panics on a zero divisor. `a.wrapping_div(b)` and
`a.wrapping_rem(b)` truncate as `/` and `%` do, and `a.wrapping_div_euclid(b)`
and `a.wrapping_rem_euclid(b)` compute the Euclidean quotient and remainder,
whose remainder `intEmod a b` is never negative; the Euclidean quotient lowers
to `intTdiv (a - intEmod a b) b` through a `fun` that evaluates `a` and `b`
once. The `wrapping_` quotients reduce into the operands' type, so `MIN / -1`
wraps to `MIN`, the one quotient that overflows. `a.div_euclid(b)` and
`a.rem_euclid(b)` take unsigned operands, since on signed ones Rust panics on
`MIN / -1`; there they equal the truncating forms.

`a.swap_bytes()` reverses the bytes of `a`. A one-byte integer is its own
reversal. A wider one is taken as its `Nat` bits (its remainder modulo
`2^bits`), each byte is moved to the mirrored position with `>>>`, `%`, `<<<`,
and `|||` in a `fun` that evaluates `a` once, and a signed result is
sign-extended, so `(-2i16).swap_bytes()` is `-257`.

`a.reverse_bits()` reverses the bits of `a`, and `a.count_ones()` and
`a.count_zeros()` count its one and zero bits, as a `u32`, on either
signedness. Each takes the `Nat` bits of `a` through SWAR stages, Lean `fun`s
each applied to the previous stage's value so that every stage evaluates its
input once: reversal swaps adjacent groups of 1, 2, 4, ... bits with `>>>`,
`<<<`, `&&&`, and `|||`, and counting sums the bits of 2-, 4-, and 8-bit groups
and folds the byte counts into the low byte with `+`, so the count is that
byte, `% 256`. A signed reversal is sign-extended.

`a.leading_zeros()`, `a.trailing_zeros()`, `a.leading_ones()`, and
`a.trailing_ones()` also count bits as a `u32` on either signedness. The
leading or trailing zeros are the bits outside the span from the highest, or
lowest, set bit, so further SWAR stages copy that bit all the way down with
`|||` and `>>>`, or up with `|||`, `<<<`, and `% 2^bits`, and the result is
the width minus the ones of the copy. The ones counts first complement the
bits, as `(2^bits - 1) - x`.

`a.ilog2()` is the base-2 logarithm of `a`, rounded down, as a `u32`: the
position of its highest set bit, which is the span below that bit, as the
leading zeros compute it, less one. Rust panics unless the receiver is
positive, so it must be a positive constant or be guarded, as a divisor is,
by a fact that proves it positive. An unsigned receiver is positive wherever
it is nonzero, so `x != 0` suffices. A signed one needs a comparison that puts
it above a non-negative constant or at least a positive one, such as `x > 0`
or `x >= 1`, either way round and possibly negated, or `x.is_positive()`.
There `x != 0` is not enough, since `(-1i8).ilog2()` panics. A positive fact
also guards a divisor.

`a.next_power_of_two()`, on an unsigned `a`, is the least power of two at or
above `a`, in `a`'s type. It lowers to `1 <<< k` in `Nat`, where `k` is the
span of the ones of `a - 1` copied down, as for the leading zeros; `Nat`
subtraction takes `0 - 1` to `0`, so `0` and `1` both give `1`. The result
overflows when `a` exceeds `2^(bits - 1)`, where Rust panics in debug builds
and wraps to `0` in release builds, so `a` must be a constant no greater or be
guarded, as a divisor is, by a fact that bounds it: a comparison that puts it
at most, or below, a constant, such as `x <= 128` or `x < 129` for `u8`,
either way round and possibly negated.

`a.next_multiple_of(d)`, on unsigned `a` and `d` of one type, is the least
multiple of `d` at or above `a`, as in Rust's `core`: `a` when `d` divides it,
and otherwise `a + (d - a % d)`, through `intTmod`, with each operand
evaluated once. As for `/`, `d` must be a nonzero constant or guarded nonzero.
The result overflows when it exceeds `T::MAX`, where Rust panics in debug
builds and wraps in release builds, so it must also be known to fit: `a` must
be a constant or bounded, as for `next_power_of_two`, and the largest result
is then `ceil(a / d) * d` for a constant `d`, or at most `a + d - 1` for a `d`
that is bounded too. For example, `a <= 250 ==> a.next_multiple_of(10) == ..`
passes for a `u8`, but `a <= 251` does not.

On `u8`, the ASCII classes `is_ascii`, `is_ascii_alphabetic`,
`is_ascii_uppercase`, `is_ascii_lowercase`, `is_ascii_alphanumeric`,
`is_ascii_digit`, `is_ascii_hexdigit`, `is_ascii_punctuation`,
`is_ascii_graphic`, `is_ascii_whitespace`, and `is_ascii_control` are
decidable `bool`s, and `to_ascii_uppercase` and `to_ascii_lowercase` are
`u8`s. A class binds the byte once, as `(let «ascii» : Int := a; ..)`, and
tests it against the byte ranges that Rust's `core` matches, such as
`48 ≤ «ascii» ∧ «ascii» ≤ 57` for a digit. A conversion moves a letter of the
other case by 32, which is the bit that `core` flips. Other integer types are
rejected, as are the unstable `is_ascii_octdigit` and two-operand methods such
as `eq_ignore_ascii_case`.

Division and remainder lower to
`Trusted.MirSemantics.intTdiv`/`intTmod` (Rust's truncating semantics, as in
`Int.tdiv`/`Int.tmod`) and require the divisor to be a nonzero literal or
guarded by `d != 0` (or `d > 0`) earlier in a `&&` or `==>` chain, by the
condition of an enclosing `if`, or in a `requires` clause. A `safety_requires`
guard does not count outside `safety_requires`, since it is not part of the
behavioral precondition of a body that is not `unsafe`. Integer literals above
`u128::MAX` are not supported.

A specification `if` is an expression, so its `else` branch is required. As in
Rust, the condition ends at the first `{`, so write `math(..)` rather than
`math { .. }` there. No binary operator may follow an `if` directly:
parenthesize the `if`, or the expression that ends with it, as in
`(r == if c { a } else { b }) && ..`. Both branches must have one type, and
untyped integer literal branches take their type from context. An `if` between
`bool`s lowers to `((c → a) ∧ (¬ c → b))`. An `if` that chooses an integer or
`()` lowers to Lean's `if c then a else b`, so its condition must be decidable:
it may test integers and `bool` arguments and return values, but may not call a
`bool` helper or name a `bool` helper parameter, which lower to arbitrary
propositions. A branch may divide by what the condition proves nonzero on its
side, as in `if d == 0 { r == 0 } else { math(r) == math(n / d) }`.

A block binds immutable names with `let` statements and has the value of its
final expression. A block in expression position must bind at least one name;
`if` branches, `math { .. }`, and helper bodies are blocks that may also be a
bare expression. A `let` binds one identifier, optionally annotated as `bool`,
`()`, or a fixed-width integer type. The lowering rejects `let mut`, patterns,
`_`, `let ... else`, and a binding that the rest of its block never uses,
which Lean would warn about. It also rejects a binding that shadows a
parameter, the `ensures` binder, an enclosing binding, or a helper, and one
named like an intrinsic or a name the generated Lean uses (the names reserved
for helper parameters, plus `q`, `out`, and the `spec*` functions). As with an
`if`, no binary operator may follow a block directly.

A binding has the type of its value: `let s = math(a) + math(b);` is a
mathematical integer, and `let x = a;` keeps `a`'s machine type. An untyped
integer needs an annotation, as in `let k: u64 = 4;`, except inside `math`,
where `let k = 4;` is mathematical. An annotation gives the binding that
machine type even inside `math`, so its initializer is then a machine-typed
expression. In `max_steps`, an integer binding is a `Nat` step count; a signed
annotation is rejected, and an unsigned annotation requires a machine-typed
initializer of that type (or integer literals in its range), just as inside
`math` — omit the annotation for mathematical step arithmetic such as
`let k = n * 2;`. A binding lowers to `(let «x» : T := e; body)`, where `T` is
`Prop`, `Int`, `Nat`, or `Trusted.MirSemantics.Val`. A `bool` binding is
decidable in the condition of an `if` that chooses a value exactly when its
initializer is.

Divisor guards pass through bindings. A name bound to a nonzero constant, or
to a value already known to be nonzero, guards a divisor in the rest of its
block, and a name bound to a positive constant or value may take `ilog2`
there. An upper bound on a name's value carries over too. A name bound to `0`
counts as zero in a guard such as `d != z`. A `bool` binding guards what its
initializer guards, so
`let ok = d != 0; ok ==> math(n / d) == ..` passes. A guard that names a
block's own binding, such as `{ let e = d; e != 0 }`, does not leave the
block.

A `match` examines a `bool` or integer scrutinee and takes the first arm whose
pattern matches. A pattern is `_`, a name, `true` or `false`, an integer
literal (optionally negative or suffixed) or byte literal, an integer constant
such as `u8::MAX`, or an inclusive range `lo..=hi` whose bounds are literals or
constants, and literals and ranges may be joined with `|`. A name binds the
scrutinee and follows the `let` rules. So does `name` in `name @ pattern`,
which binds the scrutinee in an arm that tests any other pattern, as in
`n @ 1..=9`. An or-pattern after `@` must be parenthesized, as in
`n @ (2 | 4)`, since Rust reads `n @ 2 | 4` as `(n @ 2) | 4`; `name @ _`,
`name @ m`, nested `@`, and `@` inside an or-pattern are rejected. An arm's
pattern may be followed by a guard, as in `n if n > 3 => ..`: a `bool` that
sees the arm's binding, so that the arm is taken when its pattern matches and
its guard holds, and otherwise the later arms are tried. In a `match` that
chooses a value, a guard must be decidable, as an `if` condition must be.
Exclusive and half-open ranges, and tuple, struct, enum, slice, `ref`, and
`mut` patterns are rejected.
A `match` must be exhaustive: a `bool` match covers `true` and `false`, and an
integer match ends with a `_` or name arm, even when its ranges cover every
value of the scrutinee's type. Since a guard may fail, a guarded arm does not
count toward exhaustiveness, and its patterns do not count as matched for the
later arms, which may repeat them. A pattern that earlier patterns already
cover, whether one value or the union of earlier ranges, is rejected, as are an
empty range such as `5..=3` and an empty `match`; a range may overlap earlier
patterns in part. As with an `if`, the scrutinee ends at the first `{`, the arms
must have one type, and no binary operator may follow a `match` directly. As
in Rust, an arm body in braces ends at its `}` and needs no comma after it;
other arm bodies, including `if` and `match` expressions, need one.

An integer pattern, or each bound of a range, must be in range for the
scrutinee's machine type, and a suffixed pattern must have that type and be in
range for its suffix; a suffixed bound also types an untyped scrutinee, and
the bounds of one range must have one type. A
`math` scrutinee has no machine type, so its suffixed patterns need only be in
range. In `max_steps`, patterns are non-negative and unsigned, and a scrutinee
has the machine type it has in a `max_steps` `if` condition: `match n` on a
`u32` parameter rejects `3u8` and `4294967296`, while a sum, product, or
`let` binding of step counts has no machine type.

The lowering binds the scrutinee once, as `«match»` (a Rust keyword, so no
specification name can capture it), and treats the arms as nested `if`s over
`«match» = v`, or `lo ≤ «match» ∧ «match» ≤ hi` for a range with distinct
bounds: arms between `bool`s join as implications, and arms that choose
a value use Lean's `if`, which needs a decidable scrutinee when it is a
`bool`. Each arm may divide by what its pattern and the earlier arms prove
nonzero, so `match d { 0 => r == 0, _ => math(r) == math(n / d) }` passes, as
does a name arm after a `0` arm; a range proves the scrutinee nonzero in its arm
when it excludes zero, and in the later arms when it includes zero. Likewise,
an arm whose patterns are all positive proves the scrutinee positive in that
arm, and arms that together match every value of its machine type up to `0`
prove it positive in the later arms, so
`match i { i8::MIN..=0 => 0, _ => i.ilog2() }` passes. An arm bounds the
scrutinee by the greatest upper bound of its patterns, and the later arms by
the greatest value of the machine type that the earlier arms leave unmatched,
as `next_power_of_two` needs. The name of a name arm or of a `name @` binding
has the facts that its arm proves of the scrutinee, so
`n @ 1..=10 => math(a / n)` and `n @ 1..=u8::MAX => n.ilog2()` pass. A guard
has the facts of its pattern, and the arm's body also has the facts that the
guard proves. A guarded arm's pattern proves nothing for the later arms, but a
guarded `_` or name arm gives them the facts of its guard's failure, other than
those about its own binding, so `match d { _ if d == 0 => .., _ => n / d }`
passes.

`matches!(e, pat)` and `matches!(e, pat if guard)`, with an optional trailing
comma, take any pattern and guard that a `match` arm takes and mean
`match e { pat if guard => true, _ => false }`. They lower to that arm's
condition over the scrutinee bound once, as
`(let «match» : Int := e; (0 ≤ «match» ∧ «match» ≤ 9))`, a decidable `bool`
unless its scrutinee or guard is not. A `name @` binding is in scope only in
the guard, where it must be used. When `matches!` holds, its arm's facts hold,
and when it fails, those of the `_` arm do, other than facts about the binding,
so `matches!(d, 1..=255) ==> n / d` and `!matches!(d, 0) ==> n / d` pass. A
pattern that matches every value without a guard, such as `_`, is rejected, as
are other macros and other delimiters.

An integer constant lowers to its value on the profile v1 target, where
`usize` and `isize` are 64 bits wide: `usize::MAX` lowers to
`(18446744073709551615 : Int)`. As in Rust, `T::MIN` and `T::MAX` have type
`T` and `T::BITS` has type `u32`, so arithmetic on them needs `math` like any
other machine integer, as in `math(a) + math(b) <= math(usize::MAX)`. A
nonzero constant guards a divisor as a nonzero literal does. No other path is
accepted: not other constants, not methods such as `usize::max_value()`, and
not longer paths such as `core::usize::MAX`.

The following parse but are rejected by the profile v1 lowering:
`old`, `modifies`, `ensures_unwind`, `after_expiry`, references, slices, and
generics.

## Diagnostics

Errors are rendered `rustc`-style with exact spans: byte offsets index the
UTF-8 source and columns count Unicode scalar values.

| Code | Rejects |
| :--- | :--- |
| `E_ANNEAL_AMBIGUOUS_SPEC_ARITH` | `+ - * / %` or unary `-` on a machine integer outside `math`, a shift by an amount that is not a constant, or `clamp` with bounds that are not constants |
| `E_ANNEAL_UNGUARDED_SPEC_DIV` | `/`, `%`, division/remainder methods (`div_ceil`, `div_euclid`, `rem_euclid`, `wrapping_div`, `wrapping_rem`, `wrapping_div_euclid`, `wrapping_rem_euclid`, `saturating_div`, `next_multiple_of`), or `_div` intrinsics whose divisor may be zero |
| `E_ANNEAL_UNGUARDED_SPEC_LOG` | `ilog2` whose receiver may not be positive |
| `E_ANNEAL_UNGUARDED_SPEC_OVERFLOW` | `next_power_of_two` or `next_multiple_of` whose result may overflow |
| `E_ANNEAL_EAGER_CLAUSE_JOIN` | `&` or `\|` between `bool`s |
| `E_ANNEAL_AMBIGUOUS_NEGATION` | `!a == b` and `!a != b` |
| `E_ANNEAL_CHAINED_COMPARISON` | `a < b < c` |
| `E_ANNEAL_IMPURE_SPEC_EXPR` | assignments, blocks that bind no name, loops, `let mut`, `let` patterns and `let ... else`, `unsafe` helpers |
| `E_ANNEAL_UNUSED_LET` | a `let` binding that the rest of its block never uses, or a pattern binding that its arm never uses |
| `E_ANNEAL_NON_EXHAUSTIVE_MATCH` | an empty `match`, a `bool` `match` without both `true` and `false`, or an integer `match` without a final `_` or name arm |
| `E_ANNEAL_UNREACHABLE_MATCH_ARM` | a `match` pattern or arm that earlier patterns already cover |
| `E_ANNEAL_UNDECIDABLE_SPEC_IF` | an `if` choosing an integer or `()`, or a `bool` cast with `as`, whose condition or operand calls a `bool` helper, names a `bool` helper parameter, or compares `()` values |
| `E_ANNEAL_OLD_IN_PRECONDITION` / `E_ANNEAL_UNSUPPORTED_OLD` | `old(...)` |
| `E_ANNEAL_SAFETY_REQUIRES_ON_SAFE_FN` | `safety_requires` on a safe function |
| `E_ANNEAL_SAFETY_DOC_MISSING` / `E_ANNEAL_SAFETY_DOC_MISMATCH` | a function with safety precondition clauses (`safety_requires`, or `requires` on `unsafe fn`) that is missing a `/// # Safety` doc comment or whose `/// # Safety` section is not byte-identical to the canonical generated Markdown (enforced by default via `--safety-docs=error`; downgrade with `--safety-docs=warn` or opt out with `--safety-docs=allow` / `--allow-safety-docs`) |
| `E_ANNEAL_SPEC_UNKNOWN_IDENT` / `E_ANNEAL_SPEC_UNKNOWN_FN` / `E_ANNEAL_SPEC_UNKNOWN_FIELD` | unbound names or unknown/out-of-range struct/tuple-struct fields (with did-you-mean hints) |
| `E_ANNEAL_SPEC_TYPE_MISMATCH` / `E_ANNEAL_SPEC_LITERAL_RANGE` / `E_ANNEAL_SPEC_TYPE_ANNOTATION_NEEDED` | ill-typed expressions |
| `E_ANNEAL_SPEC_SHADOWING` | an `ensures` binder that shadows a parameter, and a `let` or pattern binding that shadows a parameter, the `ensures` binder, an enclosing binding, or a helper |
| `E_ANNEAL_PURE_RECURSION` | recursive helpers |
| `E_ANNEAL_UNSUPPORTED_CLAUSE` / `E_ANNEAL_UNKNOWN_CLAUSE` / `E_ANNEAL_UNKNOWN_ATTRIBUTE` / `E_ANNEAL_RETIRED_ATTRIBUTE` / `E_ANNEAL_REDUNDANT_EFFECT_DEFAULT` | clauses outside profile v1, unknown/retired attributes (`trait_spec`, `law`, `lender_footprint`, `vacuous_ok`, `feature`), or retired positive effect defaults (`total`, `terminates`, `no_panic`, `no_unwind`, `no_abort`) |
| `E_ANNEAL_USE_METHOD_SYNTAX` | retired free-function arithmetic duplicate (`wrapping_*`, `saturating_*`, `abs_diff`); use Rust method syntax |
| `E_ANNEAL_UNSUPPORTED_TYPE` / `E_ANNEAL_SPEC_UNSUPPORTED_EXPR` | types, expressions, and `match` patterns outside profile v1 |
| `E_ANNEAL_DUPLICATE_TARGET` / `E_ANNEAL_DUPLICATE_CLAUSE` / `E_ANNEAL_DUPLICATE_HELPER` / `E_ANNEAL_CONFLICTING_EFFECTS` / `E_ANNEAL_UNSATISFIABLE_NEVER_EFFECTS` / `E_ANNEAL_MAY_UNWIND_UNDER_ABORT` | duplicates, conflicting effect qualifiers, bare `-> !` total-normal specs, and `may_unwind` under `--panic abort` |
| `E_ANNEAL_IGNORED_ATTRIBUTE` / `E_ANNEAL_IGNORED_HINT` | an `anneal::` attribute in an unread position, or an in-body hint inside a captured body that was not bound to an active MIR anchor |
| `E_ANNEAL_HINT_TAIL_POSITION` | a proof hint in tail expression position inside a captured body without a trailing `;` |
| `E_ANNEAL_UNKNOWN_HINT_MACRO` / `E_ANNEAL_RETIRED_HINT_MACRO` / `E_ANNEAL_FORBIDDEN_ASSUME_HINT` | unknown `anneal::<macro>!` invocation, retired `assert_by!`/`decreases!`, or forbidden in-body `anneal::assume!` |
| `E_ANNEAL_RAW_LEAN_IN_SPEC` | `lean: "..."` inside `#[anneal::spec(...)]` (use `lean: "..."` only in zero-TCB hints) |
| `E_ANNEAL_INVARIANT_OUTSIDE_LOOP` / `E_ANNEAL_DUPLICATE_DECREASES` / `E_ANNEAL_LOOP_INV_BOTH_RUST_AND_LEAN` | `loop_invariant!` outside a natural loop SCC, multiple `decreases:` clauses in one loop, or combining Rust `P` and `lean: "..."` in `loop_invariant!` |
| `E_ANNEAL_CONFLICTING_PROOF_METHOD` / `E_ANNEAL_NESTED_PROOF_BY` / `E_ANNEAL_INVALID_PROOF_BY_STMT` | combining `by { ... }` with `lean: "..."`, nested `by { ... }`, or non-hint statements inside `proof_assert!(P, by { ... })` |
| `E_ANNEAL_SNAPSHOT_NOT_DOMINATING` / `E_ANNEAL_SNAPSHOT_REASSIGN` | non-dominating or reassigned `snapshot!` binder |
| `E_ANNEAL_OLD_NON_PARAM_LOCAL` / `E_ANNEAL_NESTED_OLD` | `old(...)` inside a hint referring to a non-parameter local (use `snapshot!`), or nested `old(old(...))` |
| `E_ANNEAL_HINT_UNKNOWN_LOCAL` / `E_ANNEAL_HINT_MAYBE_UNINIT` / `E_ANNEAL_HINT_AMBIGUOUS_MACRO_BINDING` / `E_ANNEAL_HINT_UNSUPPORTED_DEBUG_PROJECTION` / `E_ANNEAL_HINT_CONST_DEBUGINFO` | unresolved, uninitialized/moved, macro-poisoned, projected, or const-debuginfo locals at a hint anchor |
| `E_ANNEAL_MACRO_GENERATED_HINT_NEEDS_EXPAND` / `E_ANNEAL_MACRO_HINT_ORDINAL_MISMATCH` | macro-generated hint (`expansion_depth > 1`) missing `--expanded-specs` or mismatched ordinal count |
| `E_ANNEAL_INVALID_HINT_SPAN_MAP` / `E_ANNEAL_INVALID_CAPTURE_JSON` / `E_ANNEAL_MISSING_CAPTURE_CFG` | invalid `mir_span_map.json` or `capture.json` binding, or missing hinted body CFG during hint lowering |
| `E_ANNEAL_UNSUPPORTED_ATTRIBUTE` / `E_ANNEAL_UNSUPPORTED_HINT_CLAUSE` | parsed `anneal::` attribute (`#[anneal::invariant]`, `#[anneal::model]`, or trait `#[anneal::spec]`) or `proof_assert!(..., lean: "...")` clause not yet supported by Lean lowering |
| `E_ANNEAL_BARE_OR_COMPOUND_CFG` | any use of the `anneal` cfg other than `cfg_attr(anneal, ..)` enabling `anneal::` specification attributes, and the identifier `anneal` anywhere but there or in an `anneal::` path |
| `E_ANNEAL_CLAIM_COLLISION` | a claim derived from an item's path that equals another item's claim |
| `E_ANNEAL_CHECK_NAME_COLLISION` | two distinct specified items whose mangled `emit-checks` wrapper/test identifiers collide |
| `E_ANNEAL_UNMATCHED_QUANTIFIER_PATH` | an `emit-checks` quantifier clause whose resolved path does not match any analyzed specification item |
| `E_ANNEAL_UNSUPPORTED_IMPORT` | `use anneal::*`, `use anneal::{..}`, or renaming the crate |
| `E_ANNEAL_INVALID_TARGET` / `E_ANNEAL_INVALID_CLAIM` / `E_ANNEAL_RESERVED_HELPER_NAME` / `E_ANNEAL_RESERVED_PARAM_NAME` | unsafe-to-emit names |
| `E_ANNEAL_UNKNOWN_TARGET` / `E_ANNEAL_EMPTY_CLAIM` / `E_ANNEAL_INVALID_OPTIONS` | a `--target` that no item specifies or that is outside `--claim`, a `--claim` with no items, or inconsistent options |
| `E_ANNEAL_UNMATCHED_SPEC_IDENTITY` / `E_ANNEAL_DUPLICATE_CAPTURE_IDENTITY` | a specified item whose `rust-path-v1::...` identity matches 0 captured bodies in `--capture-json`, or duplicate body identities in `--capture-json` |
| `E_ANNEAL_SIGNATURE_MISMATCH` / `E_ANNEAL_UNSUPPORTED_EXTERNAL_STUB` | in `--format v2-specs` with `--capture-json`, a signature/`isUnsafe` mismatch against a captured body, or an `is_external` stub in the capture manifest |
| `E_ANNEAL_TARGET_REQUIRED` / `E_ANNEAL_VACUOUS_OK_REASON` / `E_ANNEAL_EMPTY_UNIT` / `E_ANNEAL_SPEC_ARITY` / `E_ANNEAL_SPEC_SYNTAX` | malformed input |

## Generated output

`Spec.lean` spells every conversion explicitly (no `↑` coercions) and
contains no Rust line numbers, so reformatting the Rust source leaves it
byte-identical. `cargo-anneal` compiles it with `autoImplicit` disabled.
It imports only `Trusted.MirSemantics` on top of `prelude`, and every global
name it references is qualified from `Int`, `Nat`, `True`, `False`, `Trusted`,
`Min`, `Max`, or its own namespace (`Spec.pure_h` or `Specs.S.C.pure_h`,
`Trusted.MirSemantics.intTdiv`). Helper parameters become Lean binders, so
those names (and `Specs`) are reserved for them.
`spec_span_map.json` maps each generated declaration's Lean line range to the
Rust span it came from.

The CI verifier also accepts `anneal-spec` units of its own under
`tests/zerocopy/`, whose specifications come from exactly one of a companion
`spec.rs` or a `spec_sources.json` such as `{"files": ["lib.rs"]}`. The
`zerocopy` specifications that used to live there are now written inline in
`zerocopy/src` and verified through `zerocopy/proofs`, so none remain.

A `zerocopy/proofs` unit can take its specification from inline attributes,
one claim at a time. Its `spec_sources.json` binds a claim, as in
`{"files": ["lib.rs"], "claim": "zc01_usize_pointer_metadata"}`, and the unit
checks in the span-free module `Specs/zerocopy/<claim>.lean` (from
`--format v2-module --crate-slug zerocopy --claim <claim>`) as its only
specification source, with `proof.specification` set to
`Specs.zerocopy.<claim>.specs`. `verify_zerocopy.py` verifies such a unit like
any other; the `anneal-spec` verifier checks that its module is fresh, and runs
its negative controls (a falsified inline specification and a mismatched
signature must both fail to verify) on `02_unit_pointer_metadata`.

The CI verifier also checks contract uniqueness: it lists the items specified
in every `zerocopy/src` file and in every companion `spec.rs`. An item
specified in `zerocopy/src` may not also be specified in a companion file, and
must be lowered by exactly one unit: an `anneal-spec` unit whose
`spec_sources.json` names its file, or a claim-bound `zerocopy/proofs` unit
that names its file and claim. Companion files are independent fixtures and
may specify the same item differently.

## Emitting runtime checks and property tests (`emit-checks`)

`anneal-spec-lower emit-checks` lowers the same Rust-syntax contracts into
advisory runtime wrappers and deterministic property-test harnesses:

```sh
cargo run -p anneal-spec-lower -- emit-checks \
  --src-root SRC --out-dir OUT FILE...
cargo run -p anneal-spec-lower -- emit-checks \
  --src-root SRC --harness proptest --check OUT FILE...
```

The subcommand writes three deterministic artifacts in `OUT` (checked by
`--check`) and is strictly outside Anneal's TCB (never consumed by proofs):

- `anneal_checks_wrappers.rs`: `#[cfg(anneal_checks)]` `pre_*`, `post_*`, and
  `checked_*` wrappers. Wrappers use `core` and sysroot `alloc` so they compile
  in `#![no_std]` crates (such as `zerocopy`); crates with `unexpected_cfgs`
  enabled should declare `cfg(anneal_checks)`.
- `anneal_checks_tests.rs`: `#[cfg(test)]` property-test harnesses supporting
  `--harness self-contained` (default; zero external crate dependencies using a
  seeded `SplitMix64` PRNG plus a scalar boundary matrix controlled by `--seed`
  and `--cases`) and `--harness proptest` (`proptest::proptest!` blocks).
- `anneal_checks_report.json`: structured inventory of checked functions and
  explicitly unchecked clauses.

Integer expressions evaluate in an embedded arbitrary-precision signed integer
(`rt::MathInt`) matching Lean's `Int` and `Trusted.MirSemantics` operators
(`intTdiv`, `intTmod`, `intEmod`, `intShiftLeft`, `intShiftRight`), so wide
`math(...)` clauses such as `math((-128i8) / (-1i8)) == 128` never panic or
wrap.

Non-executable clauses — syntactically validated `forall`/`exists` quantifiers,
abstract MIR `max_steps` bounds, `may_diverge`, and universal termination — are
recorded explicitly in `anneal_checks_report.json` and generated comments.
Functions with unchecked quantifier preconditions or `may_diverge` are emitted
as `#[ignore]` tests in the harness, and wrappers omit postcondition checks
when preconditions contain unchecked quantifiers so caller violations are never
blamed on the callee. `--target`, `--claim`, and `--crate-path` mirror the Lean
lowering selection options.
