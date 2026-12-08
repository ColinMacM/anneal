// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Negative `"spec-preflight"` vectors for declaration namespaces,
//! internal term-elaborator macros, and `open`/`export` alias guards.

/// Returns `(label, snippet, expected reason)` rows for declaration
/// namespaces, internal elaborator macros, and `open`/`export` guards.
pub(super) fn vectors() -> &'static [(&'static str, &'static str, &'static str)] {
    &[
        // Declaration-namespace guards: entering or declaring under the
        // `Trusted`/`Anneal`/`Proof` roots, every `reservedKernelRoots` root
        // (including `Init` and `Std`), and the `forbiddenSysUvPrefixes`
        // sub-scopes (which an earlier reference guard may reject first),
        // with `_root_` stripped.
        (
            "ns-trusted",
            "namespace Trusted\nend Trusted\n",
            "cannot enter reserved namespace Trusted",
        ),
        (
            "ns-anneal",
            "namespace Anneal\nend Anneal\n",
            "cannot enter reserved namespace Anneal",
        ),
        (
            "ns-proof",
            "namespace Proof\nend Proof\n",
            "cannot enter reserved namespace Proof",
        ),
        (
            "ns-nat",
            "namespace Nat\nend Nat\n",
            "cannot enter reserved namespace Nat",
        ),
        (
            "ns-init",
            "namespace Init\nend Init\n",
            "cannot enter reserved namespace Init",
        ),
        (
            "ns-std",
            "namespace Std\nend Std\n",
            "cannot enter reserved namespace Std",
        ),
        (
            "ns-internal-uv",
            "namespace Internal.UV\nend Internal.UV\n",
            "Internal.UV",
        ),
        (
            "ns-dynlib",
            "namespace Dynlib\nend Dynlib\n",
            "Dynlib",
        ),
        (
            "ns-root-trusted",
            "namespace _root_.Trusted\nend _root_.Trusted\n",
            "_root_.Trusted",
        ),
        (
            "decl-bare-nat",
            "def Nat : Nat := 0\n",
            "cannot declare reserved namespace Nat",
        ),
        (
            "decl-in-std",
            "def Std.evil : Nat := 0\n",
            "cannot declare in reserved namespace Std",
        ),
        (
            "decl-in-internal-uv",
            "def Internal.UV.evil : Nat := 0\n",
            "Internal.UV",
        ),
        (
            "term-default-or-of-nonempty",
            "def Spec.badDefault : Nat := default_or_ofNonempty% unsafe\n",
            "Lean.Parser.Term.defaultOrOfNonempty",
        ),
        (
            "term-value-of",
            "def Spec.valHelper : Nat := 0\ndef Spec.badVal : Nat := value_of% Spec.valHelper\n",
            "Lean.Parser.Term.valueOf",
        ),
        (
            "term-let-mvar",
            "def Spec.badLetMVar : Nat := let_mvar% ?m := 0; 0\n",
            "Lean.Parser.Term.letMVar",
        ),
        (
            "term-wait-if-type-mvar",
            "def Spec.badWaitTy : Nat := wait_if_type_mvar% ?m; 0\n",
            "Lean.Parser.Term.waitIfTypeMVar",
        ),
        (
            "term-wait-if-type-contains-mvar",
            "def Spec.badWaitTyC : Nat := wait_if_type_contains_mvar% ?m; 0\n",
            "Lean.Parser.Term.waitIfTypeContainsMVar",
        ),
        (
            "term-wait-if-contains-mvar",
            "def Spec.badWaitC : Nat := wait_if_contains_mvar% ?m; 0\n",
            "Lean.Parser.Term.waitIfContainsMVar",
        ),
        (
            "term-wait-for-expected-type",
            "def Spec.badWaitExp : Nat := wait_for_expected_type% 0\n",
            "Lean.Parser.Term.waitForExpectedType",
        ),
        (
            "term-clear",
            "def Spec.badClear (x : Nat) : Nat := clear% x; 0\n",
            "Lean.Parser.Term.clear",
        ),
        (
            "term-no-error-if-unused",
            "def Spec.badUnused : Nat := no_error_if_unused% 0\n",
            "Lean.Parser.Term.noErrorIfUnused",
        ),
        (
            "term-type-of",
            "def Spec.badTypeOf : Type := type_of% 0\n",
            "Lean.Parser.Term.typeOf",
        ),
        (
            "term-ensure-type-of",
            "def Spec.badEnsureTy : Nat := ensure_type_of% 0 \"msg\" 0\n",
            "Lean.Parser.Term.ensureTypeOf",
        ),
        (
            "term-ensure-expected-type",
            "def Spec.badEnsureExp : Nat := ensure_expected_type% \"msg\" 0\n",
            "Lean.Parser.Term.ensureExpectedType",
        ),
        (
            "term-no-implicit-lambda",
            "def Spec.badNoImp : Nat → Nat := no_implicit_lambda% (fun x => x)\n",
            "Lean.Parser.Term.noImplicitLambda",
        ),
        (
            "term-struct-inst-default",
            "def Spec.badStructDef : Nat := struct_inst_default%\n",
            "Lean.Parser.Term.structInstDefault",
        ),
        (
            "term-for-in-macro",
            "def Spec.badForIn : Nat := for_in% [1] 0 (fun _ s => pure (.yield s))\n",
            "Lean.Parser.Term.forInMacro",
        ),
        (
            "term-for-in-macro-prime",
            "def Spec.badForInP : Nat := for_in'% [1] 0 (fun _ _ s => pure (.yield s))\n",
            "Lean.Parser.Term.forInMacro'",
        ),
        (
            "open-only-uv",
            "open Std.Internal (UV.Loop.alive)\n",
            "disallowed open item Std.Internal.UV.Loop.alive",
        ),
        (
            "open-renaming-uv",
            "open Std.Internal renaming UV.Loop.alive -> uvAlive\n",
            "disallowed open item Std.Internal.UV.Loop.alive",
        ),
        (
            "open-renaming-chained-uv",
            "open Std renaming Internal -> IntNs\nopen IntNs (UV.Loop.alive)\n",
            "disallowed open item Std.Internal.UV.Loop.alive",
        ),
        (
            "open-renaming-alias-expected",
            "open Model renaming extFn -> Expected.claim\n",
            "cannot open renaming alias reserved namespace Expected",
        ),
        (
            "open-renaming-alias-trusted",
            "open Model renaming extFn -> Trusted.MirSemantics.UnitTheorem\n",
            "cannot open renaming alias reserved namespace Trusted",
        ),
        (
            "open-renaming-alias-opt-param",
            "open Model renaming extFn -> optParam\n",
            "disallowed open renaming alias optParam",
        ),
        (
            "open-renaming-alias-lean",
            "open Model renaming extFn -> Lean.Parser.fake\n",
            "cannot open renaming alias forbidden namespace Lean",
        ),
        (
            "export-uv",
            "export Std.Internal (UV.Loop.alive)\n",
            "disallowed export item Std.Internal.UV.Loop.alive",
        ),
        (
            "export-alias-expected",
            "export Model (Expected.claim)\n",
            "cannot export alias reserved namespace Expected",
        ),
        (
            "export-alias-io",
            "export Model (IO.println)\n",
            "cannot export alias forbidden namespace IO",
        ),
        (
            "export-alias-opt-param",
            "export Model (optParam)\n",
            "disallowed export alias optParam",
        ),
        (
            "open-std-async",
            "open Std (Async)\n",
            "disallowed open item Std.Async",
        ),
        (
            "ns-expected",
            "namespace Expected\ndef bad : Nat := 0\nend Expected\n",
            "cannot enter reserved namespace Expected",
        ),
        (
            "ns-captured",
            "namespace Captured\ndef bad : Nat := 0\nend Captured\n",
            "cannot enter reserved namespace Captured",
        ),
        (
            "ns-spec-preflight",
            "namespace SpecPreflight\ndef bad : Nat := 0\nend SpecPreflight\n",
            "cannot enter reserved namespace SpecPreflight",
        ),
        (
            "ns-trusted-boundary",
            "namespace TrustedBoundary\ndef bad : Nat := 0\nend TrustedBoundary\n",
            "cannot enter reserved namespace TrustedBoundary",
        ),
        (
            "in-export-persists-uv",
            "open Std in\nexport Std (Internal)\ndef Spec.badUv := Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "mutual-export-persists-uv",
            "mutual\nexport Std (Internal)\nend\ndef Spec.badMutUv := Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "section-export-persists-uv",
            "section\nexport Std (Internal)\nend\ndef Spec.badSecUv := Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "namespace-export-persists-uv",
            "namespace Spec.ExWrap\nexport Std (Internal)\nend Spec.ExWrap\ndef Spec.badNsUv := Spec.ExWrap.Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "namespace-reopen-export-persists-uv",
            "namespace Spec.ExRe\nexport Std (Internal)\nend Spec.ExRe\nnamespace Spec.ExRe\ndef badReUv := Internal.UV.Loop.alive\nend Spec.ExRe\n",
            "Internal.UV",
        ),
        (
            "nested-ns-partial-close-reopen-export-uv",
            "namespace Spec\nnamespace ExRe\nexport Std (Internal)\nend ExRe\nnamespace ExRe\ndef badReUv := Internal.UV.Loop.alive\nend ExRe\nend Spec\n",
            "Internal.UV",
        ),
        (
            "nested-ns-partial-close-open-export-uv",
            "namespace Spec\nnamespace ExOp\nexport Std (Internal)\nend ExOp\nopen ExOp\ndef badOpUv := Internal.UV.Loop.alive\nend Spec\n",
            "Internal.UV",
        ),
        (
            "three-hop-export-chain-uv",
            "namespace Spec.H1\nexport Std (Internal)\nend Spec.H1\nnamespace Spec.H2\nexport Spec.H1 (Internal)\nend Spec.H2\nnamespace Spec.H3\nexport Spec.H2 (Internal)\nend Spec.H3\ndef Spec.bad3Hop := Spec.H3.Internal.UV.Loop.alive\n",
            "Internal.UV",
        ),
        (
            "open-std-sync",
            "open Std (Sync)\n",
            "disallowed open item Std.Sync",
        ),
        (
            "export-std-sync",
            "export Std (Sync)\n",
            "disallowed export item Std.Sync",
        ),
        (
            "ref-std-sync",
            "def Spec.badSync := Std.Sync.Mutex\n",
            "Std.Sync",
        ),
        (
            "open-renaming-post-comma-async",
            "open Std renaming HashMap -> HM, Async -> BadAsync\n",
            "disallowed open item Std.Async",
        ),
        (
            "ns-specs",
            "namespace Specs\ndef bad : Nat := 0\nend Specs\n",
            "cannot enter reserved namespace Specs",
        ),
        (
            "export-specs-alias",
            "namespace Safe.Specs\ndef hijack : Prop := True\nend Safe.Specs\nexport Safe (Specs.hijack)\n",
            "cannot export alias reserved namespace Specs",
        ),
        (
            "export-string-hash",
            "export String (hash)\n",
            "disallowed opaque export target String.hash",
        ),
        (
            "export-std-stream-forin",
            "export Std.Stream (forIn)\n",
            "disallowed opaque export target Std.Stream.forIn",
        ),
        (
            "export-dynamic-mk",
            "export Dynamic (mk)\n",
            "cannot export forbidden namespace Dynamic",
        ),
        (
            "ref-dynamic-typename",
            "def Spec.badDyn := Dynamic.typeName\n",
            "disallowed reference Dynamic.typeName",
        ),
        (
            "ref-init-dynamic",
            "def Spec.badInitDyn := Init.Dynamic.x\n",
            "disallowed reference Init.Dynamic.x",
        ),
        (
            "ref-type-name",
            "def Spec.badTypeName := TypeName\n",
            "disallowed reference TypeName",
        ),
        (
            "ref-type-name-data",
            "def Spec.badTypeNameData := TypeNameData\n",
            "disallowed reference TypeNameData",
        ),
        (
            "ref-std-net",
            "def Spec.badNet := Std.Net.SocketAddress\n",
            "disallowed reference Std.Net.SocketAddress",
        ),
        (
            "ref-std-time",
            "def Spec.badTime := Std.Time.Timestamp\n",
            "disallowed reference Std.Time.Timestamp",
        ),
    ]
}
