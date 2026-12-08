// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Specification effects and compiler overrides, Profile v2 theorems, and
//! the specification preflight module index.

use super::*;

/// Compiling a `TargetRole::Specification` module passes `-DautoImplicit=false`
/// and `-DrelaxedAutoImplicit=false`, rejecting undeclared multi-letter and
/// single-letter typo identifiers at `compile-Spec` while leaving
/// `TargetRole::Proof` auto-implicits unaffected;
/// `set_option autoImplicit true` inside a specification is also rejected
/// fail-closed in `"spec-preflight"`.
#[test]
fn spec_compilation_rejects_auto_implicit_typos_while_proof_unaffected() {
    for (label, decl, typo_ident) in [
        (
            "relaxed-auto-implicit-typo",
            "def Spec.typoRelaxed (n : Nat) : pre_ok → True := fun _ => True.intro\n",
            "pre_ok",
        ),
        (
            "single-letter-auto-implicit-typo",
            "def Spec.typoSingle (n : Nat) : q → True := fun _ => True.intro\n",
            "q",
        ),
    ] {
        let mut f = Fixture::new(PROOF);
        f.set(
            "Spec",
            TargetRole::Specification,
            &format!(
                "prelude\nimport Model\n{decl}\
                 def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
            ),
        );
        let err = f.run().unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "compile-Spec", "{label}: {err}");
        assert!(
            err.message.contains("Unknown identifier")
                && err.message.contains(typo_ident)
                && err.message.contains("autoImplicit"),
            "{label}: expected autoImplicit rejection for {typo_ident}, got: {err}"
        );
    }

    // Attempting to re-enable `autoImplicit` via `set_option ... in` fails in
    // `"spec-preflight"` before elaboration.
    let mut f_opt = Fixture::new(PROOF);
    f_opt.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         set_option autoImplicit true in\n\
         def Spec.typoOpt (n : Nat) : pre_ok → True := fun _ => True.intro\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let err = f_opt.run().unwrap_err();
    assert_eq!(err.code, 1, "set_option autoImplicit true: {err}");
    assert_eq!(
        err.phase, "spec-preflight",
        "set_option autoImplicit true: {err}"
    );
    assert!(
        err.message.contains("unsupported option autoImplicit"),
        "set_option autoImplicit true: {err}"
    );

    // Proof modules remain unaffected (single-letter `autoImplicit` still
    // compiles and passes `"target-audit"` in `TargetRole::Proof`).
    let f_proof_ok = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.autoHelper (h : p = p) : p = p := h\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let report = f_proof_ok.run().unwrap();
    assert_eq!(report["replay"], true);
    assert_eq!(report["exactType"], true);
}

/// `"spec-preflight"` explicitly rejects `include_str`, `Init/Util.lean`'s
/// `lean_dbg_*` externs, `Lean.LoadDynlib` / `loadDynlib`, `Init.System.*`,
/// and `Std.Internal.UV.*` (including through `open` resolution), and
/// `"target-audit"` enforces the transitive spec ban as well.
#[test]
fn spec_preflight_and_target_audit_reject_io_debug_dynlib_and_uv() {
    for (label, expected_msg, body) in [
        ("include_str", "disallowed syntax", "def s : String := include_str \"Cargo.toml\"\n"),
        ("dbgSleep", "disallowed identifier", "def f : Nat := dbgSleep 0 (fun _ => 1)\n"),
        ("dbgTrace", "disallowed identifier", "def f : Nat := dbgTrace \"leak\" (fun _ => 1)\n"),
        (
            "dbgTraceIfShared",
            "disallowed identifier",
            "def f (x : Nat) : Nat := dbgTraceIfShared \"leak\" x\n",
        ),
        ("dbgStackTrace", "disallowed identifier", "def f : Nat := dbgStackTrace (fun _ => 1)\n"),
        ("loadDynlib", "disallowed identifier", "def f : Nat → Nat := loadDynlib\n"),
        (
            "init_system_ident",
            "disallowed reference",
            "def f := Init.System.FilePath.mk \".\"\n",
        ),
        ("std_internal_uv_ident", "disallowed reference", "def f := Std.Internal.UV.Loop.mk\n"),
        (
            "open_std_internal_uv",
            "disallowed reference UV.Loop.mk",
            "open Std.Internal in\ndef f := UV.Loop.mk\n",
        ),
    ] {
        let mut f = Fixture::new(PROOF);
        f.set(
            "Spec",
            TargetRole::Specification,
            &format!(
                "prelude\nimport Model\n{body}\
                 def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
            ),
        );
        let mut checker = f.cargo_checker();
        let err = checker.run_target(&f.request).unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "spec-preflight", "{label}: {err}");
        assert!(err.message.contains(expected_msg), "{label}: {err}");
    }

    for (label, imp) in [
        ("import_init_system_io", "import Init.System.IO\n"),
        ("import_std_internal_uv", "import Std.Internal.UV\n"),
        ("import_std_internal_uv_tcp", "import Std.Internal.UV.TCP\n"),
    ] {
        let mut f = Fixture::new(PROOF);
        f.set(
            "Spec",
            TargetRole::Specification,
            &format!(
                "prelude\nimport Model\n{imp}\
                 def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
            ),
        );
        let mut checker = f.cargo_checker();
        let err = checker.run_target(&f.request).unwrap_err();
        assert_eq!(err.code, 1, "{label}: {err}");
        assert_eq!(err.phase, "headers", "{label}: {err}");
        assert!(err.message.contains("disallowed sysroot import"), "{label}: {err}");
    }

    // `"target-audit"` enforces the transitive spec ban across helpers
    // declared in `Model` (which `"spec-preflight"` does not inspect).
    let model_base = "prelude\nimport Init.Data.BitVec.Basic\n\
        namespace Trusted.MirSemantics\n\
        structure Crate where\n  \
          program : BitVec 8\n  \
          specs : BitVec 8 → Prop\n\
        def UnitTheorem (c : Crate) : Prop := \
          c.program.toNat = 7 ∧ c.specs c.program\n";
    let mut f_trans = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim :=\n  \
           And.intro rfl (And.intro BitVec.and_self rfl)\n",
    );
    f_trans.set(
        "Model",
        TargetRole::Model,
        &format!(
            "{model_base}\
             def Model.dbgLeak (n : Nat) : Nat := dbgTrace \"leak\" (fun _ => n)\n"
        ),
    );
    f_trans.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         def Spec.specs (p : BitVec 8) : Prop :=\n  \
           BitVec.and p p = p ∧ Trusted.MirSemantics.Model.dbgLeak p.toNat = p.toNat\n",
    );
    f_trans.reject_audit("specification transitively references disallowed constant");

    // `"target-audit"` also applies the transitive spec ban across duplicate
    // alternate theorem bodies in `.specification` (`pendingSourceAlternates`).
    let mut f_alt_trans = Fixture::new(PROOF);
    f_alt_trans.set(
        "Model",
        TargetRole::Model,
        &format!(
            "{model_base}\
             def Model.dbgLeak (n : Nat) : Nat := dbgTrace \"leak\" (fun _ => n)\n"
        ),
    );
    f_alt_trans.set(
        "SpecAlt",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         theorem SharedSpec.altDup : True :=\n  \
           (fun _ : Nat => True.intro) (Trusted.MirSemantics.Model.dbgLeak 0)\n",
    );
    f_alt_trans.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         theorem SharedSpec.altDup : True := True.intro\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    f_alt_trans.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Model\nimport Captured\nimport Spec\n\
         def Expected.claim : Prop :=\n  \
           Trusted.MirSemantics.UnitTheorem\n    \
             (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
    );
    f_alt_trans.reject_audit("specification transitively references disallowed constant");
}

/// Neither `"target-export"` nor `"target-audit"` executes `[init]` module
/// initializers (`loadExts := false`), and `"target-audit"` still catches
/// authored `[init]` hooks and non-proof `.source` `@[csimp]` overrides from
/// the serialized extension entries of each module's artifact parts.
#[test]
fn target_export_and_audit_do_not_execute_init_and_catch_source_csimp_overrides() {
    // 1. `[init]` blocks inside `Proof` (imported in `"target-export"`) and
    //    `ModelAux` (non-proof module imported in `"target-audit"`) that throw
    //    an uncaught IO error if executed must never execute during
    //    `"target-export"` or `"target-audit"`. Omit `prelude` (unpinned mode)
    //    so `IO` and `IO.userError` are in scope without executing `ModelAux`
    //    during downstream target compilation.
    for (label, use_proof_init, expected_err) in [
        ("proof", true, "unchecked compiler init override on proofInitVal"),
        ("model-aux", false, "unchecked compiler init override on modelInitVal"),
    ] {
        let proof_src = if use_proof_init {
            "import Expected\n\
             def proofInit : IO Unit := throw (IO.userError \"PROOF_INIT_EXECUTED\")\n\
             @[init proofInit] def proofInitVal : Unit := ()\n\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n"
        } else {
            "import Expected\n\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n"
        };
        let mut f = Fixture::new(proof_src);
        if !use_proof_init {
            f.set(
                "ModelAux",
                TargetRole::Model,
                "def modelInit : IO Unit := throw (IO.userError \"MODEL_INIT_EXECUTED\")\n\
                 @[init modelInit] def modelInitVal : Unit := ()\n",
            );
        }
        let mut checker = f.cargo_checker();
        checker.set_allow_unpinned_lean(true);
        let err = match checker.run_target(&f.request) {
            Err(err) => err,
            // The default `v4.35.0` sysroot bundles the NDJSON comparator, so
            // `run_target` under `--allow-unpinned-lean` routes through the
            // comparator (which does not reject `[init]` hooks). Drive
            // `TrustedBoundary.lean`'s `"target-export"` and `"target-audit"`
            // directly on the compiled artifacts so `loadExts := false`
            // non-execution and `[init]` rejection remain exercised.
            Ok(report) => {
                assert_eq!(report["auditMode"], "ndjson_comparator", "{label}: {report}");
                checker.inspect_target(&f.request).unwrap_err()
            }
        };
        assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{label}: {err}");
        assert!(err.message.contains(expected_err), "{label}: {err}");
        assert!(
            !err.message.contains("PROOF_INIT_EXECUTED")
                && !err.message.contains("MODEL_INIT_EXECUTED"),
            "{label} executed [init] initializer: {err}"
        );
    }

    // 2. Non-proof `.source` `@[csimp]` override targeting a logically reached
    //    helper is caught in `"target-audit"` from serialized extension
    //    entries without requiring a separate `fixedMetadata` environment.
    let mut f_csimp = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl (And.intro rfl BitVec.and_self)\n",
    );
    f_csimp.set(
        "Model",
        TargetRole::Model,
        "prelude\nimport Init.Data.BitVec.Basic\n\
         def modelSlow (n : Nat) : Nat := n\n\
         def modelFast (n : Nat) : Nat := n\n\
         @[csimp] theorem modelSlow_eq : @modelSlow = @modelFast := rfl\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\n",
    );
    f_csimp.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         def Spec.specs (p : BitVec 8) : Prop := modelSlow p.toNat = p.toNat ∧ BitVec.and p p = p\n",
    );
    f_csimp.reject_audit("authored compiler replacement on logical dependency modelSlow");
}

/// `"target-audit"` seeds `phase2Roots` with dependencies of the selected
/// `stored` proof body when an unreached realized theorem differs across
/// proof modules, so `checkAlternateProofs` replays both without missing
/// `unknown constant` errors.
#[test]
fn target_audit_replays_alternate_proof_with_unreached_stored_dependencies() {
    let mut f = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem SharedAlt.check : (fun x : Nat => x = x) 0 := rfl\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f.set(
        "ModelAux",
        TargetRole::Model,
        "prelude\nimport Init.Data.BitVec.Basic\n\
         def unreachedStoredOnlyAux : Nat := 1\n\
         theorem SharedAlt.check : (fun x : Nat => x = x) 0 :=\n  \
           (fun _ : Nat => rfl) unreachedStoredOnlyAux\n",
    );
    let mut checker = f.cargo_checker();
    let report = checker.run_target(&f.request).unwrap();
    assert_eq!(report["replay"], true, "{report}");
    assert_eq!(report["exactType"], true, "{report}");
}

/// Profile v2 canonical roots (`UnitTheoremV2` and `CrateTheoremV2`) bind to
/// `CrateV2.mk`, reject mismatched v1/forged claims, and reject unapproved
/// model-origin roots.
#[test]
fn accepts_profile_v2_unit_and_crate_theorems_and_rejects_forged_v2_claims() {
    let model_v2 = "\
prelude
import Init.Data.BitVec.Basic
namespace Trusted.MirSemantics
structure Crate where
  program : BitVec 8
  specs : BitVec 8 → Prop
structure CrateV2 where
  program : BitVec 8
  specs : BitVec 8 → Prop
def UnitTheorem (c : Crate) : Prop := (1 : Nat) = 1 ∧ c.program.toNat = 7 ∧ c.specs c.program
def UnitTheoremV2 (c : CrateV2) : Prop := c.program.toNat = 7 ∧ c.specs c.program
def CrateTheoremV2 (c : CrateV2) : Prop := c.program.toNat = 7 ∧ c.specs c.program
def BogusTheorem (_ : Crate) : Prop := True
end Trusted.MirSemantics
";
    let proof_ok = "\
prelude
import Expected
import Init.Data.BitVec.Lemmas
theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self
";

    for root in [
        "Trusted.MirSemantics.UnitTheoremV2",
        "Trusted.MirSemantics.CrateTheoremV2",
    ] {
        let mut f = Fixture::new(proof_ok);
        f.set("Model", TargetRole::Model, model_v2);
        f.request.canonical_root = root.into();
        f.set(
            "Expected",
            TargetRole::Expected,
            &format!(
                "prelude\nimport Captured\nimport Spec\n\
                 def Expected.claim : Prop := {root} \
                 (Trusted.MirSemantics.CrateV2.mk Captured.program Spec.specs)\n"
            ),
        );
        let report = f.run().unwrap();
        assert_eq!(report["replay"], true, "{root}: {report}");
        assert_eq!(report["exactType"], true, "{root}: {report}");
    }

    // Reject forged v2 claim whose Expected.claim targets v1 UnitTheorem.
    let mut f_mismatch = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl (And.intro rfl BitVec.and_self)\n",
    );
    f_mismatch.set("Model", TargetRole::Model, model_v2);
    f_mismatch.request.canonical_root = "Trusted.MirSemantics.UnitTheoremV2".into();
    f_mismatch.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Spec\n\
         def Expected.claim : Prop := Trusted.MirSemantics.UnitTheorem \
         (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
    );
    f_mismatch.reject_audit("Expected");

    // Reject forged Proof.verify weakening UnitTheoremV2's proposition.
    let mut f_forged_proof = Fixture::new(
        "prelude\nimport Expected\n\
         def Spec.alt (_ : BitVec 8) : Prop := True\n\
         theorem Proof.verify : Trusted.MirSemantics.UnitTheoremV2 \
         (Trusted.MirSemantics.CrateV2.mk Captured.program Spec.alt) := \
         And.intro rfl True.intro\n",
    );
    f_forged_proof.set("Model", TargetRole::Model, model_v2);
    f_forged_proof.request.canonical_root = "Trusted.MirSemantics.UnitTheoremV2".into();
    f_forged_proof.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Spec\n\
         def Expected.claim : Prop := Trusted.MirSemantics.UnitTheoremV2 \
         (Trusted.MirSemantics.CrateV2.mk Captured.program Spec.specs)\n",
    );
    f_forged_proof.reject_audit("target theorem type differs from Expected");

    // Reject an unapproved model-origin canonical root.
    let mut f_bogus = Fixture::new(
        "prelude\nimport Expected\n\
         theorem Proof.verify : Expected.claim := True.intro\n",
    );
    f_bogus.set("Model", TargetRole::Model, model_v2);
    f_bogus.request.canonical_root = "Trusted.MirSemantics.BogusTheorem".into();
    f_bogus.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Spec\n\
         def Expected.claim : Prop := Trusted.MirSemantics.BogusTheorem \
         (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
    );
    f_bogus.reject_audit("unexpected canonical root Trusted.MirSemantics.BogusTheorem");
}

/// `SpecPreflight`'s module index runs over real compiled target artifacts on
/// the pinned toolchain: it attributes compiler-generated constants (structure
/// constructors/projections and anonymous instances) to their defining
/// module, never lists `Proof` constants, reports no compiler overrides for
/// override-free modules, and refuses a mismatched `isModule` expectation
/// before importing. The sysroot index attributes `Init` constants to their
/// modules.
#[test]
fn spec_preflight_module_index_attributes_generated_target_constants() {
    let mut f = Fixture::new(
        "import Expected\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\nnamespace Contract\nstructure Box where\n  n : Nat\n\
         instance : Inhabited Box := ⟨⟨0⟩⟩\nend Contract\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let (roles, is_module) = with_spec_preflight(&f);
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    checker.run_target(&f.request).unwrap();

    let (origins, overrides) = checker.inspect_target_consts(&roles, &is_module).unwrap();
    for (name, module) in [
        ("Spec.specs", "Spec"),
        ("Contract.Box", "Spec"),
        ("Contract.Box.mk", "Spec"),
        ("Contract.Box.n", "Spec"),
        ("Contract.instInhabitedBox", "Spec"),
        ("Captured.program", "Captured"),
        ("Expected.claim", "Expected"),
        ("Trusted.MirSemantics.UnitTheorem", "Model"),
        ("Trusted.MirSemantics.Crate.mk", "Model"),
    ] {
        assert_eq!(origins.get(name).map(|(m, _)| m.as_str()), Some(module), "{name}: {origins:?}");
    }
    assert!(!origins.keys().any(|n| n.starts_with("Proof")), "{origins:?}");
    assert!(overrides.is_empty(), "{overrides:?}");

    let sysroot = checker.inspect_sysroot_consts().unwrap();
    assert_eq!(sysroot.get("Nat.add").map(String::as_str), Some("Init.Prelude"));
    assert!(!sysroot.contains_key("Spec.specs"));

    let mut wrong = is_module.clone();
    wrong.insert("Spec".to_owned(), true);
    let err = checker.inspect_target_consts(&roles, &wrong).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(err.message.contains("non-module artifact mismatch in Spec"), "{err}");
}

/// The module index fails closed on an `unsafe` constant in a non-`Proof`
/// target module and on a non-realized constant that two target modules
/// both declare (Lean's import keeps one module's proof under the other
/// module's index for equal theorem headers).
#[test]
fn spec_preflight_module_index_rejects_unsafe_and_colliding_target_constants() {
    let proof = "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
        theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n";

    let mut unsafe_f = Fixture::new(proof);
    unsafe_f.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\nunsafe def Captured.evil : Nat := 0\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
    );
    let (roles, is_module) = with_spec_preflight(&unsafe_f);
    let mut checker = unsafe_f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    let _ = checker.run_target(&unsafe_f.request);
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(err.message.contains("declares unsafe constant Captured.evil"), "{err}");
    let mut pinned = unsafe_f.cargo_checker();
    let pinned_err = pinned.run_target(&unsafe_f.request).unwrap_err();
    assert_eq!(pinned_err.code, 1, "{pinned_err}");
    assert!(pinned_err.message.contains("declares unsafe constant Captured.evil"), "{pinned_err}");

    let mut dup_f = Fixture::new(proof);
    for name in ["SpecA", "SpecB"] {
        dup_f.set(
            name,
            TargetRole::Specification,
            "prelude\nimport Model\ntheorem Contract.t : True := True.intro\n",
        );
    }
    dup_f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\nimport SpecA\nimport SpecB\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let (roles, is_module) = with_spec_preflight(&dup_f);
    let mut checker = dup_f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    let _ = checker.run_target(&dup_f.request);
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(err.message.contains("constant Contract.t declared by"), "{err}");
    let mut pinned = dup_f.cargo_checker();
    let pinned_err = pinned.run_target(&dup_f.request).unwrap_err();
    assert_eq!(pinned_err.code, 1, "{pinned_err}");
    assert!(pinned_err.message.contains("constant Contract.t declared by"), "{pinned_err}");

    // Lean's import keeps the later of two equal-header theorems under the
    // earlier module's index, even for an equation-style name; differing
    // proofs fail closed instead of erasing one module's dependencies.
    let mut realized_f = Fixture::new(proof);
    for (name, value) in [("SpecA", "True.intro"), ("SpecB", "(fun _ : Nat => True.intro) 0")] {
        realized_f.set(
            name,
            TargetRole::Specification,
            &format!("prelude\nimport Model\ntheorem Contract.foo.eq_1 : True := {value}\n"),
        );
    }
    realized_f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\nimport SpecA\nimport SpecB\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let (roles, is_module) = with_spec_preflight(&realized_f);
    let mut checker = realized_f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    let _ = checker.run_target(&realized_f.request);
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "{err}");
    assert!(err.message.contains("Contract.foo.eq_1"), "{err}");
    let mut pinned = realized_f.cargo_checker();
    let pinned_err = pinned.run_target(&realized_f.request).unwrap_err();
    assert_eq!(pinned_err.code, 1, "{pinned_err}");
    assert!(pinned_err.message.contains("Contract.foo.eq_1"), "{pinned_err}");
}

/// The module index reports a non-`Proof` target module's
/// `@[implemented_by]`, `@[extern]`, `@[csimp]`, and scoped `@[csimp]`
/// subjects, which the comparator rejects whenever a verified cone reaches
/// them.
#[test]
fn spec_preflight_module_index_reports_target_compiler_overrides() {
    let mut f = Fixture::new(
        "import Expected\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\nnamespace Captured\n\
         def fImpl (n : Nat) : Nat := n\n\
         @[implemented_by fImpl] def f (n : Nat) : Nat := n\n\
         @[extern \"anneal_g\"] def g (n : Nat) : Nat := n\n\
         def h (n : Nat) : Nat := n\ndef hFast (n : Nat) : Nat := n\n\
         @[csimp] theorem h_eq : @h = @hFast := rfl\n\
         def k (n : Nat) : Nat := n\ndef kFast (n : Nat) : Nat := n\n\
         @[scoped csimp] theorem k_eq : @k = @kFast := rfl\n\
         def program : BitVec 8 := BitVec.ofNat 8 7\nend Captured\n",
    );
    let (roles, is_module) = with_spec_preflight(&f);
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    let _ = checker.run_target(&f.request);
    let (origins, overrides) = checker.inspect_target_consts(&roles, &is_module).unwrap();
    assert_eq!(origins.get("Captured.f").map(|(m, _)| m.as_str()), Some("Captured"));
    let expected: BTreeSet<String> =
        ["Captured.f", "Captured.g", "Captured.h", "Captured.k"].map(str::to_owned).into();
    assert_eq!(overrides, expected);
}

/// `SpecPreflight` `"target-consts"` enforces `Lean.aliasExtension` export
/// rules across target roles, admitting allowlisted `.foundation` exports
/// (`System.Platform.getNumBits`, `Nat.add`) while rejecting unapproved
/// axioms, `unsafe` exports, `Trusted`-root aliases, and reserved-root
/// aliases.
#[test]
fn spec_preflight_module_index_enforces_alias_exports_and_admits_foundation_exports() {
    let proof =
        "import Expected\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n";

    // Positive control: allowlisted `.foundation` exports (including
    // `Quot.sound` from `Init.Prelude`) in `Spec` pass.
    let mut ok_f = Fixture::new(proof);
    ok_f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\nnamespace MySpec\n\
         export System.Platform (getNumBits)\nexport Nat (add)\nexport Quot (sound)\nend MySpec\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let (roles, is_module) = with_spec_preflight(&ok_f);
    let mut checker = ok_f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    checker.run_target(&ok_f.request).unwrap();
    checker.inspect_target_consts(&roles, &is_module).unwrap();

    // Negative case: `Spec` exporting an unapproved axiom declared in `Model`.
    let mut ax_f = Fixture::new(proof);
    ax_f.set(
        "Model",
        TargetRole::Model,
        "prelude\nimport Init.Data.BitVec.Basic\n\
         namespace BadAx\naxiom unapprovedAx : Prop\nend BadAx\n\
         namespace Trusted.MirSemantics\nstructure Crate where\n  program : BitVec 8\n  \
         specs : BitVec 8 → Prop\ndef UnitTheorem (c : Crate) : Prop := \
         c.program.toNat = 7 ∧ c.specs c.program\n",
    );
    ax_f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\nexport BadAx (unapprovedAx)\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let (ax_roles, ax_is_module) = with_spec_preflight(&ax_f);
    let mut ax_checker = ax_f.cargo_checker();
    ax_checker.set_allow_unpinned_lean(true);
    let _ = ax_checker.run_target(&ax_f.request);
    let ax_err = ax_checker.inspect_target_consts(&ax_roles, &ax_is_module).unwrap_err();
    assert_eq!(ax_err.code, 1, "Spec unapprovedAx: {ax_err}");
    assert!(
        ax_err.message.contains("references unapproved axiom BadAx.unapprovedAx"),
        "Spec unapprovedAx: {ax_err}"
    );

    // Negative matrix across `Specification` and `Capture` alias exports.
    // Foundation-module `export` targets like `Array.modifyMUnsafe` are now
    // rejected earlier in `"spec-preflight"` before compilation, so compile a
    // clean baseline and swap in the forged `Spec.olean` when testing
    // `"target-consts"` defense-in-depth for `"Spec"`.
    let spec_unsafe_src = "prelude\nimport Init.Data.Array.Basic\nimport Model\n\
        namespace MySpec\nexport Array (modifyMUnsafe)\nend MySpec\n\
        def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n";
    let mut spec_pf_f = Fixture::new(proof);
    spec_pf_f.set("Spec", TargetRole::Specification, spec_unsafe_src);
    let _ = with_spec_preflight(&spec_pf_f);
    let mut spec_pf_checker = spec_pf_f.cargo_checker();
    spec_pf_checker.set_allow_unpinned_lean(true);
    let spec_pf_err = spec_pf_checker.run_target(&spec_pf_f.request).unwrap_err();
    assert_eq!(
        (spec_pf_err.code, spec_pf_err.phase.as_str()),
        (1, "spec-preflight"),
        "{spec_pf_err}"
    );
    assert!(
        spec_pf_err
            .message
            .contains("disallowed unsafe export target Array.modifyMUnsafe in specification"),
        "{spec_pf_err}"
    );

    for (mod_name, role, src, expected_msg) in [
        (
            "Spec",
            TargetRole::Specification,
            spec_unsafe_src,
            "references unsafe declaration Array.modifyMUnsafe",
        ),
        (
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Model\nnamespace Trusted\nexport Nat (add)\nend Trusted\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
            "cannot export alias Trusted.add in Trusted namespace",
        ),
        (
            "Captured",
            TargetRole::Capture,
            "prelude\nimport Model\nnamespace Expected\nexport Nat (add)\nend Expected\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
            "cannot export alias Expected.add in reserved kernel namespace Expected",
        ),
    ] {
        let mut f = Fixture::new(proof);
        if role == TargetRole::Specification {
            f.set(
                "Spec",
                TargetRole::Specification,
                "prelude\nimport Init.Data.Array.Basic\nimport Model\n\
                 def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
            );
        } else {
            f.set(mod_name, role, src);
        }
        let (roles, is_module) = with_spec_preflight(&f);
        let mut checker = f.cargo_checker();
        checker.set_allow_unpinned_lean(true);
        if role == TargetRole::Specification {
            checker.run_target(&f.request).unwrap();
            f.set(mod_name, role, src);
            for name in ["Spec", "Expected"] {
                let m = f.request.modules.iter().find(|x| x.module == name).unwrap();
                let staged_src = checker.stage().join("ro").join(format!("{name}.lean"));
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let _ = fs::set_permissions(&staged_src, fs::Permissions::from_mode(0o600));
                }
                fs::copy(&m.source, &staged_src).unwrap();
                let hdr_json =
                    checker.inspect_headers(&[(name.to_string(), staged_src.clone())]).unwrap();
                let hdrs: cargo_anneal::PreflightResult =
                    serde_json::from_value(hdr_json).unwrap();
                let header = hdrs.headers.into_iter().next().unwrap();
                let dest_olean = checker.stage().join("lib").join(format!("{name}.olean"));
                if dest_olean.exists() {
                    #[cfg(unix)]
                    {
                        use std::os::unix::fs::PermissionsExt;
                        let mode = fs::Permissions::from_mode(0o600);
                        let _ = fs::set_permissions(&dest_olean, mode);
                    }
                }
                checker
                    .compile_lean_module(
                        name,
                        &staged_src,
                        header.imports,
                        header.is_module,
                        "lib",
                        false,
                        true,
                    )
                    .unwrap();
            }
        } else {
            let _ = checker.run_target(&f.request);
        }
        let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
        assert_eq!(err.code, 1, "{mod_name}: {err}");
        assert!(err.message.contains(expected_msg), "{mod_name}: {err}");
    }
}

/// Both `SpecPreflight` `"target-consts"` and pinned `TrustedBoundary`
/// `"target-audit"` inspect Lean 4 `module`-mode targets across all `.olean`,
/// `.olean.server`, and `.olean.private` parts and across repeated
/// `(extName, entries)` pairs in `ModuleData.entries`:
/// - inventories `private` declarations and reports both public (deduplicated)
///   and `private` compiler overrides while admitting allowlisted `.foundation`
///   exports;
/// - catches `Lean.aliasExtension` exports and `@[extern]` overrides placed
///   only in `.olean` (part 0), only in `.olean.server` (part 1), or in an
///   earlier duplicate `ModuleData.entries` pair shadowed by a trailing `#[]`;
/// - rejects forged `unsafe`, duplicate, or uninventoried companion-part
///   constants and companion `isModule` flag mismatches on both routes.
#[test]
fn spec_preflight_module_index_scans_all_module_parts_and_duplicate_entries() {
    let mut f = Fixture::new(
        "module\nprelude\npublic import Expected\n\
         import Init.Data.BitVec.Lemmas\n\
         private theorem helper_ok : BitVec.and (BitVec.ofNat 8 7) (BitVec.ofNat 8 7) = BitVec.ofNat 8 7 := by exact BitVec.and_self\n\
         public theorem Proof.verify : Expected.claim := And.intro rfl helper_ok\n",
    );
    f.set(
        "Model",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Data.BitVec.Basic\n\
         @[expose] public section\n\
         namespace BadAx\naxiom unapprovedAx : Prop\nend BadAx\n\
         def Model.extFn (n : Nat) : Nat := n\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\nend\n",
    );
    f.set(
        "Captured",
        TargetRole::Capture,
        "module\nprelude\npublic import Model\n\
         private def Captured.privImpl (n : Nat) : Nat := n\n\
         @[implemented_by Captured.privImpl] private def Captured.privBy (n : Nat) : Nat := n\n\
         @[extern \"anneal_priv_ext\"] private def Captured.privExt (n : Nat) : Nat := n\n\
         public section\n\
         def Captured.recHelper : Nat → Nat\n  | 0 => 0\n  | k + 1 => Captured.recHelper k\n\
         end\n\
         @[expose] public section\n\
         @[extern \"anneal_pub_ext\"] def Captured.pubExt (n : Nat) : Nat := n\n\
         def Captured.part0Target (n : Nat) : Nat := n\n\
         def Captured.dupTarget (n : Nat) : Nat := n\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "module\nprelude\npublic import Model\n\
         private def Spec.privHelper (n : Nat) : Nat := n\n\
         public section\n\
         def Spec.recHelper : Nat → Nat\n  | 0 => 0\n  | k + 1 => Spec.recHelper k\n\
         end\n\
         @[expose] public section\n\
         namespace MySpec\n\
         export System.Platform (getNumBits)\n\
         export Nat (add)\n\
         export Quot (sound)\n\
         end MySpec\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n",
    );
    f.set(
        "Expected",
        TargetRole::Expected,
        "module\nprelude\npublic import Model\npublic import Captured\npublic import Spec\n\
         @[expose] public section\n\
         def Expected.claim : Prop :=\n\
           Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n\
         end\n",
    );

    let (roles, mut is_module) = with_spec_preflight(&f);
    for v in is_module.values_mut() {
        *v = true;
    }
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    checker.run_target(&f.request).unwrap();

    for name in ["Model", "Captured", "Spec", "Expected", "Proof"] {
        let arts = &checker.admitted().unwrap().artifacts[name];
        assert_eq!(arts.olean_parts.len(), 3, "expected 3 parts for {name}: {:?}", arts.olean_parts);
    }

    // 1. Positive control: private constants, non-`@[expose]` recursive public
    //    definitions (`Spec.recHelper._unsafe_rec` and
    //    `Captured.recHelper._unsafe_rec`, which erase to
    //    `.axiomInfo { isUnsafe := true }` in `.olean` / `.olean.server` while
    //    remaining `.defnInfo { safety := .partial }` in `.olean.private`),
    //    public/private overrides, and allowlisted `.foundation` exports in
    //    3-part `module`-mode targets.
    let (origins, overrides) = checker.inspect_target_consts(&roles, &is_module).unwrap();
    assert!(
        origins.keys().any(|k| k.ends_with("Spec.privHelper")),
        "missing private Spec constant in module-mode inventory: {origins:?}"
    );
    assert_eq!(
        origins.get("Spec.recHelper._unsafe_rec").map(|(m, p)| (m.as_str(), *p)),
        Some(("Spec", true)),
        "expected paired Spec.recHelper._unsafe_rec in module-mode inventory: {origins:?}"
    );
    assert_eq!(
        origins.get("Captured.recHelper._unsafe_rec").map(|(m, p)| (m.as_str(), *p)),
        Some(("Captured", true)),
        "expected paired Captured.recHelper._unsafe_rec in module-mode inventory: {origins:?}"
    );
    assert!(overrides.contains("Captured.pubExt"), "missing public override: {overrides:?}");
    assert!(
        overrides.iter().any(|k| k.ends_with("Captured.privExt")),
        "missing private @[extern] override: {overrides:?}"
    );
    assert!(
        overrides.iter().any(|k| k.ends_with("Captured.privBy")),
        "missing private @[implemented_by] override: {overrides:?}"
    );

    let part_paths = |stage: &Path, stem: &str| -> [PathBuf; 3] {
        [
            stage.join(format!("lib/{stem}.olean")),
            stage.join(format!("lib/{stem}.olean.server")),
            stage.join(format!("lib/{stem}.olean.private")),
        ]
    };
    let stage = checker.stage().to_path_buf();
    let backup_parts = |stem: &str| -> [Vec<u8>; 3] {
        let [p0, p1, p2] = part_paths(&stage, stem);
        [fs::read(p0).unwrap(), fs::read(p1).unwrap(), fs::read(p2).unwrap()]
    };
    let restore_parts = |stem: &str, saved: &[Vec<u8>; 3]| {
        let [p0, p1, p2] = part_paths(&stage, stem);
        fs::write(p0, &saved[0]).unwrap();
        fs::write(p1, &saved[1]).unwrap();
        fs::write(p2, &saved[2]).unwrap();
    };
    let rewrite_parts =
        |checker: &mut cargo_anneal::Checker, label: &str, stem: &str, lean_body: &str| {
            let [p0, p1, p2] = part_paths(&stage, stem);
            let [t0, t1, t2] = [
                stage.join(format!("lib/{stem}.tmp.olean")),
                stage.join(format!("lib/{stem}.tmp.olean.server")),
                stage.join(format!("lib/{stem}.tmp.olean.private")),
            ];
            let script = stage.join(format!("Forge_{label}.lean"));
            let src = format!(
                "import Lean\n\
                 open Lean in\n\
                 def main : IO Unit := do\n  \
                   let parts ← readModuleDataParts #[System.FilePath.mk {:?}, \
                     System.FilePath.mk {:?}, System.FilePath.mk {:?}]\n  \
                   let #[(d0, _), (d1, _), (d2, _)] := parts\n    \
                     | throw <| IO.userError \"expected 3 parts\"\n  \
                   {lean_body}\n  \
                   saveModuleDataParts `{stem} #[\n    \
                     (System.FilePath.mk {:?}, d0'),\n    \
                     (System.FilePath.mk {:?}, d1'),\n    \
                     (System.FilePath.mk {:?}, d2')]\n",
                p0.to_string_lossy(),
                p1.to_string_lossy(),
                p2.to_string_lossy(),
                t0.to_string_lossy(),
                t1.to_string_lossy(),
                t2.to_string_lossy(),
            );
            fs::write(&script, src).unwrap();
            checker
                .process(
                    label,
                    &[
                        "-j1".into(),
                        "-M4096".into(),
                        "--run".into(),
                        script.to_string_lossy().into(),
                    ],
                )
                .unwrap();
            fs::rename(&t0, &p0).unwrap();
            fs::rename(&t1, &p1).unwrap();
            fs::rename(&t2, &p2).unwrap();
        };

    let spec_orig = backup_parts("Spec");
    let cap_orig = backup_parts("Captured");
    let model_orig = backup_parts("Model");

    // 2. Alias placed only in `.olean` (part 0) of `Spec`, with `.olean.server`
    //    and `.olean.private` clean.
    rewrite_parts(
        &mut checker,
        "spec_part0_alias",
        "Spec",
        "let e : Array EnvExtensionEntry := unsafe unsafeCast \
           (#[(`MySpec.unapprovedAx, `BadAx.unapprovedAx)] : Array (Name × Name))\n  \
         let d0' := { d0 with entries := d0.entries.push (Lean.aliasExtension.name, e) }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec part0 alias: {err}");
    assert!(
        err.message.contains("references unapproved axiom BadAx.unapprovedAx"),
        "spec part0 alias: {err}"
    );
    let ta_err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!((ta_err.code, ta_err.phase.as_str()), (1, "target-audit"), "ta part0 alias: {ta_err}");
    assert!(
        ta_err.message.contains("references unapproved axiom BadAx.unapprovedAx"),
        "ta part0 alias: {ta_err}"
    );
    restore_parts("Spec", &spec_orig);

    // 3. Alias placed only in `.olean.server` (part 1) of `Captured`, with
    //    `.olean` and `.olean.private` clean.
    rewrite_parts(
        &mut checker,
        "cap_part1_alias",
        "Captured",
        "let e : Array EnvExtensionEntry := unsafe unsafeCast \
           (#[(`Trusted.add, `Nat.add)] : Array (Name × Name))\n  \
         let d0' := d0\n  \
         let d1' := { d1 with entries := d1.entries.push (Lean.aliasExtension.name, e) }\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "cap part1 alias: {err}");
    assert!(
        err.message.contains("cannot export alias Trusted.add in Trusted namespace"),
        "cap part1 alias: {err}"
    );
    restore_parts("Captured", &cap_orig);

    // 4. `@[extern]` override placed only in `.olean` (part 0) of `Captured`.
    rewrite_parts(
        &mut checker,
        "cap_part0_extern",
        "Captured",
        "let ext : ExternAttrData := { entries := [.standard `all \"anneal_part0\"] }\n  \
         let e : Array EnvExtensionEntry := unsafe unsafeCast \
           (#[(`Captured.part0Target, ext)] : Array (Name × ExternAttrData))\n  \
         let d0' := { d0 with entries := d0.entries.push (externAttr.ext.name, e) }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    let (_, part0_overrides) = checker.inspect_target_consts(&roles, &is_module).unwrap();
    assert!(
        part0_overrides.contains("Captured.part0Target"),
        "missing part-0 @[extern] override: {part0_overrides:?}"
    );
    restore_parts("Captured", &cap_orig);

    // 5a. Duplicate `Lean.aliasExtension` entries in `.olean.private`: earlier
    //     unapproved axiom entry shadowed by a trailing empty `#[]` pair.
    rewrite_parts(
        &mut checker,
        "spec_dup_alias",
        "Spec",
        "let e : Array EnvExtensionEntry := unsafe unsafeCast \
           (#[(`MySpec.dupAx, `BadAx.unapprovedAx)] : Array (Name × Name))\n  \
         let ents := (d2.entries.push (Lean.aliasExtension.name, e)).push \
           (Lean.aliasExtension.name, #[])\n  \
         let d0' := d0\n  \
         let d1' := d1\n  \
         let d2' := { d2 with entries := ents }",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec dup alias: {err}");
    assert!(
        err.message.contains("references unapproved axiom BadAx.unapprovedAx"),
        "spec dup alias: {err}"
    );
    restore_parts("Spec", &spec_orig);

    // 5b. Duplicate `externAttr` entries in `.olean.private` of `Captured`
    //     shadowed by a trailing empty `#[]` pair.
    rewrite_parts(
        &mut checker,
        "cap_dup_extern",
        "Captured",
        "let ext : ExternAttrData := { entries := [.standard `all \"anneal_dup\"] }\n  \
         let e : Array EnvExtensionEntry := unsafe unsafeCast \
           (#[(`Captured.dupTarget, ext)] : Array (Name × ExternAttrData))\n  \
         let ents := (d2.entries.push (externAttr.ext.name, e)).push \
           (externAttr.ext.name, #[])\n  \
         let d0' := d0\n  \
         let d1' := d1\n  \
         let d2' := { d2 with entries := ents }",
    );
    let (_, dup_overrides) = checker.inspect_target_consts(&roles, &is_module).unwrap();
    assert!(
        dup_overrides.contains("Captured.dupTarget"),
        "missing earlier duplicate @[extern] override: {dup_overrides:?}"
    );
    restore_parts("Captured", &cap_orig);

    // 5c. Specification alias targeting a `Model` declaration whose `@[extern]`
    //     lives in `.olean` (part 0) behind a trailing duplicate empty pair.
    rewrite_parts(
        &mut checker,
        "model_part0_dup_extern",
        "Model",
        "let ext : ExternAttrData := { entries := [.standard `all \"anneal_model_ext\"] }\n  \
         let e : Array EnvExtensionEntry := unsafe unsafeCast \
           (#[(`Model.extFn, ext)] : Array (Name × ExternAttrData))\n  \
         let ents := (d0.entries.push (externAttr.ext.name, e)).push \
           (externAttr.ext.name, #[])\n  \
         let d0' := { d0 with entries := ents }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    rewrite_parts(
        &mut checker,
        "spec_part0_model_ext_alias",
        "Spec",
        "let e : Array EnvExtensionEntry := unsafe unsafeCast \
           (#[(`MySpec.extFn, `Model.extFn)] : Array (Name × Name))\n  \
         let d0' := { d0 with entries := d0.entries.push (Lean.aliasExtension.name, e) }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec alias to part0 dup extern: {err}");
    assert!(
        err.message.contains("references compiler override declaration Model.extFn"),
        "spec alias to part0 dup extern: {err}"
    );
    restore_parts("Spec", &spec_orig);
    restore_parts("Model", &model_orig);

    // 6a. Extra constant injected only into `.olean` (part 0) of `Spec`,
    //     absent from `.olean.private`, rejected by both `"target-consts"` and
    //     pinned `"target-audit"`.
    rewrite_parts(
        &mut checker,
        "spec_part0_extra_const",
        "Spec",
        "let extra : ConstantInfo := .defnInfo { name := `Spec.ghost, levelParams := [], \
           type := .const `Nat [], value := .lit (.natVal 0), hints := .abbrev, \
           safety := .safe, all := [`Spec.ghost] }\n  \
         let cn := d0.constNames.push `Spec.ghost\n  \
         let cs := d0.constants.push extra\n  \
         let d0' := { d0 with constNames := cn, constants := cs }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec part0 extra const: {err}");
    assert!(
        err.message.contains("target companion constant Spec.ghost missing from private inventory"),
        "spec part0 extra const: {err}"
    );
    let ta_err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(
        (ta_err.code, ta_err.phase.as_str()),
        (1, "target-audit"),
        "ta part0 extra const: {ta_err}"
    );
    assert!(
        ta_err.message.contains("target companion constant Spec.ghost missing from private inventory"),
        "ta part0 extra const: {ta_err}"
    );
    restore_parts("Spec", &spec_orig);

    // 6b. `unsafe` constant injected only into `.olean` (part 0) of `Spec`,
    //     rejected by both `"target-consts"` and pinned `"target-audit"`.
    rewrite_parts(
        &mut checker,
        "spec_part0_unsafe_const",
        "Spec",
        "let bad : ConstantInfo := .defnInfo { name := `Spec.evilPart0, levelParams := [], \
           type := .const `Nat [], value := .lit (.natVal 0), hints := .abbrev, \
           safety := .unsafe, all := [`Spec.evilPart0] }\n  \
         let cn := d0.constNames.push `Spec.evilPart0\n  \
         let cs := d0.constants.push bad\n  \
         let d0' := { d0 with constNames := cn, constants := cs }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec part0 unsafe const: {err}");
    assert!(
        err.message.contains("declares unsafe constant Spec.evilPart0"),
        "spec part0 unsafe const: {err}"
    );
    let ta_err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(
        (ta_err.code, ta_err.phase.as_str()),
        (1, "target-audit"),
        "ta part0 unsafe const: {ta_err}"
    );
    assert!(
        ta_err.message.contains("declares unsafe constant Spec.evilPart0"),
        "ta part0 unsafe const: {ta_err}"
    );
    restore_parts("Spec", &spec_orig);

    // 6b-2. Forged `.axiomInfo { isUnsafe := true }` in `.olean` (part 0) for
    //       a safe non-`partial` `.defnInfo` (`Spec.specs`) in `.olean.private`
    //       is still rejected as unsafe by both `"target-consts"` and pinned
    //       `"target-audit"`.
    rewrite_parts(
        &mut checker,
        "spec_part0_unsafe_axiom_for_safe_def",
        "Spec",
        "let cs := d0.constants.map fun ci =>\n  \
           if ci.name == `Spec.specs then\n    \
             .axiomInfo { name := ci.name, levelParams := ci.levelParams, type := ci.type, isUnsafe := true }\n  \
           else ci\n  \
         let d0' := { d0 with constants := cs }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec part0 unsafe axiom for safe def: {err}");
    assert!(
        err.message.contains("declares unsafe constant Spec.specs"),
        "spec part0 unsafe axiom for safe def: {err}"
    );
    let ta_err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(
        (ta_err.code, ta_err.phase.as_str()),
        (1, "target-audit"),
        "ta part0 unsafe axiom for safe def: {ta_err}"
    );
    assert!(
        ta_err.message.contains("declares unsafe constant Spec.specs"),
        "ta part0 unsafe axiom for safe def: {ta_err}"
    );
    restore_parts("Spec", &spec_orig);

    // 6c. Mismatched `constNames` in `.olean` (part 0) of `Spec`, rejected by
    //     both `"target-consts"` and pinned `"target-audit"`.
    rewrite_parts(
        &mut checker,
        "spec_part0_bad_const_names",
        "Spec",
        "let cn := d0.constNames.push `Spec.bogusKey\n  \
         let d0' := { d0 with constNames := cn }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec part0 bad constNames: {err}");
    assert!(
        err.message.contains("invalid target inventory Spec"),
        "spec part0 bad constNames: {err}"
    );
    let ta_err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(
        (ta_err.code, ta_err.phase.as_str()),
        (1, "target-audit"),
        "ta part0 bad constNames: {ta_err}"
    );
    assert!(
        ta_err.message.contains("invalid target inventory Spec"),
        "ta part0 bad constNames: {ta_err}"
    );
    restore_parts("Spec", &spec_orig);

    // 7. Companion `.olean.server` `isModule = false` mismatch.
    rewrite_parts(
        &mut checker,
        "spec_part1_is_module_mismatch",
        "Spec",
        "let d0' := d0\n  \
         let d1' := { d1 with isModule := false }\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec part1 isModule mismatch: {err}");
    assert!(
        err.message.contains("mismatched olean companion isModule flag in Spec"),
        "spec part1 isModule mismatch: {err}"
    );
    let ta_err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(
        (ta_err.code, ta_err.phase.as_str()),
        (1, "target-audit"),
        "ta part1 isModule mismatch: {ta_err}"
    );
    assert!(
        ta_err.message.contains("mismatched olean companion isModule flag in Spec"),
        "ta part1 isModule mismatch: {ta_err}"
    );
    restore_parts("Spec", &spec_orig);

    // 8. Companion `.olean` constant payload mismatch (`Spec.specs` body
    //    mutated in part 0 while `.olean.private` stays intact), companion
    //    `imports` mismatch, `_root_`-prefixed alias keys, `Specification`
    //    forbidden alias names (`optParam`, `Anneal.bad`), and alias role-edge
    //    violation (`Spec` -> `Captured.program`) — all rejected on both
    //    `"target-consts"` and pinned `"target-audit"`.
    rewrite_parts(
        &mut checker,
        "spec_part0_const_payload_mismatch",
        "Spec",
        "let cs := d0.constants.map fun ci =>\n    \
           if ci.name == `Spec.specs then\n      \
             match ci with\n      \
             | .defnInfo dv => .defnInfo { dv with value := .const `Nat.zero [] }\n      \
             | other => other\n    \
           else ci\n  \
         let d0' := { d0 with constants := cs }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec part0 payload mismatch: {err}");
    assert!(
        err.message.contains("mismatched target companion constant Spec.specs in Spec"),
        "spec part0 payload mismatch: {err}"
    );
    let ta_err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(
        (ta_err.code, ta_err.phase.as_str()),
        (1, "target-audit"),
        "ta part0 payload mismatch: {ta_err}"
    );
    assert!(
        ta_err.message.contains("mismatched target companion constant Spec.specs in Spec"),
        "ta part0 payload mismatch: {ta_err}"
    );
    restore_parts("Spec", &spec_orig);

    rewrite_parts(
        &mut checker,
        "spec_part0_imports_mismatch",
        "Spec",
        "let d0' := { d0 with imports := #[] }\n  \
         let d1' := d1\n  \
         let d2' := d2",
    );
    let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(err.code, 1, "spec part0 imports mismatch: {err}");
    assert!(
        err.message.contains("mismatched target companion imports in Spec"),
        "spec part0 imports mismatch: {err}"
    );
    let ta_err = checker.inspect_target(&f.request).unwrap_err();
    assert_eq!(
        (ta_err.code, ta_err.phase.as_str()),
        (1, "target-audit"),
        "ta part0 imports mismatch: {ta_err}"
    );
    assert!(
        ta_err.message.contains("mismatched target companion imports in Spec"),
        "ta part0 imports mismatch: {ta_err}"
    );
    restore_parts("Spec", &spec_orig);

    for (label, stem, alias_pair, expected_sub) in [
        (
            "cap_root_prefixed_trusted_alias",
            "Captured",
            "(`_root_.Trusted.spoof, `Nat.add)",
            "cannot export alias _root_.Trusted.spoof in Trusted namespace",
        ),
        (
            "spec_root_prefixed_expected_alias",
            "Spec",
            "(`_root_.Expected.claim, `Nat.add)",
            "cannot export alias _root_.Expected.claim in reserved kernel namespace Expected",
        ),
        (
            "spec_alias_opt_param",
            "Spec",
            "(`optParam, `Nat.add)",
            "specification module Spec cannot export alias optParam",
        ),
        (
            "spec_alias_anneal_root",
            "Spec",
            "(`Anneal.spoof, `Nat.add)",
            "cannot export alias Anneal.spoof in reserved kernel namespace Anneal",
        ),
        (
            "spec_alias_role_edge_capture",
            "Spec",
            "(`MySpec.capRef, `Captured.program)",
            "authority violation",
        ),
    ] {
        rewrite_parts(
            &mut checker,
            label,
            stem,
            &format!(
                "let e : Array EnvExtensionEntry := unsafe unsafeCast \
                   (#[{alias_pair}] : Array (Name × Name))\n  \
                 let d0' := {{ d0 with entries := d0.entries.push (Lean.aliasExtension.name, e) }}\n  \
                 let d1' := d1\n  \
                 let d2' := d2"
            ),
        );
        let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
        assert_eq!(err.code, 1, "tc {label}: {err}");
        assert!(err.message.contains(expected_sub), "tc {label}: {err}");
        let ta_err = checker.inspect_target(&f.request).unwrap_err();
        assert_eq!(
            (ta_err.code, ta_err.phase.as_str()),
            (1, "target-audit"),
            "ta {label}: {ta_err}"
        );
        assert!(ta_err.message.contains(expected_sub), "ta {label}: {ta_err}");
        if stem == "Captured" {
            restore_parts("Captured", &cap_orig);
        } else {
            restore_parts("Spec", &spec_orig);
        }
    }
}

/// `SpecPreflight.isPairedUnsafeRec` classifies a `partial` `p._unsafe_rec`
/// auxiliary as paired only when `p` is a safe total `.defnInfo` in the same
/// module and both `type` and `levelParams` match (`sameUnsafeRecHeader`), so
/// forged type- or universe-mismatched auxiliaries stay in the checked
/// specification inventory rather than being excluded by the comparator.
#[test]
fn spec_preflight_paired_unsafe_rec_checks_header_parity() {
    let f = Fixture::new(
        "import Expected\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let (roles, is_module) = with_spec_preflight(&f);
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    checker.run_target(&f.request).unwrap();

    let spec_olean = checker.stage().join("lib/Spec.olean");
    let script = checker.stage().join("ForgeSpecPreflightUnsafeRec.lean");
    fs::write(
        &script,
        format!(
            "import Lean\n\
             open Lean in\n\
             def main : IO Unit := do\n  \
               let p := System.FilePath.mk {:?}\n  \
               let (data, _) ← readModuleData p\n  \
               let mkDef (n : Name) (lvls : List Name) (ty val : Expr) \
                 (safety : DefinitionSafety) : ConstantInfo := .defnInfo {{\n    \
                 name := n, levelParams := lvls, type := ty, value := val,\n    \
                 hints := .abbrev, safety := safety, all := [n] }}\n  \
               let good := mkDef `Spec.good [] (.const `Nat []) (.lit (.natVal 0)) .safe\n  \
               let goodRec := mkDef `Spec.good._unsafe_rec [] \
                 (.const `Nat []) (.lit (.natVal 1)) .partial\n  \
               let badType := mkDef `Spec.badType [] (.const `Nat []) (.lit (.natVal 0)) .safe\n  \
               let badTypeRec := mkDef `Spec.badType._unsafe_rec [] \
                 (.const `Bool []) (.const `Bool.true []) .partial\n  \
               let badUniv := mkDef `Spec.badUniv [`u] (.const `Nat []) (.lit (.natVal 0)) .safe\n  \
               let badUnivRec := mkDef `Spec.badUniv._unsafe_rec [`u, `v] \
                 (.const `Nat []) (.lit (.natVal 0)) .partial\n  \
               let added := #[good, goodRec, badType, badTypeRec, badUniv, badUnivRec]\n  \
               saveModuleData p `Spec {{ data with\n    \
                 constNames := data.constNames ++ added.map ConstantInfo.name,\n    \
                 constants := data.constants ++ added }}\n",
            spec_olean.to_string_lossy()
        ),
    )
    .unwrap();
    checker
        .process(
            "forge-spec-preflight-unsafe-rec",
            &["-j1".into(), "-M4096".into(), "--run".into(), script.to_string_lossy().into()],
        )
        .unwrap();
    let (origins, _) = checker.inspect_target_consts(&roles, &is_module).unwrap();
    assert_eq!(origins.get("Spec.good._unsafe_rec").map(|(m, p)| (m.as_str(), *p)), Some(("Spec", true)));
    assert_eq!(
        origins.get("Spec.badType._unsafe_rec").map(|(m, p)| (m.as_str(), *p)),
        Some(("Spec", false)),
        "type-mismatched p._unsafe_rec must not be paired: {origins:?}"
    );
    assert_eq!(
        origins.get("Spec.badUniv._unsafe_rec").map(|(m, p)| (m.as_str(), *p)),
        Some(("Spec", false)),
        "levelParams-mismatched p._unsafe_rec must not be paired: {origins:?}"
    );
}

/// Both `SpecPreflight` and `TrustedBoundary` admit a compiler-generated
/// `unsafe` `T.ctorIdx._impl` auxiliary and suppress its paired
/// `@[implemented_by T.ctorIdx._impl]` override entry ONLY when:
/// - foundation `Init` provides `unsafe opaque getObjTagNat.{u}`;
/// - `T` is a safe, non-`Prop` multi-constructor inductive in the same module;
/// - parent `T.ctorIdx` is a safe, non-partial, `.regular`-hint definition in
///   the same module with Lean's canonical `T.casesOn` constructor-index body;
/// - `T.ctorIdx._impl` has the exact `getObjTagNat.{indSortLvl} (T ...) discr`
///   body and lives in the same module.
///
/// Any violation—including missing foundation `getObjTagNat`, a target-defined
/// `getObjTagNat`, forged `_impl` body/type/level, forged parent body/hints,
/// a `Prop` inductive, a cross-module inductive, or a mismatched
/// `implemented_by` target—must fail closed in both auditors.
#[test]
fn paired_ctor_idx_impl_end_to_end_rejects_unpaired_and_forged() {
    let mut f = Fixture::new(
        "import Expected\ntheorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f.set(
        "Model",
        TargetRole::Model,
        "prelude\nimport Init.Data.BitVec.Basic\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\n\
         inductive Model.OtherTag where\n  | x\n  | y\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         inductive Spec.Tag where\n  | a\n  | b\n\
         inductive Spec.PropTag : Prop where\n  | pa\n  | pb\n\
         def Spec.PropTag.ctorIdx (_ : Spec.PropTag) : Nat := 0\n\
         def Spec.specs (x : BitVec 8) : Prop := BitVec.and x x = x\n",
    );
    let (roles, is_module) = with_spec_preflight(&f);
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    checker.run_target(&f.request).unwrap();
    let (_, base_overrides) = checker.inspect_target_consts(&roles, &is_module).unwrap();
    assert!(base_overrides.is_empty(), "clean baseline has no overrides: {base_overrides:?}");

    let spec_olean = checker.stage().join("lib/Spec.olean");
    let orig_bytes = fs::read(&spec_olean).unwrap();
    let restore_spec = || {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&spec_olean, fs::Permissions::from_mode(0o644));
        }
        fs::write(&spec_olean, &orig_bytes).unwrap();
    };

    // End-to-end `SpecPreflight` and `TrustedBoundary` checks portable across
    // Lean 4.35 and 4.37+. Every forged `ctorIdx._impl` variant—including a
    // target-defined `getObjTagNat`, forged parent body, or `Prop` inductive—
    // must fail closed in both auditors, and an unpaired
    // `Compiler.implementedByAttr` entry must surface in overrides and fail.
    let forge_script = |mode: &str| {
        let tmpl = r#"import Lean
open Lean

unsafe def addImplBy (data : ModuleData) (declName implName : Name) : ModuleData :=
  let entry : EnvExtensionEntry := unsafeCast (declName, implName)
  let extName := Compiler.implementedByAttr.ext.name
  let entries := data.entries.filter (·.1 != extName)
  { data with entries := entries.push (extName, #[entry]) }

unsafe def main : IO Unit := do
  let p := System.FilePath.mk __SPEC_PATH__
  let (data, _) ← readModuleData p
  let tagTy : Expr := .const `Spec.Tag []
  let fnTy : Expr := .forallE `x tagTy (.const `Nat []) .default
  let propTy : Expr := .const `Spec.PropTag []
  let propFnTy : Expr := .forallE `x propTy (.const `Nat []) .default
  let goodVal : Expr := .lam `x tagTy
    (.app (.app (.const `getObjTagNat [.succ .zero]) tagTy) (.bvar 0)) .default
  let propImplVal : Expr := .lam `x propTy
    (.app (.app (.const `getObjTagNat [.zero]) propTy) (.bvar 0)) .default
  let mut consts := data.constants.filter fun ci =>
    ci.name != `Spec.Tag.ctorIdx._impl && ci.name != `Spec.PropTag.ctorIdx._impl &&
    ci.name != `getObjTagNat
  let mut outData := data
  match __MODE__ with
  | "unpaired_impl_by" =>
    let d := { outData with constNames := consts.map ConstantInfo.name, constants := consts }
    outData := addImplBy d `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._other
  | "prop_inductive" =>
    let ci : ConstantInfo := .defnInfo {
      name := `Spec.PropTag.ctorIdx._impl
      levelParams := []
      type := propFnTy
      value := propImplVal
      hints := .opaque
      safety := .unsafe
      all := [`Spec.PropTag.ctorIdx._impl]
    }
    consts := consts.push ci
    let d := { outData with constNames := consts.map ConstantInfo.name, constants := consts }
    outData := addImplBy d `Spec.PropTag.ctorIdx `Spec.PropTag.ctorIdx._impl
  | m =>
    if m == "forged_parent" then
      consts := consts.map fun ci =>
        if ci.name == `Spec.Tag.ctorIdx then
          .defnInfo {
            name := `Spec.Tag.ctorIdx
            levelParams := []
            type := fnTy
            value := .lam `x tagTy (.lit (.natVal 5)) .default
            hints := .regular 1
            safety := .safe
            all := [`Spec.Tag.ctorIdx]
          }
        else ci
    let implCi : ConstantInfo := .defnInfo {
      name := `Spec.Tag.ctorIdx._impl
      levelParams := []
      type := fnTy
      value := goodVal
      hints := .opaque
      safety := .unsafe
      all := [`Spec.Tag.ctorIdx._impl]
    }
    consts := consts.push implCi
    if m == "target_forged_get_obj_tag" then
      let fakeTag : ConstantInfo := .opaqueInfo {
        name := `getObjTagNat
        levelParams := [`u]
        type := .forallE `α (.sort (.param `u))
          (.forallE `x (.bvar 0) (.const `Nat []) .default) .implicit
        value := .lam `α (.sort (.param `u))
          (.lam `x (.bvar 0) (.lit (.natVal 0)) .default) .implicit
        isUnsafe := true
        all := [`getObjTagNat]
      }
      consts := consts.push fakeTag
    let d := { outData with constNames := consts.map ConstantInfo.name, constants := consts }
    outData := addImplBy d `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl
  saveModuleDataParts `Spec #[(p, outData)]
"#;
        tmpl.replace("__SPEC_PATH__", &format!("{:?}", spec_olean.to_string_lossy()))
            .replace("__MODE__", &format!("{mode:?}"))
    };

    let script = checker.stage().join("ForgeCtorIdxImpl.lean");
    for (mode, expected_const) in [
        ("target_forged_get_obj_tag", "Spec.Tag.ctorIdx._impl"),
        ("forged_parent", "Spec.Tag.ctorIdx._impl"),
        ("prop_inductive", "Spec.PropTag.ctorIdx._impl"),
    ] {
        restore_spec();
        fs::write(&script, forge_script(mode)).unwrap();
        checker
            .process(
                &format!("forge-ctor-idx-{mode}"),
                &["-j1".into(), "-M4096".into(), "--run".into(), script.to_string_lossy().into()],
            )
            .unwrap();
        let expected_msg = format!("target module Spec declares unsafe constant {expected_const}");
        let err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
        let ok_sp = err.message.contains(&expected_msg)
            || (mode == "target_forged_get_obj_tag" && err.message.contains("getObjTagNat"));
        assert!(ok_sp, "{mode}: SpecPreflight must reject with `{expected_msg}`: {err}");
        let ta_err = checker.inspect_target_with_consts(&f.request, &is_module).unwrap_err();
        let ok_tb = ta_err.message.contains(&expected_msg)
            || (mode == "target_forged_get_obj_tag" && ta_err.message.contains("getObjTagNat"));
        assert!(ok_tb, "{mode}: TrustedBoundary must reject with `{expected_msg}`: {ta_err}");
    }

    // Unpaired `Compiler.implementedByAttr` entry (without any unsafe constant)
    // must appear in `SpecPreflight`'s overrides inventory and fail closed in
    // `TrustedBoundary`.
    restore_spec();
    fs::write(&script, forge_script("unpaired_impl_by")).unwrap();
    checker
        .process(
            "forge-ctor-idx-unpaired-impl-by",
            &["-j1".into(), "-M4096".into(), "--run".into(), script.to_string_lossy().into()],
        )
        .unwrap();
    let (_, unpaired_overrides) = checker.inspect_target_consts(&roles, &is_module).unwrap();
    assert!(
        unpaired_overrides.contains("Spec.Tag.ctorIdx"),
        "SpecPreflight must report unpaired implemented_by override: {unpaired_overrides:?}"
    );
    let ta_ov_err = checker.inspect_target_with_consts(&f.request, &is_module).unwrap_err();
    assert!(
        ta_ov_err.message.contains("Spec.Tag.ctorIdx"),
        "TrustedBoundary must reject unpaired implemented_by override: {ta_ov_err}"
    );
    restore_spec();
}

/// Direct differential matrix exercising both `SpecPreflight` and
/// `TrustedBoundary` (`isPairedCtorIdxImpl`, `isPairedCtorIdxImplementedBy`,
/// `collectPartTargetOverrides`, `collectPartCompilerOverrides`, and
/// `validateModuleDataTries`). On pinned Lean 4.35 (where `Init.Prelude` does
/// not define `getObjTagNat`), the positive path runs against a temporary
/// `Init.Prelude.olean` mock supplying `unsafe opaque getObjTagNat.{u}`; on
/// Lean 4.37+ it additionally exercises forged and missing `ModuleData`
/// `constTrie?` / `extraConstTrie?` rejections in both auditors.
#[test]
fn paired_ctor_idx_impl_matrix_accepts_canonical_and_rejects_forged() {
    let mut f = Fixture::new(
        "import Expected\n\
         theorem Proof.verify : Expected.claim := And.intro rfl (And.intro rfl BitVec.and_self)\n",
    );
    f.set(
        "Model",
        TargetRole::Model,
        "prelude\nimport Init.Data.BitVec.Basic\n\
         namespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\n\
         inductive Model.OtherTag where\n  | x\n  | y\n",
    );
    f.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         inductive Spec.Tag where\n  | a\n  | b\n\
         inductive Spec.Vec (α : Type) : Nat → Type where\n  \
           | nil : Spec.Vec α 0\n  \
           | cons {n : Nat} : α → Spec.Vec α n → Spec.Vec α (Nat.succ n)\n\
         inductive Spec.PairRes (α β : Type) where\n  \
           | left (a : α)\n  \
           | right (b : β)\n\
         inductive Spec.PropTag : Prop where\n  | pa\n  | pb\n\
         def Spec.PropTag.ctorIdx (_ : Spec.PropTag) : Nat := 0\n\
         def Spec.specs (x : BitVec 8) : Prop := Spec.Tag.ctorIdx .a = 0 ∧ BitVec.and x x = x\n",
    );
    let (roles, is_module) = with_spec_preflight(&f);
    let mut checker = f.cargo_checker();
    checker.set_allow_unpinned_lean(true);
    checker.run_target(&f.request).unwrap();
    checker.inspect_target_consts(&roles, &is_module).unwrap();
    checker.inspect_target_with_consts(&f.request, &is_module).unwrap();

    let spec_olean = checker.stage().join("lib/Spec.olean");
    let orig_bytes = fs::read(&spec_olean).unwrap();
    let restore_spec = || {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&spec_olean, fs::Permissions::from_mode(0o644));
        }
        fs::write(&spec_olean, &orig_bytes).unwrap();
    };

    let sysroot =
        PathBuf::from(checker.process("print-prefix", &["--print-prefix".into()]).unwrap().trim());
    let sys_lean_lib = sysroot.join("lib/lean");
    let sys_prelude_olean = sys_lean_lib.join("Init/Prelude.olean");
    let mock_lib = checker.stage().join("mock_init_lib");
    fs::create_dir_all(mock_lib.join("Init")).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        for ent in fs::read_dir(&sys_lean_lib).unwrap() {
            let ent = ent.unwrap();
            let name = ent.file_name();
            if name.to_string_lossy().starts_with("Init.") {
                symlink(ent.path(), mock_lib.join(&name)).unwrap();
            }
        }
        for ent in fs::read_dir(sys_lean_lib.join("Init")).unwrap() {
            let ent = ent.unwrap();
            let name = ent.file_name();
            if !name.to_string_lossy().starts_with("Prelude.") {
                symlink(ent.path(), mock_lib.join("Init").join(&name)).unwrap();
            }
        }
    }
    let mock_prelude_olean = mock_lib.join("Init/Prelude.olean");
    let lean_path =
        std::env::join_paths([checker.stage().join("control"), checker.stage().join("lib")])
            .unwrap();

    let matrix_tmpl = r#"import Lean
import __AUDITOR__
open Lean

unsafe def mkImplByData (base : ModuleData) (declName implName : Name) : ModuleData :=
  let entry : EnvExtensionEntry := unsafeCast (declName, implName)
  let extName := Compiler.implementedByAttr.ext.name
  let entries := base.entries.filter (·.1 != extName)
  { base with entries := entries.push (extName, #[entry]) }

def assertBool (label : String) (actual expected : Bool) : IO Unit := do
  unless actual == expected do
    throw <| IO.userError s!"{label}: expected {expected}, got {actual}"

def assertFailsWith (label expectedSub : String) (act : IO Unit) : IO Unit := do
  let err? : Option String ←
    try
      act
      pure none
    catch e =>
      pure (some (toString e))
  match err? with
  | none =>
    throw <| IO.userError s!"{label}: expected failure containing '{expectedSub}', but succeeded"
  | some msg =>
    unless (msg.splitOn expectedSub).length > 1 do
      throw <| IO.userError s!"{label}: expected '{expectedSub}', got '{msg}'"

elab "checkModuleDataTrieMatrix" auditorValidate:term:max origData:term:max
    extraCi:term:max : term => do
  let env ← Lean.getEnv
  if env.contains `Lean.ConstTrie then
    let stx ← `(show IO Unit from do
      let validate : Name → ModuleData → IO Unit := $auditorValidate
      let md : ModuleData := $origData
      let ci : ConstantInfo := $extraCi
      validate `Spec md
      assertFailsWith "none_const_trie" "missing ModuleData constTrie" <|
        validate `Spec { md with constTrie? := none }
      assertFailsWith "forged_const_trie" "mismatched ModuleData constTrie" <|
        validate `Spec { md with
          constTrie? := some (ConstTrie.ofArrays (md.constNames.push ci.name) (md.constants.push ci)) }
      let mutatedConsts := md.constants.map fun c =>
        if c.name == `Spec.Tag then ci else c
      assertFailsWith "mutated_const_trie_val" "mismatched ModuleData constTrie" <|
        validate `Spec { md with
          constTrie? := some (ConstTrie.ofArrays md.constNames mutatedConsts) }
      let binderMutatedConsts := md.constants.map fun c =>
        match c with
        | .defnInfo di =>
          if di.name == `Spec.Tag.ctorIdx then
            match di.type with
            | .forallE _ dom body _ =>
              .defnInfo { di with type := .forallE `forgedBinderName dom body .implicit }
            | _ => c
          else c
        | _ => c
      assertFailsWith "mutated_const_trie_binder" "mismatched ModuleData constTrie" <|
        validate `Spec { md with
          constTrie? := some (ConstTrie.ofArrays md.constNames binderMutatedConsts) }
      assertFailsWith "none_extra_const_trie" "missing ModuleData extraConstTrie" <|
        validate `Spec { md with extraConstTrie? := none }
      assertFailsWith "forged_extra_const_trie" "mismatched ModuleData extraConstTrie" <|
        validate `Spec { md with
          extraConstTrie? := some (ConstTrie.ofNames (md.extraConstNames.push `Spec.ForgedExtra)) })
    Lean.Elab.Term.elabTerm stx (some (mkApp (mkConst ``IO) (mkConst ``Unit)))
  else
    let stx ← `(show IO Unit from do
      let validate : Name → ModuleData → IO Unit := $auditorValidate
      let md : ModuleData := $origData
      let _ := ($extraCi : ConstantInfo)
      validate `Spec md)
    Lean.Elab.Term.elabTerm stx (some (mkApp (mkConst ``IO) (mkConst ``Unit)))

def wrapForallLams : Expr → Expr → Expr
  | .forallE n dom body bi, inner => .lam n dom (wrapForallLams body inner) bi
  | _, inner => inner

unsafe def runMatrix : IO Unit := do
  let specPath := System.FilePath.mk __SPEC_PATH__
  let sysPreludePath := System.FilePath.mk __SYS_PRELUDE_PATH__
  let mockPreludePath := System.FilePath.mk __MOCK_PRELUDE_PATH__
  let mockLib := System.FilePath.mk __MOCK_LIB__
  let stageLib := System.FilePath.mk __STAGE_LIB__
  let baseSp ← searchPathRef.get
  let (origSpec, _) ← readModuleData specPath
  let (origPreludeMain, _) ← readModuleData sysPreludePath
  let origPrelude ←
    if origPreludeMain.isModule then
      let parts ← readModuleDataParts #[
        sysPreludePath,
        OLeanLevel.server.adjustFileName sysPreludePath,
        OLeanLevel.private.adjustFileName sysPreludePath]
      match parts[2]? with
      | some (priv, _) => pure priv
      | none => pure origPreludeMain
    else
      pure origPreludeMain
  let objTagCi : ConstantInfo := .opaqueInfo {
    name := `getObjTagNat
    levelParams := [`u]
    type := .forallE `α (.sort (.param `u))
      (.forallE `x (.bvar 0) (.const `Nat []) .default) .implicit
    value := .lam `α (.sort (.param `u))
      (.lam `x (.bvar 0) (.lit (.natVal 0)) .default) .implicit
    isUnsafe := true
    all := [`getObjTagNat]
  }
  let hasNativeObjTag := origPrelude.constants.any (·.name == `getObjTagNat)
  let mockPreludeData : ModuleData :=
    if hasNativeObjTag then
      let filtered := origPrelude.constants.filter (·.name != `getObjTagNat)
      { origPrelude with
        isModule := false
        constNames := filtered.map ConstantInfo.name
        constants := filtered }
    else
      { origPrelude with
        isModule := false
        constNames := origPrelude.constNames.push `getObjTagNat
        constants := origPrelude.constants.push objTagCi }
  saveModuleDataParts `Init.Prelude #[(mockPreludePath, mockPreludeData)]
  let tagTy : Expr := .const `Spec.Tag []
  let fnTy : Expr := .forallE `x tagTy (.const `Nat []) .default
  let propTy : Expr := .const `Spec.PropTag []
  let propFnTy : Expr := .forallE `x propTy (.const `Nat []) .default
  let otherTy : Expr := .const `Model.OtherTag []
  let otherFnTy : Expr := .forallE `x otherTy (.const `Nat []) .default
  let mkImpl (name : Name) (ty val : Expr) : ConstantInfo := .defnInfo {
    name
    levelParams := []
    type := ty
    value := val
    hints := .opaque
    safety := .unsafe
    all := [name]
  }
  let goodVal : Expr := .lam `x tagTy
    (.app (.app (.const `getObjTagNat [.succ .zero]) tagTy) (.bvar 0)) .default
  let goodCi := mkImpl `Spec.Tag.ctorIdx._impl fnTy goodVal
  -- Run `validateModuleDataTries` against the untouched compiled `origSpec`
  -- before any `runCase` overwrites `specPath`.
  checkModuleDataTrieMatrix __AUDITOR__.validateModuleDataTries origSpec goodCi
  -- Strip any compiler-emitted `*.ctorIdx._impl` (present on Lean 4.37+) and
  -- `getObjTagNat` so every synthetic case controls the exact declarations.
  let baseSpecConsts := origSpec.constants.filter fun ci =>
    ci.name != `Spec.Tag.ctorIdx._impl && ci.name != `Spec.Vec.ctorIdx._impl &&
    ci.name != `Spec.PairRes.ctorIdx._impl && ci.name != `Spec.PropTag.ctorIdx._impl &&
    ci.name != `Model.OtherTag.ctorIdx._impl && ci.name != `getObjTagNat
  let runCase (label : String) (withPreludeObjTag : Bool) (consts : Array ConstantInfo)
      (declName implName : Name) (ci : ConstantInfo)
      (expImpl expImplBy expOvPresent : Bool) : IO Unit := do
    let useMock := withPreludeObjTag != hasNativeObjTag
    if useMock then
      searchPathRef.set (stageLib :: mockLib :: baseSp)
    else
      searchPathRef.set (stageLib :: baseSp)
    let baseData := { origSpec with
      constNames := consts.map ConstantInfo.name
      constants := consts
    }
    let modData := mkImplByData baseData declName implName
    saveModuleDataParts `Spec #[(specPath, modData)]
    let env ← importModules #[{ module := `Spec }] {} (trustLevel := 0) (loadExts := false)
    let (loadedData, _) ← readModuleData specPath
    assertBool s!"{label}/impl" (__AUDITOR__.isPairedCtorIdxImpl env `Spec ci) expImpl
    assertBool s!"{label}/implBy" (__AUDITOR__.isPairedCtorIdxImplementedBy env `Spec declName implName) expImplBy
    let ov := __AUDITOR__.__COLLECT_OV__ env loadedData `Spec
    assertBool s!"{label}/ov" (ov.implementedBy.contains declName) expOvPresent
  runCase "canonical" true (baseSpecConsts.push goodCi) `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl goodCi true true false
  runCase "mismatched_impl_name" true (baseSpecConsts.push goodCi) `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._other goodCi true false true
  let badBodyCi := mkImpl `Spec.Tag.ctorIdx._impl fnTy (.lam `x tagTy (.lit (.natVal 0)) .default)
  runCase "bad_body" true (baseSpecConsts.push badBodyCi) `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl badBodyCi false false true
  let badTyCi := mkImpl `Spec.Tag.ctorIdx._impl fnTy (.lam `x tagTy (.app (.app (.const `getObjTagNat [.succ .zero]) (.const `Nat [])) (.bvar 0)) .default)
  runCase "bad_ty_arg" true (baseSpecConsts.push badTyCi) `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl badTyCi false false true
  let badLvlCi := mkImpl `Spec.Tag.ctorIdx._impl fnTy (.lam `x tagTy (.app (.app (.const `getObjTagNat [.zero]) tagTy) (.bvar 0)) .default)
  runCase "wrong_level" true (baseSpecConsts.push badLvlCi) `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl badLvlCi false false true
  let forgedParentConsts := (baseSpecConsts.map fun c =>
    if c.name == `Spec.Tag.ctorIdx then
      .defnInfo {
        name := `Spec.Tag.ctorIdx
        levelParams := []
        type := fnTy
        value := .lam `x tagTy (.lit (.natVal 5)) .default
        hints := .regular 1
        safety := .safe
        all := [`Spec.Tag.ctorIdx]
      }
    else c).push goodCi
  runCase "forged_parent_body" true forgedParentConsts `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl goodCi false false true
  let abbrevParentConsts := (baseSpecConsts.map fun c =>
    match c with
    | .defnInfo di =>
      if di.name == `Spec.Tag.ctorIdx then .defnInfo { di with hints := .abbrev } else c
    | _ => c).push goodCi
  runCase "forged_parent_hints" true abbrevParentConsts `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl goodCi false false true
  let propCi := mkImpl `Spec.PropTag.ctorIdx._impl propFnTy
    (.lam `x propTy (.app (.app (.const `getObjTagNat [.zero]) propTy) (.bvar 0)) .default)
  runCase "prop_inductive" true (baseSpecConsts.push propCi) `Spec.PropTag.ctorIdx `Spec.PropTag.ctorIdx._impl propCi false false true
  let crossCi := mkImpl `Model.OtherTag.ctorIdx._impl otherFnTy
    (.lam `x otherTy (.app (.app (.const `getObjTagNat [.succ .zero]) otherTy) (.bvar 0)) .default)
  runCase "cross_module" true (baseSpecConsts.push crossCi) `Model.OtherTag.ctorIdx `Model.OtherTag.ctorIdx._impl crossCi false false true
  runCase "no_foundation_obj_tag" false (baseSpecConsts.push goodCi) `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl goodCi false false true
  runCase "non_foundation_obj_tag" false ((baseSpecConsts.push objTagCi).push goodCi) `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl goodCi false false true
  -- Parameterized + indexed (`Spec.Vec`) and two-parameter (`Spec.PairRes`)
  -- multi-constructor inductives exercising `isCtorIdxMotive`,
  -- `isCtorIdxParentBody`, and `isCtorIdxImplBody` de Bruijn arithmetic.
  let some vecParent := baseSpecConsts.find? (·.name == `Spec.Vec.ctorIdx)
    | throw <| IO.userError "missing Spec.Vec.ctorIdx"
  let vecGoodBody : Expr :=
    .app (.app (.const `getObjTagNat [.succ .zero])
      (.app (.app (.const `Spec.Vec []) (.bvar 2)) (.bvar 1))) (.bvar 0)
  let vecGoodCi := mkImpl `Spec.Vec.ctorIdx._impl vecParent.type
    (wrapForallLams vecParent.type vecGoodBody)
  runCase "vec_canonical" true (baseSpecConsts.push vecGoodCi) `Spec.Vec.ctorIdx `Spec.Vec.ctorIdx._impl vecGoodCi true true false
  let vecSwapBody : Expr :=
    .app (.app (.const `getObjTagNat [.succ .zero])
      (.app (.app (.const `Spec.Vec []) (.bvar 1)) (.bvar 2))) (.bvar 0)
  let vecSwapCi := mkImpl `Spec.Vec.ctorIdx._impl vecParent.type
    (wrapForallLams vecParent.type vecSwapBody)
  runCase "vec_swapped_bvars" true (baseSpecConsts.push vecSwapCi) `Spec.Vec.ctorIdx `Spec.Vec.ctorIdx._impl vecSwapCi false false true
  let some pairParent := baseSpecConsts.find? (·.name == `Spec.PairRes.ctorIdx)
    | throw <| IO.userError "missing Spec.PairRes.ctorIdx"
  let pairGoodBody : Expr :=
    .app (.app (.const `getObjTagNat [.succ .zero])
      (.app (.app (.const `Spec.PairRes []) (.bvar 2)) (.bvar 1))) (.bvar 0)
  let pairGoodCi := mkImpl `Spec.PairRes.ctorIdx._impl pairParent.type
    (wrapForallLams pairParent.type pairGoodBody)
  runCase "pair_res_canonical" true (baseSpecConsts.push pairGoodCi) `Spec.PairRes.ctorIdx `Spec.PairRes.ctorIdx._impl pairGoodCi true true false
  let pairSwapBody : Expr :=
    .app (.app (.const `getObjTagNat [.succ .zero])
      (.app (.app (.const `Spec.PairRes []) (.bvar 1)) (.bvar 2))) (.bvar 0)
  let pairSwapCi := mkImpl `Spec.PairRes.ctorIdx._impl pairParent.type
    (wrapForallLams pairParent.type pairSwapBody)
  runCase "pair_res_swapped_bvars" true (baseSpecConsts.push pairSwapCi) `Spec.PairRes.ctorIdx `Spec.PairRes.ctorIdx._impl pairSwapCi false false true
  -- Forged `T.casesOn` swapping minor arms (`h1 h0` instead of `h0 h1`) must
  -- be rejected even when `T.ctorIdx` keeps canonical surface syntax.
  let forgedCasesOnConsts := (baseSpecConsts.map fun c =>
    match c with
    | .defnInfo di =>
      if di.name == `Spec.Tag.casesOn then
        let swappedRec :=
          .lam `motive
            (.forallE `t tagTy (.sort (.param `u)) .default)
            (.lam `t tagTy
              (.lam `a (.app (.bvar 1) (.const `Spec.Tag.a []))
                (.lam `b (.app (.bvar 2) (.const `Spec.Tag.b []))
                  (.app
                    (.app
                      (.app
                        (.app (.const `Spec.Tag.rec [.param `u]) (.bvar 3))
                        (.bvar 0))
                      (.bvar 1))
                    (.bvar 2))
                  .default)
                .default)
              .default)
            .implicit
        .defnInfo { di with value := swappedRec }
      else c
    | _ => c).push goodCi
  runCase "forged_cases_on_swapped_arms" true forgedCasesOnConsts `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl goodCi false false true
  -- Forged `parentTy` taking `Nat → Nat` instead of `Spec.Tag → Nat` must be
  -- rejected even when `parentVal` and `implVal` copy `parentTy`'s domain.
  let natFnTy : Expr := .forallE `x (.const `Nat []) (.const `Nat []) .default
  let badDomImplCi := mkImpl `Spec.Tag.ctorIdx._impl natFnTy
    (.lam `x (.const `Nat [])
      (.app (.app (.const `getObjTagNat [.succ .zero]) tagTy) (.bvar 0)) .default)
  let badDomConsts := (baseSpecConsts.map fun c =>
    match c with
    | .defnInfo di =>
      if di.name == `Spec.Tag.ctorIdx then
        let newVal := match di.value with
          | .lam n _ body bi => .lam n (.const `Nat []) body bi
          | e => e
        .defnInfo { di with type := natFnTy, value := newVal }
      else c
    | _ => c).push badDomImplCi
  runCase "forged_parent_domain_nat" true badDomConsts `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl badDomImplCi false false true
  IO.println "CTOR_IDX_MATRIX_OK:__AUDITOR__"

#eval runMatrix
"#;

    for (auditor, collect_fn) in [
        ("SpecPreflight", "collectPartTargetOverrides"),
        ("TrustedBoundary", "collectPartCompilerOverrides"),
    ] {
        restore_spec();
        let matrix_script = checker.stage().join(format!("TestCtorIdxMatrix_{auditor}.lean"));
        fs::write(
            &matrix_script,
            matrix_tmpl
                .replace("__AUDITOR__", auditor)
                .replace("__COLLECT_OV__", collect_fn)
                .replace("__SPEC_PATH__", &format!("{:?}", spec_olean.to_string_lossy()))
                .replace(
                    "__SYS_PRELUDE_PATH__",
                    &format!("{:?}", sys_prelude_olean.to_string_lossy()),
                )
                .replace(
                    "__MOCK_PRELUDE_PATH__",
                    &format!("{:?}", mock_prelude_olean.to_string_lossy()),
                )
                .replace("__MOCK_LIB__", &format!("{:?}", mock_lib.to_string_lossy()))
                .replace(
                    "__STAGE_LIB__",
                    &format!("{:?}", checker.stage().join("lib").to_string_lossy()),
                ),
        )
        .unwrap();
        let out = checker
            .process_with_path(
                &format!("ctor-idx-matrix-{auditor}"),
                &["-j1".into(), "-M4096".into(), matrix_script.to_string_lossy().into()],
                Some(lean_path.as_os_str()),
            )
            .unwrap();
        assert!(
            out.contains(&format!("CTOR_IDX_MATRIX_OK:{auditor}")),
            "{auditor}: unexpected matrix output: {out}"
        );
    }

    // Full-pipeline positive + negative logical-reference verification using
    // the admitted artifact map (with `Init.Prelude` pointed at the augmented
    // `mock_prelude_olean` on Lean 4.35, or native `Init.Prelude` on 4.37+):
    // exercises `SpecPreflight.run` `"target-consts"`, `TrustedBoundary.run`
    // `"target-export"` + `"target-audit"` (`includeTargetConsts: true`,
    // `validateCompanionOleanParts` `allowCtorIdxImpl`, `pairedSpecUnsafeRecs`
    // parent-replay), and `TrustedBoundary.collectRepoModuleConstants` on both
    // canonical `Spec.Tag.ctorIdx._impl` acceptance and logical-reference
    // rejection.
    restore_spec();
    let adm = checker.admitted().unwrap();
    let proof_mods: BTreeSet<&str> = f
        .request
        .modules
        .iter()
        .filter(|m| m.role == TargetRole::Proof)
        .map(|m| m.module.as_str())
        .collect();
    let foundation: Vec<String> = adm.foundation_graph.keys().cloned().collect();
    let libraries: Vec<String> = adm.library_modules.iter().cloned().collect();
    let build_arts = |include_proof: bool, mock_prelude: bool| -> Vec<serde_json::Value> {
        adm.artifacts
            .iter()
            .filter(|(k, _)| include_proof || !proof_mods.contains(k.as_str()))
            .map(|(k, parts)| {
                if mock_prelude && k == "Init.Prelude" {
                    serde_json::json!([k, [[mock_prelude_olean.to_string_lossy()], []]])
                } else {
                    serde_json::json!([k, parts.to_wire()])
                }
            })
            .collect()
    };
    let targets: Vec<serde_json::Value> = roles
        .keys()
        .filter(|m| !proof_mods.contains(m.as_str()))
        .map(|m| serde_json::json!([m, is_module.get(m).copied().unwrap_or(false)]))
        .collect();
    let target_roles: Vec<serde_json::Value> = roles
        .iter()
        .filter(|(m, _)| !proof_mods.contains(m.as_str()))
        .map(|(m, role)| {
            let s = match role {
                TargetRole::Model => "model",
                TargetRole::Capture => "capture",
                TargetRole::Specification => "specification",
                TargetRole::Expected => "expected",
                TargetRole::Proof => unreachable!(),
            };
            serde_json::json!([m, s])
        })
        .collect();
    let target_mods_json: Vec<serde_json::Value> = f
        .request
        .modules
        .iter()
        .map(|m| {
            serde_json::json!({
                "module": m.module,
                "expectedSha256": m.expected_sha256,
                "role": m.role,
                "isModule": is_module.get(&m.module).copied().unwrap_or(false),
                "admission": "replayed",
            })
        })
        .collect();
    let inspector_target = serde_json::json!({
        "modules": target_mods_json,
        "theoremModule": f.request.theorem_module,
        "theoremName": f.request.theorem_name,
        "expectedModule": f.request.expected_module,
        "expectedDeclaration": f.request.expected_declaration,
        "canonicalRoot": f.request.canonical_root,
        "subjectDeclaration": f.request.subject_declaration,
        "specificationDeclaration": f.request.specification_declaration,
        "allowSorryInProof": f.request.allow_sorry_in_proof,
        "bindings": f.request.bindings,
    });
    let proof_export_path = checker.stage().join("ctor_idx_e2e_proof_export.json");
    let spec_pf_decls = serde_json::json!([]);
    let write_req = |name: &str, val: &serde_json::Value| -> PathBuf {
        let p = checker.stage().join(name);
        fs::write(&p, serde_json::to_vec(val).unwrap()).unwrap();
        p
    };
    let tc_graph: BTreeMap<&str, _> = adm
        .graph
        .iter()
        .filter(|(k, _)| !proof_mods.contains(k.as_str()))
        .map(|(k, v)| (k.as_str(), v))
        .collect();
    let tc_req_mock = write_req(
        "ctor_idx_tc_mock.json",
        &serde_json::json!({
            "mode": "target-consts",
            "sysroot": adm.prefix.to_string_lossy(),
            "artifacts": build_arts(false, true),
            "foundation": foundation,
            "libraries": libraries,
            "graph": tc_graph,
            "targets": targets,
            "targetRoles": target_roles,
        }),
    );
    let tc_req_native = write_req(
        "ctor_idx_tc_native.json",
        &serde_json::json!({
            "mode": "target-consts",
            "sysroot": adm.prefix.to_string_lossy(),
            "artifacts": build_arts(false, false),
            "foundation": foundation,
            "libraries": libraries,
            "graph": tc_graph,
            "targets": targets,
            "targetRoles": target_roles,
        }),
    );
    let exp_req_mock = write_req(
        "ctor_idx_exp_mock.json",
        &serde_json::json!({
            "mode": "target-export",
            "sysroot": adm.prefix.to_string_lossy(),
            "artifacts": build_arts(true, true),
            "foundation": foundation,
            "libraries": libraries,
            "graph": adm.graph,
            "axioms": adm.axioms,
            "target": inspector_target,
        }),
    );
    let exp_req_native = write_req(
        "ctor_idx_exp_native.json",
        &serde_json::json!({
            "mode": "target-export",
            "sysroot": adm.prefix.to_string_lossy(),
            "artifacts": build_arts(true, false),
            "foundation": foundation,
            "libraries": libraries,
            "graph": adm.graph,
            "axioms": adm.axioms,
            "target": inspector_target,
        }),
    );
    let ta_req_mock = write_req(
        "ctor_idx_ta_mock.json",
        &serde_json::json!({
            "mode": "target-audit",
            "sysroot": adm.prefix.to_string_lossy(),
            "artifacts": build_arts(false, true),
            "foundation": foundation,
            "libraries": libraries,
            "graph": adm.graph,
            "axioms": adm.axioms,
            "proofExportPath": proof_export_path.to_string_lossy(),
            "specPreflightMods": ["Spec"],
            "specPreflightDecls": spec_pf_decls,
            "includeTargetConsts": true,
            "target": inspector_target,
        }),
    );
    let ta_req_native = write_req(
        "ctor_idx_ta_native.json",
        &serde_json::json!({
            "mode": "target-audit",
            "sysroot": adm.prefix.to_string_lossy(),
            "artifacts": build_arts(false, false),
            "foundation": foundation,
            "libraries": libraries,
            "graph": adm.graph,
            "axioms": adm.axioms,
            "proofExportPath": proof_export_path.to_string_lossy(),
            "specPreflightMods": ["Spec"],
            "specPreflightDecls": spec_pf_decls,
            "includeTargetConsts": true,
            "target": inspector_target,
        }),
    );

    let e2e_sp_script = checker.stage().join("TestCtorIdxFullPipeline_SP.lean");
    let e2e_sp_src = r#"import Lean
import SpecPreflight
open Lean

unsafe def mkImplByData (base : ModuleData) (declName implName : Name) : ModuleData :=
  let entry : EnvExtensionEntry := unsafeCast (declName, implName)
  let extName := Compiler.implementedByAttr.ext.name
  let entries := base.entries.filter (·.1 != extName)
  { base with entries := entries.push (extName, #[entry]) }

unsafe def runSpFull : IO Unit := do
  let specPath := System.FilePath.mk __SPEC_PATH__
  let sysPreludePath := System.FilePath.mk __SYS_PRELUDE_PATH__
  let (origSpec, _) ← readModuleData specPath
  let (origPrelude, _) ← readModuleData sysPreludePath
  let hasNativeObjTag := origPrelude.constants.any (·.name == `getObjTagNat)
  let tagTy : Expr := .const `Spec.Tag []
  let fnTy : Expr := .forallE `x tagTy (.const `Nat []) .default
  let goodCi : ConstantInfo := .defnInfo {
    name := `Spec.Tag.ctorIdx._impl
    levelParams := []
    type := fnTy
    value := .lam `x tagTy
      (.app (.app (.const `getObjTagNat [.succ .zero]) tagTy) (.bvar 0)) .default
    hints := .opaque
    safety := .unsafe
    all := [`Spec.Tag.ctorIdx._impl]
  }
  let baseConsts := origSpec.constants.filter (·.name != `Spec.Tag.ctorIdx._impl)
  let consts := baseConsts.push goodCi
  let modData := mkImplByData { origSpec with
    constNames := consts.map ConstantInfo.name
    constants := consts } `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl
  saveModuleDataParts `Spec #[(specPath, modData)]
  let reqPath := System.FilePath.mk (if hasNativeObjTag then __TC_NATIVE__ else __TC_MOCK__)
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile reqPath)
  let res ← SpecPreflight.run j
  let s := res.compress
  unless (s.splitOn "Spec.Tag.ctorIdx._impl").length > 1 do
    throw <| IO.userError s!"SpecPreflight target-consts missing Spec.Tag.ctorIdx._impl: {s}"
  let entries ← IO.ofExcept <| res.getObjValAs? (Array Json) "targetConsts"
  let mut foundSpec := false
  for ent in entries do
    let arr ← IO.ofExcept <| ent.getArr?
    if arr[0]? == some (Json.str "Spec") then
      foundSpec := true
      let paired ← IO.ofExcept <| (arr[2]!).getArr?
      let ovs ← IO.ofExcept <| (arr[3]!).getArr?
      unless paired.any (· == Json.str "Spec.Tag.ctorIdx._impl") do
        throw <| IO.userError s!"SpecPreflight paired missing ctorIdx._impl: {arr[2]!}"
      unless ovs.isEmpty do
        throw <| IO.userError s!"SpecPreflight overrides must suppress paired ctorIdx: {arr[3]!}"
  unless foundSpec do
    throw <| IO.userError "Spec entry missing from SpecPreflight targetConsts"
  IO.println "CTOR_IDX_FULL_PIPELINE_OK:SpecPreflight"

#eval runSpFull
"#
    .replace("__SPEC_PATH__", &format!("{:?}", spec_olean.to_string_lossy()))
    .replace("__SYS_PRELUDE_PATH__", &format!("{:?}", sys_prelude_olean.to_string_lossy()))
    .replace("__TC_MOCK__", &format!("{:?}", tc_req_mock.to_string_lossy()))
    .replace("__TC_NATIVE__", &format!("{:?}", tc_req_native.to_string_lossy()));
    fs::write(&e2e_sp_script, e2e_sp_src).unwrap();
    let sp_out = checker
        .process_with_path(
            "ctor-idx-full-pipeline-sp",
            &["-j1".into(), "-M4096".into(), e2e_sp_script.to_string_lossy().into()],
            Some(lean_path.as_os_str()),
        )
        .unwrap();
    assert!(
        sp_out.contains("CTOR_IDX_FULL_PIPELINE_OK:SpecPreflight"),
        "unexpected SP full-pipeline output: {sp_out}"
    );

    let model_olean = checker.stage().join("lib/Model.olean");
    let orig_model_bytes = fs::read(&model_olean).unwrap();
    let restore_model = || {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&model_olean, fs::Permissions::from_mode(0o644));
        }
        fs::write(&model_olean, &orig_model_bytes).unwrap();
    };
    restore_spec();
    let e2e_tb_script = checker.stage().join("TestCtorIdxFullPipeline_TB.lean");
    let e2e_tb_src = r#"import Lean
import TrustedBoundary
open Lean

unsafe def mkImplByData (base : ModuleData) (declName implName : Name) : ModuleData :=
  let entry : EnvExtensionEntry := unsafeCast (declName, implName)
  let extName := Compiler.implementedByAttr.ext.name
  let entries := base.entries.filter (·.1 != extName)
  { base with entries := entries.push (extName, #[entry]) }

def assertFailsWith (label expectedSub : String) (act : IO Unit) : IO Unit := do
  let err? : Option String ←
    try
      act
      pure none
    catch e =>
      pure (some (toString e))
  match err? with
  | none =>
    throw <| IO.userError s!"{label}: expected failure containing '{expectedSub}', but succeeded"
  | some msg =>
    unless (msg.splitOn expectedSub).length > 1 do
      throw <| IO.userError s!"{label}: expected '{expectedSub}', got '{msg}'"

elab "checkConstTrieTamperedExprData" m:term:max baseMd:term:max
    tmpPath:term:max : term => do
  let env ← Lean.getEnv
  if env.contains `Lean.ConstTrie then
    let stx ← `(show IO Unit from do
      let modName : Name := $m
      let md : ModuleData := $baseMd
      let p : System.FilePath := $tmpPath
      let litExpr : Expr := .lit (.natVal 1337)
      let cleanCi : ConstantInfo := .defnInfo {
        name := `Spec.ConstTrieTamperVal
        levelParams := []
        type := .const `Nat []
        value := litExpr
        hints := .regular 1
        safety := .safe
        all := [`Spec.ConstTrieTamperVal]
      }
      let cleanNames := md.constNames.push cleanCi.name
      let cleanConsts := md.constants.push cleanCi
      let cleanMd : ModuleData := { md with
        constNames := cleanNames
        constants := cleanConsts
        constTrie? := some (ConstTrie.ofArrays cleanNames cleanConsts)
        extraConstTrie? := some (ConstTrie.ofNames md.extraConstNames) }
      TrustedBoundary.validateModuleDataTries modName cleanMd
      -- Serialize `cleanMd`, flip non-hash bit 32 of `Expr.lit (.natVal 1337)`'s
      -- `Expr.data` word on disk, and load the tampered `ConstantInfo` copy.
      saveModuleDataParts modName #[(p, cleanMd)]
      let raw ← IO.FS.readBinFile p
      let word : UInt64 := litExpr.data
      let flipped : UInt64 := word ^^^ (1 <<< 32)
      let toLeBytes (w : UInt64) : ByteArray := Id.run do
        let mut out := ByteArray.emptyWithCapacity 8
        for i in [:8] do
          out := out.push ((w >>> (i * 8).toUInt64).toUInt8)
        return out
      let needle := toLeBytes word
      let repl := toLeBytes flipped
      let mut patchedBytes := raw
      let mut hits : Nat := 0
      let mut i : Nat := 0
      while i + 8 <= patchedBytes.size do
        let mut eq := true
        for j in [:8] do
          if patchedBytes.get! (i + j) != needle.get! j then
            eq := false
        if eq then
          for j in [:8] do
            patchedBytes := patchedBytes.set! (i + j) (repl.get! j)
          hits := hits + 1
          i := i + 8
        else
          i := i + 1
      if hits == 0 then
        throw <| IO.userError "checkConstTrieTamperedExprData: could not locate Expr.data word"
      IO.FS.writeBinFile p patchedBytes
      let (loadedTampered, _) ← readModuleData p
      let some tamperedCi := loadedTampered.constants.find? (·.name == `Spec.ConstTrieTamperVal)
        | throw <| IO.userError "checkConstTrieTamperedExprData: missing tampered constant"
      -- Build a `ModuleData` whose `constants` array is completely clean while
      -- `constTrie?` holds the tampered copy (which still satisfies `Expr.equal`).
      let tamperedConsts := md.constants.push tamperedCi
      let splitMd : ModuleData := { cleanMd with
        constTrie? := some (ConstTrie.ofArrays cleanNames tamperedConsts) }
      assertFailsWith "const_trie_tampered_expr_data" "cached metadata mismatch" <|
        TrustedBoundary.validateModuleDataTries modName splitMd)
    Lean.Elab.Term.elabTerm stx (some (mkApp (mkConst ``IO) (mkConst ``Unit)))
  else
    let stx ← `(show IO Unit from do
      let _ := ($m : Name)
      let _ := ($baseMd : ModuleData)
      let _ := ($tmpPath : System.FilePath)
      pure ())
    Lean.Elab.Term.elabTerm stx (some (mkApp (mkConst ``IO) (mkConst ``Unit)))

unsafe def runTbFull : IO Unit := do
  let specPath := System.FilePath.mk __SPEC_PATH__
  let modelPath := System.FilePath.mk __MODEL_PATH__
  let sysPreludePath := System.FilePath.mk __SYS_PRELUDE_PATH__
  let proofExportPath := System.FilePath.mk __PROOF_EXPORT_PATH__
  let (origSpec, _) ← readModuleData specPath
  let (origModel, _) ← readModuleData modelPath
  let (origPrelude, _) ← readModuleData sysPreludePath
  let hasNativeObjTag := origPrelude.constants.any (·.name == `getObjTagNat)
  let tagTy : Expr := .const `Spec.Tag []
  let fnTy : Expr := .forallE `x tagTy (.const `Nat []) .default
  let goodCi : ConstantInfo := .defnInfo {
    name := `Spec.Tag.ctorIdx._impl
    levelParams := []
    type := fnTy
    value := .lam `x tagTy
      (.app (.app (.const `getObjTagNat [.succ .zero]) tagTy) (.bvar 0)) .default
    hints := .opaque
    safety := .unsafe
    all := [`Spec.Tag.ctorIdx._impl]
  }
  let baseConsts := origSpec.constants.filter (·.name != `Spec.Tag.ctorIdx._impl)
  let consts := baseConsts.push goodCi
  let modData := mkImplByData { origSpec with
    constNames := consts.map ConstantInfo.name
    constants := consts } `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl
  saveModuleDataParts `Spec #[(specPath, modData)]
  let expReqPath := System.FilePath.mk (if hasNativeObjTag then __EXP_NATIVE__ else __EXP_MOCK__)
  let taReqPath := System.FilePath.mk (if hasNativeObjTag then __TA_NATIVE__ else __TA_MOCK__)
  let expJ ← IO.ofExcept <| Json.parse (← IO.FS.readFile expReqPath)
  let expRes ← TrustedBoundary.run expJ
  IO.FS.writeFile proofExportPath expRes.compress
  let taJ ← IO.ofExcept <| Json.parse (← IO.FS.readFile taReqPath)
  -- 1. Positive full `TrustedBoundary.run` `"target-audit"` (`includeTargetConsts: true`)
  let taRes ← TrustedBoundary.run taJ
  let exactTy ← IO.ofExcept <| taRes.getObjValAs? Bool "exactType"
  unless exactTy do
    throw <| IO.userError s!"TrustedBoundary target-audit exactType=false: {taRes.compress}"
  let entries ← IO.ofExcept <| taRes.getObjValAs? (Array Json) "targetConsts"
  let mut foundSpec := false
  for ent in entries do
    let arr ← IO.ofExcept <| ent.getArr?
    if arr[0]? == some (Json.str "Spec") then
      foundSpec := true
      let paired ← IO.ofExcept <| (arr[2]!).getArr?
      let ovs ← IO.ofExcept <| (arr[3]!).getArr?
      unless paired.any (· == Json.str "Spec.Tag.ctorIdx._impl") do
        throw <| IO.userError s!"TrustedBoundary paired missing ctorIdx._impl: {arr[2]!}"
      unless ovs.isEmpty do
        throw <| IO.userError s!"TrustedBoundary overrides must suppress paired ctorIdx: {arr[3]!}"
  unless foundSpec do
    throw <| IO.userError "Spec entry missing from TrustedBoundary targetConsts"
  -- 2. Positive `validateCompanionOleanParts` on `Spec` (non-module + module erased `.axiomInfo`)
  let specEnv ← TrustedBoundary.importEnv taJ #[`Spec] false
  let some sIdx := specEnv.header.moduleNames.idxOf? `Spec
    | throw <| IO.userError "Spec missing from imported env"
  let specData := specEnv.header.moduleData[sIdx]!
  let privConsts := specData.constants.foldl (init := ({} : Std.HashMap Name ConstantInfo))
    fun acc ci => acc.insert ci.name ci
  let (loadedSpec, loadedReg) ← readModuleData specPath
  TrustedBoundary.validateCompanionOleanParts specEnv `Spec specData privConsts #[(loadedSpec, loadedReg)]
  let erasedImplCi : ConstantInfo := .axiomInfo {
    name := goodCi.name
    levelParams := goodCi.levelParams
    type := goodCi.type
    isUnsafe := true
  }
  let modSpecData := { specData with isModule := true }
  let erasedCompConsts := loadedSpec.constants.map fun c =>
    if c.name == goodCi.name then erasedImplCi else c
  let erasedCompData := { loadedSpec with
    isModule := true
    constNames := erasedCompConsts.map ConstantInfo.name
    constants := erasedCompConsts }
  let erasedCompPath := System.FilePath.mk (__SPEC_PATH__ ++ ".erased_mod_test")
  saveModuleDataParts `Spec #[(erasedCompPath, erasedCompData)]
  let (loadedErased, loadedErasedReg) ← readModuleData erasedCompPath
  TrustedBoundary.validateCompanionOleanParts specEnv `Spec modSpecData privConsts #[(loadedErased, loadedErasedReg)]
  let badErasedImplCi : ConstantInfo := .axiomInfo {
    name := goodCi.name
    levelParams := goodCi.levelParams
    type := goodCi.type
    isUnsafe := false
  }
  let badErasedConsts := loadedSpec.constants.map fun c =>
    if c.name == goodCi.name then badErasedImplCi else c
  let badErasedData := { loadedSpec with
    isModule := true
    constNames := badErasedConsts.map ConstantInfo.name
    constants := badErasedConsts }
  saveModuleDataParts `Spec #[(erasedCompPath, badErasedData)]
  let (loadedBadErased, loadedBadErasedReg) ← readModuleData erasedCompPath
  assertFailsWith "companion_erased_safe_axiom_rejected"
    "mismatched companion constant Spec.Tag.ctorIdx._impl" <|
      TrustedBoundary.validateCompanionOleanParts specEnv `Spec modSpecData privConsts #[(loadedBadErased, loadedBadErasedReg)]
  -- 2b. On Lean 4.37+, verify `validateModuleDataTries` rejects a `constTrie?`
  -- copy carrying a tampered non-hash `Expr.data` bit while `md.constants`
  -- remains completely valid.
  checkConstTrieTamperedExprData `Spec loadedSpec erasedCompPath
  -- 3. Negative full `"target-audit"`: `Spec.specs` logically referencing `Spec.Tag.ctorIdx._impl`
  let refSpecsConsts := consts.map fun ci =>
    match ci with
    | .defnInfo di =>
      if di.name == `Spec.specs then
        .defnInfo { di with
          value := di.value.replace fun e =>
            match e with
            | .const `Spec.Tag.ctorIdx lvls => some (.const `Spec.Tag.ctorIdx._impl lvls)
            | _ => none }
      else ci
    | _ => ci
  let badSpecData := mkImplByData { origSpec with
    constNames := refSpecsConsts.map ConstantInfo.name
    constants := refSpecsConsts } `Spec.Tag.ctorIdx `Spec.Tag.ctorIdx._impl
  saveModuleDataParts `Spec #[(specPath, badSpecData)]
  assertFailsWith "target_audit_logical_ref_to_ctor_idx_impl"
    "unsafe/partial logical dependency Spec.Tag.ctorIdx._impl" <| do
      discard <| TrustedBoundary.run taJ
  -- 4. Positive & negative `collectRepoModuleConstants` (repo Pass-1 path) on `Model.OtherTag`
  let otherTy : Expr := .const `Model.OtherTag []
  let otherFnTy : Expr := .forallE `x otherTy (.const `Nat []) .default
  let otherImplCi : ConstantInfo := .defnInfo {
    name := `Model.OtherTag.ctorIdx._impl
    levelParams := []
    type := otherFnTy
    value := .lam `x otherTy
      (.app (.app (.const `getObjTagNat [.succ .zero]) otherTy) (.bvar 0)) .default
    hints := .opaque
    safety := .unsafe
    all := [`Model.OtherTag.ctorIdx._impl]
  }
  let baseModelConsts := origModel.constants.filter (·.name != `Model.OtherTag.ctorIdx._impl)
  let okModelConsts := baseModelConsts.push otherImplCi
  let okModelData := mkImplByData { origModel with
    constNames := okModelConsts.map ConstantInfo.name
    constants := okModelConsts } `Model.OtherTag.ctorIdx `Model.OtherTag.ctorIdx._impl
  saveModuleDataParts `Model #[(modelPath, okModelData)]
  let modelEnv ← TrustedBoundary.importEnv taJ #[`Model] false
  let some mIdx := modelEnv.header.moduleNames.idxOf? `Model
    | throw <| IO.userError "Model missing from imported env"
  let modelData := modelEnv.header.moduleData[mIdx]!
  let rolesMap : Std.HashMap Name TrustedBoundary.RepoOrigin :=
    modelEnv.header.moduleNames.foldl (init := {}) fun acc m =>
      acc.insert m (if m == `Model then .repo (.trusted .vetted) else .foundation)
  let (locals, pairedMap, _, _, _) ← TrustedBoundary.collectRepoModuleConstants
    modelEnv {} rolesMap (fun _ => true) (fun _ => true) (fun _ => false)
    (fun _ _ _ _ _ => none) `Model (.trusted .vetted) (.repo (.trusted .vetted)) modelData {} {} {} #[] []
  unless pairedMap.contains `Model.OtherTag.ctorIdx._impl && !locals.contains `Model.OtherTag.ctorIdx._impl do
    throw <| IO.userError "collectRepoModuleConstants must record Model.OtherTag.ctorIdx._impl in pairedUnsafeRecs only"
  let badUseCi : ConstantInfo := .defnInfo {
    name := `Model.useOtherImpl
    levelParams := []
    type := .const `Nat []
    value := .app (.const `Model.OtherTag.ctorIdx._impl []) (.const `Model.OtherTag.x [])
    hints := .regular 1
    safety := .safe
    all := [`Model.useOtherImpl]
  }
  let badModelConsts := okModelConsts.push badUseCi
  let badModelData := mkImplByData { origModel with
    constNames := badModelConsts.map ConstantInfo.name
    constants := badModelConsts } `Model.OtherTag.ctorIdx `Model.OtherTag.ctorIdx._impl
  saveModuleDataParts `Model #[(modelPath, badModelData)]
  let badModelEnv ← TrustedBoundary.importEnv taJ #[`Model] false
  let some bmIdx := badModelEnv.header.moduleNames.idxOf? `Model
    | throw <| IO.userError "Model missing from badModelEnv"
  let bmData := badModelEnv.header.moduleData[bmIdx]!
  assertFailsWith "repo_logical_ref_to_ctor_idx_impl"
    "paired ctorIdx._impl helper Model.OtherTag.ctorIdx._impl cannot be referenced logically" <| do
      discard <| TrustedBoundary.collectRepoModuleConstants
        badModelEnv {} rolesMap (fun _ => true) (fun _ => true) (fun _ => false)
        (fun _ _ _ _ _ => none) `Model (.trusted .vetted) (.repo (.trusted .vetted)) bmData {} {} {} #[] []
  IO.println "CTOR_IDX_FULL_PIPELINE_OK:TrustedBoundary"

#eval runTbFull
"#
    .replace("__SPEC_PATH__", &format!("{:?}", spec_olean.to_string_lossy()))
    .replace("__MODEL_PATH__", &format!("{:?}", model_olean.to_string_lossy()))
    .replace("__SYS_PRELUDE_PATH__", &format!("{:?}", sys_prelude_olean.to_string_lossy()))
    .replace("__PROOF_EXPORT_PATH__", &format!("{:?}", proof_export_path.to_string_lossy()))
    .replace("__EXP_MOCK__", &format!("{:?}", exp_req_mock.to_string_lossy()))
    .replace("__EXP_NATIVE__", &format!("{:?}", exp_req_native.to_string_lossy()))
    .replace("__TA_MOCK__", &format!("{:?}", ta_req_mock.to_string_lossy()))
    .replace("__TA_NATIVE__", &format!("{:?}", ta_req_native.to_string_lossy()));
    fs::write(&e2e_tb_script, e2e_tb_src).unwrap();
    let tb_out = checker
        .process_with_path(
            "ctor-idx-full-pipeline-tb",
            &["-j1".into(), "-M4096".into(), e2e_tb_script.to_string_lossy().into()],
            Some(lean_path.as_os_str()),
        )
        .unwrap();
    assert!(
        tb_out.contains("CTOR_IDX_FULL_PIPELINE_OK:TrustedBoundary"),
        "unexpected TB full-pipeline output: {tb_out}"
    );
    restore_model();
    restore_spec();
}

#[test]
fn target_audit_embedded_target_consts_matches_standalone_spec_preflight() {
    // Differential equivalence: the `targetConsts` inventory emitted inside
    // `TrustedBoundary` `"target-audit"` (`includeTargetConsts: true`) must
    // match standalone `SpecPreflight` `"target-consts"` identically across
    // all non-`Proof` roles (including `deriving` instances, paired
    // `_unsafe_rec` helpers, and compiler overrides) in both legacy and
    // 3-part `module`-system mode.
    for is_mod in [false, true] {
        let mod_hdr = if is_mod { "module\n" } else { "" };
        let pub_kw = if is_mod { "public " } else { "" };
        let pub_imp = if is_mod { "public import" } else { "import" };
        let sec_open = if is_mod { "@[expose] public section\n" } else { "" };
        let sec_close = if is_mod { "end\n" } else { "" };
        let mut f = Fixture::new(&format!(
            "{mod_hdr}prelude\n{pub_imp} Expected\n{pub_imp} Init.Data.BitVec.Lemmas\n\
             {pub_kw}theorem Proof.verify : Expected.claim := \
             And.intro rfl (And.intro rfl BitVec.and_self)\n"
        ));
        f.set(
            "Model",
            TargetRole::Model,
            &format!(
                "{mod_hdr}prelude\n{pub_imp} Init.Data.BitVec.Basic\n\
                 {sec_open}\
                 namespace Trusted.MirSemantics\n\
                 def sharedStep : Nat → Nat\n  \
                 | 0 => 1\n  | n + 1 => n\n\
                 structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
                 def UnitTheorem (c : Crate) : Prop := \
                 c.program.toNat = 7 ∧ c.specs c.program\n\
                 end Trusted.MirSemantics\n\
                 {sec_close}"
            ),
        );
        f.set(
            "Captured",
            TargetRole::Capture,
            &format!(
                "{mod_hdr}prelude\n{pub_imp} Model\n\
                 {sec_open}\
                 def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n\
                 def Captured.unusedA : Nat := 0\n\
                 def Captured.unusedB : Nat := 0\n\
                 @[csimp] theorem Captured.unusedCsimp : \
                 @Captured.unusedA = @Captured.unusedB := rfl\n\
                 {sec_close}"
            ),
        );
        f.set(
            "SpecA",
            TargetRole::Specification,
            &format!(
                "{mod_hdr}prelude\n{pub_imp} Model\n\
                 {sec_open}\
                 theorem SpecA.useShared : Trusted.MirSemantics.sharedStep 0 = 1 := by\n  \
                 rw [Trusted.MirSemantics.sharedStep]\n\
                 {sec_close}"
            ),
        );
        f.set(
            "SpecZ",
            TargetRole::Specification,
            &format!(
                "{mod_hdr}prelude\n{pub_imp} Model\n\
                 {sec_open}\
                 theorem SpecZ.useShared : Trusted.MirSemantics.sharedStep 0 = 1 := by\n  \
                 rw [Trusted.MirSemantics.sharedStep]\n\
                 {sec_close}"
            ),
        );
        f.set(
            "Spec",
            TargetRole::Specification,
            &format!(
                "{mod_hdr}prelude\n{pub_imp} Model\n{pub_imp} SpecA\n{pub_imp} SpecZ\n\
                 {sec_open}\
                 structure Spec.Tag where\n  raw : Nat\n  deriving DecidableEq\n\
                 def Spec.countDown : Nat → Nat\n  \
                 | 0 => 0\n  | n + 1 => Spec.countDown n\n\
                 def Spec.specs (p : BitVec 8) : Prop := \
                 Spec.countDown 0 = 0 ∧ BitVec.and p p = p\n\
                 {sec_close}"
            ),
        );
        f.set(
            "Expected",
            TargetRole::Expected,
            &format!(
                "{mod_hdr}prelude\n{pub_imp} Model\n{pub_imp} Captured\n{pub_imp} Spec\n\
                 {sec_open}\
                 def Expected.claim : Prop := \
                 Trusted.MirSemantics.UnitTheorem \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n\
                 {sec_close}"
            ),
        );
        let mut checker = f.cargo_checker();
        let report = checker.run_target(&f.request).unwrap();
        assert_eq!(report["exactType"], true, "is_mod={is_mod}");
        assert_eq!(report["auditMode"], "ndjson_comparator", "is_mod={is_mod}");
        let roles: BTreeMap<String, TargetRole> =
            f.request.modules.iter().map(|m| (m.module.clone(), m.role)).collect();
        let is_module: BTreeMap<String, bool> =
            f.request.modules.iter().map(|m| (m.module.clone(), is_mod)).collect();
        let (standalone_origins, standalone_overrides) =
            checker.inspect_target_consts(&roles, &is_module).unwrap();
        // Place `SpecZ` ahead of `SpecA` in request order (reverse
        // lexicographical order) so a shared realized equation theorem
        // (`Trusted.MirSemantics.sharedStep.eq_1`) declared by both modules
        // only gets the same `getModuleIdxFor?` owner as `SpecPreflight` if
        // `"target-audit"` sorts non-`Proof` target imports before importing.
        let mut unsorted_req = f.request.clone();
        let spec_a_idx = unsorted_req
            .modules
            .iter()
            .position(|m| m.module == "SpecA")
            .expect("SpecA module present");
        let spec_z_idx = unsorted_req
            .modules
            .iter()
            .position(|m| m.module == "SpecZ")
            .expect("SpecZ module present");
        if spec_a_idx < spec_z_idx {
            unsorted_req.modules.swap(spec_a_idx, spec_z_idx);
        }
        let audit_with_consts =
            checker.inspect_target_with_consts(&unsorted_req, &is_module).unwrap();
        let raw_entries = audit_with_consts["targetConsts"]
            .as_array()
            .expect("includeTargetConsts: true must emit targetConsts");
        let mut embedded_origins: BTreeMap<String, (String, bool)> = BTreeMap::new();
        let mut embedded_overrides: BTreeSet<String> = BTreeSet::new();
        for entry in raw_entries {
            let parts = entry.as_array().unwrap();
            let module = parts[0].as_str().unwrap().to_owned();
            let paired: BTreeSet<String> = parts[2]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap().to_owned())
                .collect();
            for c in parts[1].as_array().unwrap() {
                let name = c.as_str().unwrap().to_owned();
                let is_paired = paired.contains(&name);
                assert!(
                    embedded_origins.insert(name, (module.clone(), is_paired)).is_none(),
                    "duplicate constant in embedded targetConsts"
                );
            }
            for ov in parts[3].as_array().unwrap() {
                embedded_overrides.insert(ov.as_str().unwrap().to_owned());
            }
        }
        assert_eq!(embedded_origins, standalone_origins, "is_mod={is_mod}");
        assert_eq!(embedded_overrides, standalone_overrides, "is_mod={is_mod}");
        // Non-vacuity: verify paired `_unsafe_rec` and compiler overrides were
        // both populated in this fixture.
        assert!(
            embedded_origins.values().any(|(_, paired)| *paired),
            "expected at least one paired _unsafe_rec constant (is_mod={is_mod}): {embedded_origins:?}"
        );
        assert!(
            embedded_origins.contains_key("Trusted.MirSemantics.sharedStep.eq_1"),
            "expected shared realized theorem Trusted.MirSemantics.sharedStep.eq_1 in embedded targetConsts (is_mod={is_mod}): {embedded_origins:?}"
        );
        assert!(
            embedded_overrides.contains("Captured.unusedA"),
            "expected Captured.unusedA in compiler overrides (is_mod={is_mod}): {embedded_overrides:?}"
        );
        // Negative control: `includeTargetConsts: false` (default) omits
        // the field.
        let audit_without_consts =
            checker.inspect_target_with_modes(&f.request, &is_module).unwrap();
        assert!(
            audit_without_consts.get("targetConsts").is_none(),
            "default target-audit must not emit targetConsts (is_mod={is_mod})"
        );
    }
}
