// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Role-scoped `Proof`, `Anneal`, `IncorrectnessCheck`, and
//! `IncorrectnessExpected` target-root reservations (including the narrow
//! realized-helper exemption for authored proofs unfolding or inducting on
//! bundled `Anneal.*` declarations and export-alias enforcement), plus
//! `Init.Util` pointer-primitive bans paired with `deriving Repr`
//! non-regression in `TargetRole::Specification`.

use super::*;

#[test]
fn rejects_proof_and_incorrectness_roots_in_model_and_capture_roles() {
    // Non-`Proof` `Model` and `Capture` target roles cannot declare constants
    // under `Proof`, `IncorrectnessCheck`, or `IncorrectnessExpected`.
    for reserved_root in ["Proof", "IncorrectnessCheck", "IncorrectnessExpected"] {
        let mut f_model = Fixture::new(PROOF);
        f_model.set(
            "Model",
            TargetRole::Model,
            &format!(
                "prelude\nimport Init.Data.BitVec.Basic\n\
                 def {reserved_root}.spoof : Nat := 0\n\
                 namespace Trusted.MirSemantics\n\
                 structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
                 def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
                 end Trusted.MirSemantics\n"
            ),
        );
        f_model.reject_audit(&format!("in reserved kernel namespace {reserved_root}"));

        let mut f_cap = Fixture::new(PROOF);
        f_cap.set(
            "Captured",
            TargetRole::Capture,
            &format!(
                "prelude\nimport Model\n\
                 def {reserved_root}.spoof : Nat := 0\n\
                 def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n"
            ),
        );
        f_cap.reject_audit(&format!("in reserved kernel namespace {reserved_root}"));
    }
}

#[test]
fn rejects_proof_and_incorrectness_roots_in_expected_and_spec_roles() {
    // Non-`Proof` `Expected` and `Specification` target roles cannot declare
    // constants under `Proof`, `IncorrectnessCheck`, or
    // `IncorrectnessExpected`.
    for reserved_root in ["Proof", "IncorrectnessCheck", "IncorrectnessExpected"] {
        let mut f_exp = Fixture::new(PROOF);
        f_exp.set(
            "Expected",
            TargetRole::Expected,
            &format!(
                "prelude\nimport Captured\nimport Spec\n\
                 def {reserved_root}.spoof : Nat := 0\n\
                 def Expected.claim : Prop := \
                 Trusted.MirSemantics.UnitTheorem \
                 (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n"
            ),
        );
        f_exp.reject_audit(&format!("in reserved kernel namespace {reserved_root}"));

        // In `Specification`, surface `"spec-preflight"` rejects entering or
        // declaring under these roots before elaboration even runs.
        let mut f_spec = Fixture::new(PROOF);
        f_spec.set(
            "Spec",
            TargetRole::Specification,
            &format!(
                "prelude\nimport Model\n\
                 namespace {reserved_root}\n\
                 def spoof : Nat := 0\n\
                 end {reserved_root}\n\
                 def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
            ),
        );
        let err = f_spec.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "spec-preflight"), "{err}");
        assert!(err.message.contains("cannot enter reserved namespace"), "{err}");
    }
}

#[test]
fn scopes_proof_root_to_authored_proof_modules_and_blocks_incorrectness_roots() {
    // Even inside `TargetRole::Proof`, `IncorrectnessCheck` and
    // `IncorrectnessExpected` are unconditionally reserved, and bundled
    // `Anneal.*` modules cannot squat `Proof.*`, whereas authored `Proof`
    // modules (`Proof` and `Proof.Helper`) legitimately populate `Proof.*`.
    for reserved_root in ["IncorrectnessCheck", "IncorrectnessExpected"] {
        let f_proof_bad = Fixture::new(&format!(
            "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
             def {reserved_root}.spoof : Prop := True\n\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n"
        ));
        f_proof_bad.reject_audit(&format!("in reserved kernel namespace {reserved_root}"));
    }

    let mut f_bundled_squat = Fixture::new(
        "prelude\nimport Expected\nimport Anneal.Squat\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_bundled_squat.set(
        "Anneal.Squat",
        TargetRole::Proof,
        "prelude\nimport Init.Prelude\ntheorem Proof.squatted : True := True.intro\n",
    );
    f_bundled_squat.reject_audit("in reserved kernel namespace Proof");

    let mut f_proof_helper_ok = Fixture::new(
        "prelude\nimport Expected\nimport Proof.Helper\n\
         theorem Proof.verify : Expected.claim := Proof.helperVerify\n",
    );
    f_proof_helper_ok.set(
        "Proof.Helper",
        TargetRole::Proof,
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.helperVerify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    let ok_report = f_proof_helper_ok.run().unwrap();
    assert_eq!(ok_report["exactType"], true);
}

#[test]
fn reserves_anneal_root_in_authored_proof_modules() {
    // An authored `Proof` module that does not import the bundled module
    // `Anneal.InitLemmas` must not be able to declare a homonym of one of its
    // constants, even when nothing references the homonym: neither the
    // duplicate-declaration check (no collision without the import) nor the
    // axiom closure (unreferenced) would otherwise notice it.
    for (label, decl) in [
        ("axiom", "axiom Anneal.InitLemmas.bool_and_left : True\n"),
        ("theorem", "theorem Anneal.InitLemmas.bool_and_left : True := True.intro\n"),
        ("def", "def Anneal.Spoof.value : Nat := 0\n"),
        ("private def", "private def Anneal.Spoof.hidden : Nat := 0\n"),
    ] {
        let f = Fixture::new(&format!(
            "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
             {decl}\
             theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n"
        ));
        let e = f.run().unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (1, "target-audit"), "{label}: {e}");
        assert!(e.message.contains("in reserved kernel namespace Anneal"), "{label}: {e}");
    }

    // The same reservation applies to authored helper `Proof.*` modules.
    let mut f_helper = Fixture::new(
        "prelude\nimport Expected\nimport Proof.Helper\n\
         theorem Proof.verify : Expected.claim := Proof.helperVerify\n",
    );
    f_helper.set(
        "Proof.Helper",
        TargetRole::Proof,
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Anneal.InitLemmas.bool_and_left : True := True.intro\n\
         theorem Proof.helperVerify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_helper.reject_audit("in reserved kernel namespace Anneal");
}

#[test]
fn reserves_anneal_root_in_non_proof_target_roles() {
    let mut f_cap = Fixture::new(PROOF);
    f_cap.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\n\
         def Anneal.Spoof.value : Nat := 0\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n",
    );
    f_cap.reject_audit("in reserved kernel namespace Anneal");

    let mut f_exp = Fixture::new(PROOF);
    f_exp.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Spec\n\
         def Anneal.Spoof.value : Nat := 0\n\
         def Expected.claim : Prop := \
         Trusted.MirSemantics.UnitTheorem \
         (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n",
    );
    f_exp.reject_audit("in reserved kernel namespace Anneal");
}

#[test]
fn reserves_anneal_root_for_authored_export_aliases() {
    // A non-proof target module cannot export an alias into `Anneal` either,
    // under both `TrustedBoundary` `"target-audit"` and `SpecPreflight`
    // `"target-consts"` (comparator mode). (Authored `Proof` modules reach the
    // inspector only as reconstructed declarations, so their aliases never
    // enter the checked environment.)
    let mut f_alias = Fixture::new(PROOF);
    f_alias.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n\
         namespace Anneal\nexport Captured (program)\nend Anneal\n",
    );
    f_alias.reject_audit("cannot export alias Anneal.program in reserved kernel namespace Anneal");

    // Also verify `SpecPreflight` `"target-consts"` rejects the same alias.
    let mut checker = f_alias.cargo_checker();
    let _ = checker.run_target(&f_alias.request);
    let roles: BTreeMap<String, TargetRole> =
        f_alias.request.modules.iter().map(|m| (m.module.clone(), m.role)).collect();
    let is_module: BTreeMap<String, bool> =
        f_alias.request.modules.iter().map(|m| (m.module.clone(), false)).collect();
    let sp_err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(sp_err.code, 1, "{sp_err}");
    assert!(
        sp_err
            .message
            .contains("cannot export alias Anneal.program in reserved kernel namespace Anneal"),
        "expected SpecPreflight Anneal alias rejection, got: {sp_err}"
    );
}

#[test]
fn bundled_theory_modules_keep_the_anneal_root() {
    // Bundled `Anneal.*` modules keep declaring constants under `Anneal`, and
    // authored proofs may use them, including via `rw`/`simp`/`unfold`,
    // `fun_induction`, `fun_cases`, and `split` over a bundled sparse wildcard
    // match (`Nat.hasNotBit` in scope in `Anneal.Good` so Lean synthesizes
    // public `Anneal.Good.classify._sparseCasesOn_1.else_eq` and
    // `Anneal.Good.classify.match_1.congr_eq_1._sparseCasesOn_*`).
    let mut f_bundled_ok = Fixture::new(
        "prelude\nimport Expected\nimport Anneal.Good\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.useEqn : Anneal.Good.f 0 = 1 := by rw [Anneal.Good.f]\n\
         theorem Proof.useSimp (n : Nat) : Anneal.Good.g (n + 1) = Anneal.Good.g n := by\n  \
         simp [Anneal.Good.g]\n\
         theorem Proof.useInduct (n : Nat) : Anneal.Good.g n = 0 := by\n  \
         fun_induction Anneal.Good.g n with\n  \
         | case1 => rfl\n  \
         | case2 m ih => exact ih\n\
         theorem Proof.useMutualInduct (n : Nat) :\n    \
         Anneal.Good.isEven n = true ∨ Anneal.Good.isEven n = false := by\n  \
         exact (Anneal.Good.isEven.mutual_induct\n    \
           (motive_1 := fun k => Anneal.Good.isEven k = true ∨ Anneal.Good.isEven k = false)\n    \
           (motive_2 := fun k => Anneal.Good.isOdd k = true ∨ Anneal.Good.isOdd k = false)\n    \
           (Or.inl rfl) (fun _ ih => ih) (Or.inr rfl) (fun _ ih => ih)).1 n\n\
         theorem Proof.useSplit (k : Anneal.Good.Kind) : Anneal.Good.classify k < 2 := by\n  \
         unfold Anneal.Good.classify\n  \
         split <;> decide\n\
         theorem Proof.useFunCases (k : Anneal.Good.Kind) : Anneal.Good.classify k < 2 := by\n  \
         fun_cases Anneal.Good.classify k <;> decide\n\
         theorem Proof.useUnfold : Anneal.Good.f 0 = 1 := by unfold Anneal.Good.f; rfl\n\
         theorem Proof.verify : Expected.claim :=\n  \
         (fun _ : True => And.intro rfl BitVec.and_self) Anneal.Good.helper\n",
    );
    f_bundled_ok.set(
        "Anneal.Good",
        TargetRole::Proof,
        "prelude\nimport Init.Data.Nat.Basic\nimport Init.Data.BitVec.Lemmas\n\
         theorem Anneal.Good.helper : True := True.intro\n\
         def Anneal.Good.f : Nat → Nat\n  | 0 => 1\n  | n + 1 => n\n\
         def Anneal.Good.g : Nat → Nat\n  | 0 => 0\n  | n + 1 => Anneal.Good.g n\n\
         mutual\n\
         def Anneal.Good.isEven : Nat → Bool\n  | 0 => true\n  | n + 1 => Anneal.Good.isOdd n\n\
         def Anneal.Good.isOdd : Nat → Bool\n  | 0 => false\n  | n + 1 => Anneal.Good.isEven n\n\
         end\n\
         inductive Anneal.Good.Kind where | a | b | c | d\n\
         def Anneal.Good.classify (k : Anneal.Good.Kind) : Nat :=\n  \
         match k with\n  | .a => 0\n  | _ => 1\n",
    );
    let ok_report = f_bundled_ok.run().unwrap();
    assert_eq!(ok_report["exactType"], true);
}

const ANNEAL_GOOD: &str = "prelude\nimport Init.Data.Nat.Basic\n\
    theorem Anneal.Good.helper : True := True.intro\n\
    private def Anneal.Good.secret : Nat → Nat\n  | 0 => 1\n  | n + 1 => n\n\
    inductive Anneal.Good.Kind where | a | b\n\
    def Anneal.Good.f : Nat → Nat\n  | 0 => 1\n  | n + 1 => n\n";

#[test]
fn anneal_root_helper_exemption_is_narrow() {
    // Only theorems and private splitters with Lean's helper suffixes on an
    // imported public bundled declaration of the matching kind are exempt;
    // everything else under `Anneal` is rejected, even when its name looks like
    // a helper. Lean rejects some reserved names (like `Anneal.Good.f.eq_1`)
    // during elaboration when `Anneal.Good` is imported, while other suffixes
    // (like `.induct` on a non-recursive def) can elaborate through surface
    // syntax and are checked below.
    for (label, decl) in [
        ("unknown parent", "theorem Anneal.Missing.f.eq_1 : True := True.intro\n"),
        ("theorem parent", "theorem Anneal.Good.helper.eq_1 : True := True.intro\n"),
        ("private bundled parent", "theorem Anneal.Good.secret.eq_1 : True := True.intro\n"),
        ("ctor parent for eq_1", "theorem Anneal.Good.Kind.a.eq_1 : True := True.intro\n"),
        ("non-helper suffix", "theorem Anneal.Good.f.spoof : True := True.intro\n"),
        ("helper-shaped axiom", "axiom Anneal.Missing.f.eq_def : True\n"),
    ] {
        let mut f = Fixture::new(&format!(
            "prelude\nimport Expected\nimport Anneal.Good\nimport Init.Data.BitVec.Lemmas\n\
             {decl}\
             theorem Proof.verify : Expected.claim :=\n  \
             (fun _ : True => And.intro rfl BitVec.and_self) Anneal.Good.helper\n"
        ));
        f.set("Anneal.Good", TargetRole::Proof, ANNEAL_GOOD);
        let e = f.run().unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (1, "target-audit"), "{label}: {e}");
        assert!(e.message.contains("in reserved kernel namespace Anneal"), "{label}: {e}");
    }
}

#[test]
fn anneal_root_helper_exemption_rejects_bad_splitters() {
    for (label, decl) in [
        ("theorem splitter", "theorem Anneal.Good.f.splitter : True := True.intro\n"),
        ("public splitter on bundled parent", "def Anneal.Good.f.splitter : Nat := 0\n"),
        (
            "public sparse splitter on bundled parent",
            "def Anneal.Good.f.splitter._sparseCasesOn_1 : Nat := 0\n",
        ),
        (
            "public else_eq under sparse parent",
            "theorem Anneal.Good.f.splitter._sparseCasesOn_1.else_eq : True := True.intro\n",
        ),
        ("else_eq without sparse parent", "theorem Anneal.Good.f.else_eq : True := True.intro\n"),
    ] {
        let mut f = Fixture::new(&format!(
            "prelude\nimport Expected\nimport Anneal.Good\nimport Init.Data.BitVec.Lemmas\n\
             {decl}\
             theorem Proof.verify : Expected.claim :=\n  \
             (fun _ : True => And.intro rfl BitVec.and_self) Anneal.Good.helper\n"
        ));
        f.set("Anneal.Good", TargetRole::Proof, ANNEAL_GOOD);
        let e = f.run().unwrap_err();
        assert_eq!((e.code, e.phase.as_str()), (1, "target-audit"), "{label}: {e}");
        assert!(e.message.contains("in reserved kernel namespace Anneal"), "{label}: {e}");
    }
}

#[test]
fn anneal_root_helper_exemption_enforces_imports_and_replay() {
    // Per-module import closure: an authored `Proof.Helper` that does NOT
    // import `Anneal.Good` cannot declare `Anneal.Good.f.eq_1` even when
    // `Proof` imports both `Proof.Helper` and `Anneal.Good`.
    let mut f_unimported = Fixture::new(
        "prelude\nimport Expected\nimport Anneal.Good\nimport Proof.Helper\n\
         import Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim :=\n  \
         (fun _ : True => And.intro rfl BitVec.and_self) Anneal.Good.helper\n",
    );
    f_unimported.set("Anneal.Good", TargetRole::Proof, ANNEAL_GOOD);
    f_unimported.set(
        "Proof.Helper",
        TargetRole::Proof,
        "prelude\nimport Init.Core\n\
         theorem Anneal.Good.f.eq_1 : True := True.intro\n",
    );
    let e_unimp = f_unimported.run().unwrap_err();
    assert_eq!((e_unimp.code, e_unimp.phase.as_str()), (1, "target-audit"), "{e_unimp}");
    assert!(e_unimp.message.contains("in reserved kernel namespace Anneal"), "{e_unimp}");

    // Every exempted `Anneal.*` helper is axiom-checked (with `sorryAx`
    // forbidden even under `allow_sorry_in_proof`) and kernel-replayed even
    // when `Proof.verify` never references it.
    let mut f_axiom = Fixture::new(
        "prelude\nimport Expected\nimport Anneal.Good\nimport Init.Data.BitVec.Lemmas\n\
         axiom Proof.Spoof : False\n\
         theorem Anneal.Good.f.induct : False := Proof.Spoof\n\
         theorem Proof.verify : Expected.claim :=\n  \
         (fun _ : True => And.intro rfl BitVec.and_self) Anneal.Good.helper\n",
    );
    f_axiom.set("Anneal.Good", TargetRole::Proof, ANNEAL_GOOD);
    let e_ax = f_axiom.run().unwrap_err();
    assert_eq!((e_ax.code, e_ax.phase.as_str()), (1, "target-audit"), "{e_ax}");
    assert!(e_ax.message.contains("unapproved axiom Proof.Spoof"), "{e_ax}");

    let mut f_sorry = Fixture::new(
        "prelude\nimport Expected\nimport Anneal.Good\nimport Init.Data.BitVec.Lemmas\n\
         theorem Anneal.Good.f.induct : False := sorry\n\
         theorem Proof.verify : Expected.claim :=\n  \
         (fun _ : True => And.intro rfl BitVec.and_self) Anneal.Good.helper\n",
    );
    f_sorry.set("Anneal.Good", TargetRole::Proof, ANNEAL_GOOD);
    f_sorry.request.allow_sorry_in_proof = true;
    let e_sorry = f_sorry.run().unwrap_err();
    assert_eq!((e_sorry.code, e_sorry.phase.as_str()), (1, "target-audit"), "{e_sorry}");
    assert!(e_sorry.message.contains("unapproved axiom sorryAx"), "{e_sorry}");

    let mut f_reserved = Fixture::new(
        "prelude\nimport Expected\nimport Anneal.Good\nimport Init.Data.BitVec.Lemmas\n\
         axiom Anneal.Good.f.eq_1 : True\n\
         theorem Proof.verify : Expected.claim :=\n  \
         (fun _ : True => And.intro rfl BitVec.and_self) Anneal.Good.helper\n",
    );
    f_reserved.set("Anneal.Good", TargetRole::Proof, ANNEAL_GOOD);
    let e = f_reserved.run().unwrap_err();
    assert_eq!(e.code, 1, "{e}");
    assert!(e.message.contains("is a reserved name"), "{e}");
}

#[test]
fn anneal_root_helper_alternate_rejects_transitive_sorry() {
    // Alternate realization of an exempted `Anneal.*` helper referencing
    // `sorryAx` transitively through another proof declaration must be rejected
    // even under `allow_sorry_in_proof`.
    let mut f_alt_sorry = Fixture::new(
        "prelude\nimport Expected\nimport Anneal.Good\nimport Proof.A\nimport Proof.B\n\
         import Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim :=\n  \
         (fun _ : True => And.intro rfl BitVec.and_self) Anneal.Good.helper\n",
    );
    f_alt_sorry.set("Anneal.Good", TargetRole::Proof, ANNEAL_GOOD);
    f_alt_sorry.set(
        "Proof.A",
        TargetRole::Proof,
        "prelude\nimport Anneal.Good\n\
         theorem Anneal.Good.f.induct : True := True.intro\n",
    );
    f_alt_sorry.set(
        "Proof.B",
        TargetRole::Proof,
        "prelude\nimport Anneal.Good\n\
         theorem Proof.B.hole : True := sorry\n\
         theorem Anneal.Good.f.induct : True := Proof.B.hole\n",
    );
    f_alt_sorry.request.allow_sorry_in_proof = true;
    let e_alt = f_alt_sorry.run().unwrap_err();
    assert_eq!((e_alt.code, e_alt.phase.as_str()), (1, "target-audit"), "{e_alt}");
    assert!(e_alt.message.contains("unapproved axiom sorryAx"), "{e_alt}");

    // Two-hop alternate chain: exempted helper calls `Proof.Mid` (clean in
    // `Proof.A`), while `Proof.B` provides an alternate `Proof.Mid` calling
    // `Proof.B.hole` (`sorry`).
    let mut f_two_hop = Fixture::new(
        "prelude\nimport Expected\nimport Anneal.Good\nimport Proof.A\nimport Proof.B\n\
         import Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim :=\n  \
         (fun _ : True => And.intro rfl BitVec.and_self) Anneal.Good.helper\n",
    );
    f_two_hop.set("Anneal.Good", TargetRole::Proof, ANNEAL_GOOD);
    f_two_hop.set(
        "Proof.A",
        TargetRole::Proof,
        "prelude\nimport Anneal.Good\n\
         theorem Proof.Mid : True := True.intro\n\
         theorem Anneal.Good.f.induct : True := Proof.Mid\n",
    );
    f_two_hop.set(
        "Proof.B",
        TargetRole::Proof,
        "prelude\nimport Anneal.Good\n\
         theorem Proof.B.hole : True := sorry\n\
         theorem Proof.Mid : True := Proof.B.hole\n",
    );
    f_two_hop.request.allow_sorry_in_proof = true;
    let e_two = f_two_hop.run().unwrap_err();
    assert_eq!((e_two.code, e_two.phase.as_str()), (1, "target-audit"), "{e_two}");
    assert!(e_two.message.contains("unapproved axiom sorryAx"), "{e_two}");
}

#[test]
fn rejects_init_util_ptr_primitives_in_spec_while_preserving_deriving_repr() {
    // 1. `Init.Util` pointer-identity primitives (`withPtrAddr`, `withPtrEq`,
    // `withPtrEqDecEq`, `lean_ptr_addr`) are rejected in `"spec-preflight"`.
    for (label, expr) in [
        ("withPtrAddr", "withPtrAddr p (fun _ => true) (fun _ _ => rfl) = true"),
        ("withPtrEq", "withPtrEq p p (fun _ => true) (fun _ => rfl) = true"),
        ("withPtrEqDecEq", "Decidable.decide (withPtrEqDecEq p p (fun _ => inferInstance)) = true"),
        ("lean_ptr_addr", "let lean_ptr_addr := 0; lean_ptr_addr = 0 ∧ p = p"),
    ] {
        let mut f = Fixture::new(PROOF);
        f.set(
            "Spec",
            TargetRole::Specification,
            &format!(
                "prelude\nimport Model\nimport Init.Util\n\
                 def Spec.specs (p : BitVec 8) : Prop := {expr}\n"
            ),
        );
        let err = f.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "spec-preflight"), "{label}: {err}");
        assert!(err.message.contains("disallowed identifier"), "{label}: {err}");
    }

    // 2. Non-regression for `isPanicSpecConst` and
    // `isForbiddenSpecTransitiveConst`: `deriving Repr` in a
    // `TargetRole::Specification` module (which transitively reaches
    // `Init.Data.String` helpers referencing `panicWithPosWithDecl`) continues
    // to pass both `"spec-preflight"` and `"target-audit"`.
    let mut f_repr = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_repr.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\nimport Init.Data.Repr\n\
         structure SpecTag where\n  val : Nat\n  deriving Repr, DecidableEq\n\
         def Spec.renderTag (t : SpecTag) : Std.Format := repr t\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let report = f_repr.run().unwrap();
    assert_eq!(report["replay"], true);
    assert_eq!(report["exactType"], true);
}

#[test]
fn admits_v2_module_specs_and_benign_exports_while_rejecting_specs_spoofing() {
    // 1. Positive end-to-end check across `"spec-preflight"`, `"target-audit"`,
    //    `SpecPreflight` `"target-consts"`, and `ndjson_comparator`: a `module`
    //    specification under `Specs.<crate>.<claim>` paired with a zero-TCB
    //    `Proof.Hints.<crate>.<claim>` hints module (`TargetRole::Proof`), plus
    //    a benign foundation theorem export (`export Nat (add_comm)`) passes
    //    end-to-end.
    let mut f_v2 = Fixture::new(
        "module\nprelude\npublic import Expected\nimport Proof.Hints.my_crate.my_claim\n\
         public theorem Proof.verify : Expected.claim :=\n  \
           And.intro rfl (Proof.Hints.my_crate.my_claim.specs_self Captured.program)\n",
    );
    f_v2.set(
        "Model",
        TargetRole::Model,
        "module\nprelude\npublic import Init.Data.BitVec.Basic\n\
         @[expose] public section\nnamespace Trusted.MirSemantics\n\
         structure Crate where\n  program : BitVec 8\n  specs : BitVec 8 → Prop\n\
         def UnitTheorem (c : Crate) : Prop := c.program.toNat = 7 ∧ c.specs c.program\n\
         end Trusted.MirSemantics\nend\n",
    );
    f_v2.set(
        "Captured",
        TargetRole::Capture,
        "module\nprelude\npublic import Model\n@[expose] public section\n\
         def Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n",
    );
    f_v2.request.modules.retain(|m| m.module != "Spec");
    f_v2.set(
        "Specs.my_crate.my_claim",
        TargetRole::Specification,
        "module\nprelude\npublic import Model\n@[expose] public section\n\
         namespace Specs.my_crate.my_claim\n\
         def specs (p : BitVec 8) : Prop := BitVec.and p p = p\n\
         end Specs.my_crate.my_claim\nend\n",
    );
    f_v2.set(
        "Proof.Hints.my_crate.my_claim",
        TargetRole::Proof,
        "module\nprelude\npublic import Specs.my_crate.my_claim\nimport Init.Data.BitVec.Lemmas\n\
         @[expose] public section\n\
         namespace Proof.Hints.my_crate.my_claim\n\
         theorem specs_self (p : BitVec 8) : Specs.my_crate.my_claim.specs p := by\n  \
           exact BitVec.and_self\n\
         end Proof.Hints.my_crate.my_claim\nend\n",
    );
    f_v2.request.specification_declaration = "Specs.my_crate.my_claim.specs".into();
    f_v2.set(
        "Expected",
        TargetRole::Expected,
        "module\nprelude\npublic import Model\npublic import Captured\n\
         public import Specs.my_crate.my_claim\n\
         @[expose] public section\n\
         def Expected.claim : Prop :=\n  \
           Trusted.MirSemantics.UnitTheorem\n    \
             (Trusted.MirSemantics.Crate.mk Captured.program Specs.my_crate.my_claim.specs)\n\
         end\n",
    );
    let report = f_v2.cargo_checker().run_target(&f_v2.request).unwrap();
    assert_eq!(report["replay"], true);
    assert_eq!(report["exactType"], true);

    // Proof modules may not re-use `Specs.<crate>.<claim>.Hints` under `Specs`.
    f_v2.set("Specs.my_crate.my_claim.Hints", TargetRole::Proof,
        "module\nprelude\npublic import Init.Prelude\n@[expose] public section\n\
         def Specs.my_crate.my_claim.Hints.helper : Nat := 0\nend\n");
    f_v2.reject_audit("in reserved kernel namespace Specs");

    let mut f_export = Fixture::new(PROOF);
    f_export.set("Spec", TargetRole::Specification,
        "prelude\nimport Model\nimport Init.Data.Nat.Basic\n\
         namespace MySpec\nexport Nat (add_comm)\nend MySpec\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n");
    let exp_report = f_export.cargo_checker().run_target(&f_export.request).unwrap();
    assert_eq!(exp_report["replay"], true);
    assert_eq!(exp_report["exactType"], true);

    // 2. Negative controls: non-`Specification` roles, `Spec`, and parent
    //    `Specs.<c>` modules stay out of reserved or child `Specs.*`.
    for (mod_name, role, decl_block, expected_phase, expected_msg) in [
        ("Spec", TargetRole::Specification, "namespace Specs\ndef hijack : Nat := 0\nend Specs\n",
            "spec-preflight", "cannot enter reserved namespace Specs"),
        ("Captured", TargetRole::Capture, "def Specs.hijack : Nat := 0\n",
            "target-audit", "in reserved kernel namespace Specs"),
        ("Captured", TargetRole::Capture, "namespace Specs\nexport Nat (add)\nend Specs\n",
            "target-audit", "in reserved kernel namespace Specs"),
        ("Expected", TargetRole::Expected, "def Specs.hijack : Nat := 0\n",
            "target-audit", "in reserved kernel namespace Specs"),
        ("Proof", TargetRole::Proof, "def Specs.hijack : Nat := 0\n",
            "target-audit", "in reserved kernel namespace Specs"),
    ] {
        let mut f_bad = Fixture::new(PROOF);
        let src = match role {
            TargetRole::Capture => format!(
                "prelude\nimport Model\n{decl_block}def Captured.program : BitVec 8 := BitVec.ofNat 8 7\n"
            ),
            TargetRole::Specification => format!(
                "prelude\nimport Model\n{decl_block}def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
            ),
            TargetRole::Expected => format!(
                "prelude\nimport Captured\nimport Spec\n{decl_block}\
                 def Expected.claim : Prop := Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n"
            ),
            TargetRole::Proof => format!(
                "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n{decl_block}\
                 theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n"
            ),
            TargetRole::Model => unreachable!(),
        };
        f_bad.set(mod_name, role, &src);
        let err = f_bad.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, expected_phase), "{mod_name}: {err}");
        assert!(err.message.contains(expected_msg), "{mod_name}: {err}");
    }

    let mut f_parent = Fixture::new("prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
        theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n");
    f_parent.request.modules.retain(|m| m.module != "Spec");
    f_parent.set("Specs.my_crate", TargetRole::Specification,
        "prelude\nimport Model\nnamespace Specs.my_crate.my_claim\ndef spoof : Nat := 0\nend Specs.my_crate.my_claim\n\
         def Specs.my_crate.ok : Nat := 0\n");
    f_parent.set("Specs.my_crate.my_claim", TargetRole::Specification,
        "prelude\nimport Model\ndef Specs.my_crate.my_claim.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n");
    f_parent.request.specification_declaration = "Specs.my_crate.my_claim.specs".into();
    f_parent.set("Expected", TargetRole::Expected,
        "prelude\nimport Captured\nimport Specs.my_crate.my_claim\n\
         def Expected.claim : Prop := Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Specs.my_crate.my_claim.specs)\n");
    let p_err = f_parent.cargo_checker().run_target(&f_parent.request).unwrap_err();
    assert_eq!((p_err.code, p_err.phase.as_str()), (1, "spec-preflight"), "{p_err}");
    assert!(p_err.message.contains("cannot enter reserved namespace Specs.my_crate.my_claim"), "{p_err}");

    // 3. Prefix-aliased `open ... renaming ...` + `export` and chained scoped
    //    `export` aliases must also be caught in `"spec-preflight"`.
    for (label, extra_imports, snippet, expected_msg) in [
        (
            "prefix open renaming opaque",
            "import Init.Data.Stream\n",
            "namespace Bar\nend Bar\nopen Std renaming Stream -> Bar.S\nexport Bar (S.forIn)\n",
            "disallowed opaque export target",
        ),
        (
            "scoped prefix open renaming opaque",
            "import Init.Data.Stream\n",
            "namespace Bar\nend Bar\nnamespace A\nopen Std renaming Stream -> Bar.S\nexport Bar (S.forIn)\nend A\n",
            "disallowed opaque export target",
        ),
        (
            "prefix open renaming transitive opaque",
            "import Init.Data.Format.Basic\n",
            "namespace Bar\nend Bar\nopen Std renaming Format -> Bar.F\nexport Bar (F.pretty)\n",
            "disallowed opaque export target Bar.F.pretty (resolving to Std.Format.pretty)",
        ),
        (
            "prefix open renaming forbidden sys/uv",
            "",
            "namespace Bar\nend Bar\nopen Std.Internal renaming UV -> Bar.U\nexport Bar (U.Loop.alive)\n",
            "disallowed",
        ),
    ] {
        let mut f_prefix = Fixture::new(PROOF);
        f_prefix.set(
            "Spec",
            TargetRole::Specification,
            &format!(
                "prelude\nimport Model\n{extra_imports}{snippet}\
                 def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
            ),
        );
        let err = f_prefix.run().unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "spec-preflight"), "{label}: {err}");
        assert!(err.message.contains(expected_msg), "{label}: {err}");
    }
}

#[test]
fn post_compile_target_audit_and_comparator_reject_transitive_aliases_and_child_specs_shadowing() {
    // 1. Direct `"target-audit"` coverage for `hasMoreSpecificSpecsTarget`
    //    bypassing `"spec-preflight"`: a compiled `Specs.my_crate` module
    //    declaring `Specs.my_crate.my_claim.spoof` is rejected once
    //    `Specs.my_crate.my_claim` is present in `TargetAuditRequest.modules`.
    let mut f_parent = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_parent.request.modules.retain(|m| m.module != "Spec");
    f_parent.set(
        "Specs.my_crate",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         def Specs.my_crate.my_claim.spoof : Nat := 0\n\
         def Specs.my_crate.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    f_parent.request.specification_declaration = "Specs.my_crate.specs".into();
    f_parent.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Specs.my_crate\n\
         def Expected.claim : Prop := Trusted.MirSemantics.UnitTheorem \
         (Trusted.MirSemantics.Crate.mk Captured.program Specs.my_crate.specs)\n",
    );
    let mut checker_p = f_parent.accepted_checker();

    let mut f_child = Fixture::new(
        "prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\n",
    );
    f_child.request.modules.retain(|m| m.module != "Spec");
    f_child.set(
        "Specs.my_crate.my_claim",
        TargetRole::Specification,
        "prelude\nimport Model\n\
         def Specs.my_crate.my_claim.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    f_child.request.specification_declaration = "Specs.my_crate.my_claim.specs".into();
    f_child.set(
        "Expected",
        TargetRole::Expected,
        "prelude\nimport Captured\nimport Specs.my_crate.my_claim\n\
         def Expected.claim : Prop := Trusted.MirSemantics.UnitTheorem \
         (Trusted.MirSemantics.Crate.mk Captured.program Specs.my_crate.my_claim.specs)\n",
    );
    let checker_c = f_child.accepted_checker();
    {
        let src_olean = checker_c.stage().join("lib/Specs/my_crate/my_claim.olean");
        let dest_olean = checker_p.stage().join("lib/Specs/my_crate/my_claim.olean");
        fs::create_dir_all(dest_olean.parent().unwrap()).unwrap();
        fs::copy(&src_olean, &dest_olean).unwrap();
        let mut avail = BTreeMap::new();
        avail.insert("olean", dest_olean.to_string_lossy().into_owned());
        let child_art = anneal_audit::ModuleArtifacts::from_available(
            &avail,
            "fixture",
            || "missing".into(),
        )
        .unwrap();
        let child_edges = checker_c.admitted().unwrap().graph["Specs.my_crate.my_claim"].clone();
        let parent_adm = checker_p.admitted_mut().unwrap();
        parent_adm.artifacts.insert("Specs.my_crate.my_claim".into(), child_art);
        parent_adm.graph.insert("Specs.my_crate.my_claim".into(), child_edges);
    }
    let mut merged_req = f_parent.request.clone();
    let child_mod = f_child
        .request
        .modules
        .iter()
        .find(|m| m.module == "Specs.my_crate.my_claim")
        .unwrap()
        .clone();
    merged_req.modules.push(child_mod);
    reject_inspected(&mut checker_p, merged_req, "in reserved kernel namespace Specs");

    // 2. Direct `"target-audit"` and `SpecPreflight` `"target-consts"` coverage
    //    for transitive non-theorem export dependencies when preflight is
    //    bypassed (`open Std renaming Stream -> Bar.S`, then `export Bar`).
    let mut f_bypass = Fixture::new(PROOF);
    f_bypass.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\nimport Init.Data.Stream\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    let (roles, is_module) = with_spec_preflight(&f_bypass);
    let mut checker = f_bypass.cargo_checker();
    checker.run_target(&f_bypass.request).unwrap();

    f_bypass.set(
        "Spec",
        TargetRole::Specification,
        "prelude\nimport Model\nimport Init.Data.Stream\n\
         namespace Bar\nend Bar\n\
         open Std renaming Stream -> Bar.S\nexport Bar (S.forIn)\n\
         def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    );
    for name in ["Spec", "Expected", "Proof"] {
        let m = f_bypass.request.modules.iter().find(|x| x.module == name).unwrap();
        let staged_src = checker.stage().join("ro").join(format!("{name}.lean"));
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&staged_src, fs::Permissions::from_mode(0o600));
        }
        fs::copy(&m.source, &staged_src).unwrap();
        let hdr_json = checker
            .inspect_headers(&[(name.to_string(), staged_src.clone())])
            .unwrap();
        let hdrs: cargo_anneal::PreflightResult = serde_json::from_value(hdr_json).unwrap();
        let header = hdrs.headers.into_iter().next().unwrap();
        let dest_olean = checker.stage().join("lib").join(format!("{name}.olean"));
        if dest_olean.exists() {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                let _ = fs::set_permissions(&dest_olean, fs::Permissions::from_mode(0o600));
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
    let ta_err = checker.inspect_target(&f_bypass.request).unwrap_err();
    assert_eq!((ta_err.code, ta_err.phase.as_str()), (1, "target-audit"), "{ta_err}");
    assert!(
        ta_err.message.contains("references opaque declaration")
            && ta_err.message.contains("Std.Stream.forIn.visit"),
        "{ta_err}"
    );
    let sp_err = checker.inspect_target_consts(&roles, &is_module).unwrap_err();
    assert_eq!(sp_err.code, 1, "{sp_err}");
    assert!(
        sp_err.message.contains("references opaque declaration")
            && sp_err.message.contains("Std.Stream.forIn.visit"),
        "{sp_err}"
    );
}
