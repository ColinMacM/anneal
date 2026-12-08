// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live parse-tree round-trip and negative-vector probe against
//! `TrustedBoundary`.

use std::fs;

use anneal_audit::Json;

use super::super::{Fixture, PROOF};

pub(super) fn run(spec_base: &str, vectors: &[(&str, &str, &str)]) {
    // 1. Live parse-tree round-trip probe + exhaustive check of all negative
    //    vectors against `TrustedBoundary.parseAndInspectSpecCommands` in one
    //    loaded `Init` + `Std` parser environment (~3 s total).
    let fixture = Fixture::new(PROOF);
    let mut checker = fixture.checker();
    let adm = checker.tool_admission().unwrap().clone();
    let vectors_json_path = checker.stage().join("spec_preflight_vectors.json");
    let vectors_json: Vec<Json> = vectors
        .iter()
        .map(|(label, snippet, expected)| {
            serde_json::json!([label, format!("{snippet}{spec_base}"), expected])
        })
        .collect();
    fs::write(
        &vectors_json_path,
        serde_json::to_vec(&vectors_json).unwrap(),
    )
    .unwrap();
    let struct_rec_src = "structure Spec.WithRec where\n  x : Nat :=\n    let rec sHelper (n : Nat) : Nat :=\n      match n with\n      | 0 => 0\n      | k + 1 => sHelper k\n    sHelper 2\n";
    let struct_rec_dir = checker.stage().join("struct-letrec-fixture");
    fs::create_dir_all(&struct_rec_dir).unwrap();
    let struct_rec_lean = struct_rec_dir.join("SpecWithRec.lean");
    let struct_rec_olean = struct_rec_dir.join("SpecWithRec.olean");
    fs::write(&struct_rec_lean, struct_rec_src).unwrap();
    checker
        .process(
            "compile-struct-letrec",
            &[
                "-j1".to_string(),
                "-M2048".to_string(),
                "-R".to_string(),
                struct_rec_dir.to_string_lossy().into_owned(),
                "-o".to_string(),
                struct_rec_olean.to_string_lossy().into_owned(),
                struct_rec_lean.to_string_lossy().into_owned(),
            ],
        )
        .unwrap();
    let source = format!(
        r#"

#eval do
  Lean.initSearchPath (System.FilePath.mk {:?})
  unsafe Lean.enableInitializersExecution
  let env ← Lean.importModules #[{{ module := `Init }}, {{ module := `Std }}] {{}}
    (trustLevel := 0) (plugins := #[]) (loadExts := true) (level := .private)
  let (cmdKinds, tacKinds) ← TrustedBoundary.collectSpecParserSets env
  unless cmdKinds.contains ``Lean.Parser.Command.eval &&
      cmdKinds.contains ``Lean.Parser.Command.initialize &&
      !cmdKinds.contains ``Lean.Parser.Command.declModifiers do
    throw <| IO.userError "unexpected commandLikeKinds partition"
  unless tacKinds.contains `Lean.Parser.Tactic.bvDecide &&
      tacKinds.contains `Lean.Parser.Tactic.nativeDecide &&
      tacKinds.contains `Lean.Parser.Tactic.grind &&
      tacKinds.contains `Lean.Parser.Tactic.runTac &&
      tacKinds.contains `Lean.Parser.Tactic.Conv.conv do
    throw <| IO.userError "unexpected tacticLikeKinds partition"
  let parseHasKind (src : String) (want : Lean.Name) : IO Unit := do
    let ctx := Lean.Parser.mkInputContext src "<rt>"
    let (stx, st, msgs) := Lean.Parser.parseCommand ctx {{ env := env, options := {{}} }} {{}} {{}}
    if msgs.hasErrors || st.recovering then
      throw <| IO.userError s!"parse failed for: {{src}}"
    let rec hasKind : Lean.Syntax → Bool
      | .node _ k args => k == want || args.any hasKind
      | _ => false
    unless hasKind stx do
      throw <| IO.userError s!"expected syntax kind {{want}} in: {{src}}"
  parseHasKind "def s := include_str \"foo\"" ``Lean.includeStr
  parseHasKind "def e : Nat := by_elab return 0" ``Lean.byElab
  parseHasKind "noncomputable section S" ``Lean.Parser.Command.sectionHeader
  parseHasKind "attribute [local simp] Nat.add_zero" ``Lean.Parser.Term.attrInstance
  parseHasKind "deriving instance BEq for Nat" ``Lean.Parser.Command.derivingClass
  parseHasKind "set_option maxHeartbeats 100 in def f := 1" ``Lean.Parser.Command.set_option
  parseHasKind "def f := set_option maxHeartbeats 100 in 1" ``Lean.Parser.Term.set_option
  parseHasKind "theorem t : 1 = 1 := by decide +native" `Lean.Parser.Tactic.decide
  parseHasKind "def q := `(1 + 2)" `Lean.Parser.Term.quot
  parseHasKind "def dq := `(term| 1 + 2)" `Lean.Parser.Term.dynamicQuot
  parseHasKind "def x := (#[] : Array Nat)[0]!" `«term__[_]_!»
  parseHasKind "def x : Nat := Id.run do\n  let mut i := 1\n  while i > 0 do i := i - 1\n  return i" `Lean.Parser.Term.doWhile
  parseHasKind "def x : Nat := Id.run do\n  repeat break\n  return 0" `Lean.Parser.Term.doRepeat
  parseHasKind "def x : Nat := Id.run do\n  let mut i := 0\n  repeat i := i + 1 until i > 0\n  return i" `Lean.Parser.Term.doRepeatUntil
  let raw ← IO.FS.readFile (System.FilePath.mk {:?})
  let j ← IO.ofExcept (Lean.Json.parse raw)
  let cases ← IO.ofExcept (Lean.fromJson? (α := Array (Array String)) j)
  let rootScope : TrustedBoundary.ParseScope :=
    {{ header := "", currNamespace := .anonymous, openDecls := [] }}
  for row in cases do
    let #[label, body, want] := row
      | throw <| IO.userError "malformed test vector row"
    let ctx := Lean.Parser.mkInputContext body label
    let ok ← try
      TrustedBoundary.parseAndInspectSpecCommands ctx cmdKinds tacKinds env
        [rootScope] `Spec {{}} {{}}
      pure false
    catch e =>
      let msg := e.toString
      unless msg.startsWith "policy:" && (msg.splitOn want).length > 1 do
        throw <| IO.userError s!"{{label}}: expected {{want}} in {{msg}}"
      pure true
    unless ok do
      throw <| IO.userError s!"{{label}}: unexpectedly accepted"
  -- Non-`module` specs reject `@[expose]` attributes and section modifiers.
  for (label, body, want) in #[
      ("nonmod-expose-def", "@[expose] def Spec.e : Nat := 0\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n", "unsupported attribute"),
      ("nonmod-expose-sec", "@[expose] section S\nend S\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n", "unsupported section/namespace modifier")
    ] do
    let ctx := Lean.Parser.mkInputContext body label
    let rejected ← try
      TrustedBoundary.parseAndInspectSpecCommands ctx cmdKinds tacKinds env
        [rootScope] `Spec {{}} {{}} false
      pure false
    catch e =>
      let msg := e.toString
      unless msg.startsWith "policy:" && (msg.splitOn want).length > 1 do
        throw <| IO.userError s!"{{label}}: expected {{want}} in {{msg}}"
      pure true
    unless rejected do
      throw <| IO.userError s!"{{label}}: unexpectedly accepted"
  -- `module`-mode (`isModule := true`) admits `public`, `@[expose]`,
  -- `@[expose] public section`, and `public noncomputable section`, while
  -- rejecting `meta`, `@[local expose]`, and `attribute [-expose]`.
  let modOk := #[
    "@[expose] public section\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n",
    "public noncomputable section S\ndef Spec.ncHelper : Nat := 0\nend S\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    "@[expose] public def Spec.helper (n : Nat) : Nat := n\npublic theorem Spec.thm : True := trivial\nprivate theorem Spec.privThm : True := trivial\npublic section\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n",
    "open System.Platform renaming numBits -> nb, getNumBits -> gnb\ndef Spec.okBits : Nat := nb\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    "open Std renaming HashMap -> HM, HashSet -> HS\ndef Spec.okLocal (Async : Nat) : Nat := Async\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    "export Nat (add_comm)\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    "export List (rotateLeft)\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n",
    "export System.Platform (numBits)\ndef Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
  ]
  for body in modOk do
    let ctx := Lean.Parser.mkInputContext body "mod-ok"
    TrustedBoundary.parseAndInspectSpecCommands ctx cmdKinds tacKinds env
      [rootScope] `Spec {{}} {{}} true
  -- Non-module specs may likewise export pure foundation theorems (such as
  -- `Nat.add_comm`), defs with `optParam` defaults (`List.rotateLeft`), and
  -- `System.Platform.numBits`.
  for (label, body) in #[
      ("export-nat-add-comm", "export Nat (add_comm)\ndef Spec.specs (p : Nat) : Prop := p = p\n"),
      ("export-list-rotateLeft", "export List (rotateLeft)\ndef Spec.specs (p : Nat) : Prop := p = p\n"),
      ("export-sysplat-numBits", "export System.Platform (numBits)\ndef Spec.specs (p : Nat) : Prop := p = p\n")
    ] do
    TrustedBoundary.parseAndInspectSpecCommands
      (Lean.Parser.mkInputContext body label)
      cmdKinds tacKinds env [rootScope] `Spec {{}} {{}} false
  -- Individual `v2-module` specifications (`Specs.<subpath>`) may open and
  -- declare solely beneath their own `Specs.<subpath>` namespace prefix,
  -- while bare `Specs` and cross-claim `Specs.*` hijack/alias forms fail.
  let v2ModOk :=
    "@[expose] public section\nnamespace Specs.my_crate.my_claim\n" ++
    "def specs (p : Nat) : Prop := p = p\n" ++
    "namespace Helper\ndef sub : Nat := 0\nend Helper\n" ++
    "end Specs.my_crate.my_claim\n" ++
    "def Specs.my_crate.my_claim.extra : Nat := 1\nend\n"
  TrustedBoundary.parseAndInspectSpecCommands
    (Lean.Parser.mkInputContext v2ModOk "v2-mod-ok")
    cmdKinds tacKinds env [rootScope] `Specs.my_crate.my_claim {{}} {{}} true
  let checkSpecReject (pEnv : Lean.Environment) (modName : Lean.Name)
      (isMod : Bool) (otherMods : Array Lean.Name)
      (cases : Array (String × String × String)) : IO Unit := do
    for (label, body, want) in cases do
      let rejected ← try
        TrustedBoundary.parseAndInspectSpecCommands
          (Lean.Parser.mkInputContext body label)
          cmdKinds tacKinds pEnv [rootScope] modName {{}} {{}} isMod otherMods
        pure false
      catch e =>
        let msg := e.toString
        unless msg.startsWith "policy:" && (msg.splitOn want).length > 1 do
          throw <| IO.userError s!"{{label}}: expected {{want}} in {{msg}}"
        pure true
      unless rejected do
        throw <| IO.userError s!"{{label}}: unexpectedly accepted"
  for (modName, label, body, want) in #[
      (`Specs.my_crate.my_claim, "v2-partial-ns-hijack",
        "namespace Specs\ndef hijack : Nat := 0\nend Specs\n",
        "cannot declare reserved namespace"),
      (`Specs.my_crate.my_claim, "v2-other-ns-hijack",
        "namespace Specs.other_crate\nend Specs.other_crate\n",
        "cannot enter reserved namespace"),
      (`Specs.my_crate.my_claim, "v2-dotted-hijack",
        "def Specs.hijack : Nat := 0\n",
        "cannot declare reserved namespace"),
      (`Specs.my_crate.my_claim, "v2-sibling-claim-hijack",
        "namespace Specs.my_crate\ndef other_claim : Nat := 0\nend Specs.my_crate\n",
        "cannot declare reserved namespace"),
      (`Specs.my_crate.my_claim, "v2-specs-export-alias",
        "namespace Specs.my_crate.my_claim\nexport Nat (add_comm)\nend Specs.my_crate.my_claim\n",
        "cannot export alias reserved namespace Specs"),
      (`Specs, "bare-specs-mod",
        "namespace Specs\ndef hijack : Nat := 0\nend Specs\n",
        "cannot enter reserved namespace Specs"),
      (`Specs.my_crate.my_claim, "v2-anon-inst-hijack",
        "namespace Specs.my_crate\ninstance : Inhabited Nat := ⟨0⟩\nend Specs.my_crate\n",
        "cannot declare in reserved namespace Specs.my_crate"),
      (`Specs.my_crate.my_claim, "v2-anc-deriving-hijack",
        "structure OK where x : Nat\nnamespace Specs.my_crate\nderiving instance BEq for OK\nend Specs.my_crate\n",
        "cannot declare in reserved namespace Specs.my_crate"),
      (`Spec, "export-open-renaming-opaque",
        "namespace Bar\ndef ok : Nat := 0\nend Bar\nopen String renaming hash → Bar.strHash\nexport Bar (strHash)\n",
        "disallowed opaque export target Bar.strHash (resolving to String.hash)"),
      (`Spec, "export-list-lex-autoparam", "export List (lex)\n",
        "referencing autoParam in specification"),
      (`Spec, "export-direct-optparam", "export Init.Prelude (optParam)\n",
        "disallowed export alias optParam in specification"),
      (`Spec, "export-unsafe-array-map", "export Array (mapMUnsafe)\n",
        "disallowed unsafe export target Array.mapMUnsafe"),
      (`Spec, "export-transitive-iter-partial", "export Nat (toSuperDigits)\n",
        "disallowed opaque export target Nat.toSuperDigits referencing Nat.toSuperDigitsAux"),
      (`Spec, "export-float-cbrt-opaque", "export Float (cbrt)\n",
        "disallowed opaque export target Float.cbrt")
    ] do
    checkSpecReject env modName true #[] #[(label, body, want)]
  let childMods : Array Lean.Name := #[`Specs.my_crate, `Specs.my_crate.my_claim]
  checkSpecReject env `Specs.my_crate true childMods #[
    ("v2-parent-enter-child", "namespace Specs.my_crate.my_claim\nend Specs.my_crate.my_claim\n",
      "cannot enter reserved namespace Specs.my_crate.my_claim"),
    ("v2-parent-decl-child", "namespace Specs.my_crate\ndef my_claim : Nat := 0\nend Specs.my_crate\n",
      "cannot declare reserved namespace Specs.my_crate.my_claim"),
    ("v2-parent-decl-in-child", "namespace Specs.my_crate\ndef my_claim.helper : Nat := 0\nend Specs.my_crate\n",
      "cannot declare in reserved namespace Specs.my_crate.my_claim")]
  let addSyn (e : Lean.Environment) (d : Lean.Declaration) : IO Lean.Environment :=
    match e.addDeclCore 0 0 d none false with
    | .ok next => pure next
    | .error _ => throw <| IO.userError "synthetic addDeclCore failed"
  let synEnv ← [
    Lean.Declaration.axiomDecl {{
      name := `SynEx.ax
      levelParams := []
      type := Lean.mkConst `Nat
      isUnsafe := false
    }},
    Lean.Declaration.opaqueDecl {{
      name := `SynEx.opq
      levelParams := []
      type := Lean.mkConst `Nat
      value := Lean.mkNatLit 0
      isUnsafe := false
    }},
    Lean.Declaration.defnDecl {{
      name := `SynEx.uns
      levelParams := []
      type := Lean.mkConst `Nat
      value := Lean.mkNatLit 0
      hints := .abbrev
      safety := .«unsafe»
    }},
    Lean.Declaration.defnDecl {{
      name := `SynEx.wrapAx
      levelParams := []
      type := Lean.mkConst `Nat
      value := Lean.mkConst `SynEx.ax
      hints := .abbrev
      safety := .safe
    }},
    Lean.Declaration.defnDecl {{
      name := `SynEx.wrapOpq
      levelParams := []
      type := Lean.mkConst `Nat
      value := Lean.mkConst `SynEx.opq
      hints := .abbrev
      safety := .safe
    }},
    Lean.Declaration.defnDecl {{
      name := `SynEx.wrapDbg
      levelParams := []
      type := Lean.mkConst `Nat
      value := Lean.mkApp3 (Lean.mkConst `dbgTraceIfShared [Lean.Level.zero])
        (Lean.mkConst `Nat) (Lean.mkStrLit "x") (Lean.mkNatLit 0)
      hints := .abbrev
      safety := .safe
    }}
  ].foldlM addSyn env
  checkSpecReject synEnv `Spec false #[] #[
    ("syn-direct-axiom", "export SynEx (ax)\n", "disallowed axiom export target SynEx.ax"),
    ("syn-direct-unsafe", "export SynEx (uns)\n", "disallowed unsafe export target SynEx.uns"),
    ("syn-trans-axiom", "export SynEx (wrapAx)\n", "disallowed axiom export target SynEx.wrapAx referencing SynEx.ax"),
    ("syn-trans-opaque", "export SynEx (wrapOpq)\n", "disallowed opaque export target SynEx.wrapOpq referencing SynEx.opq"),
    ("syn-trans-dbg", "export SynEx (wrapDbg)\n", "disallowed export target SynEx.wrapDbg referencing dbgTraceIfShared")]
  -- Verify `collectCommandSpecDecls` collects `let rec` helpers inside
  -- `structure` and `class` default field initializers as optional `def`s
  -- matching Lean's `<StructName>.<letId>` prefix, and confirm against the
  -- compiled `SpecWithRec.olean` that Lean emits `Spec.WithRec.sHelper.match_1`.
  let (compiledStructMd, _) ← Lean.readModuleData (System.FilePath.mk {:?})
  unless compiledStructMd.constNames.contains `Spec.WithRec.sHelper.match_1 do
    throw <| IO.userError
      s!"expected SpecWithRec.olean to contain Spec.WithRec.sHelper.match_1, got: {{compiledStructMd.constNames}}"
  let structRecSrc :=
    "structure Spec.WithRec where\n  x : Nat :=\n    let rec sHelper (n : Nat) : Nat :=\n      match n with\n      | 0 => 0\n      | k + 1 => sHelper k\n    sHelper 2\n" ++
    "class Spec.ClsRec where\n  y : Nat :=\n    let rec cHelper (n : Nat) : Nat := n\n    cHelper 0\n"
  let structDecls ← TrustedBoundary.parseAndInspectSpecCommandsDecls
    (Lean.Parser.mkInputContext structRecSrc "struct-letrec")
    cmdKinds tacKinds env [rootScope] `Spec {{}} {{}} false
  let hasStructHelper := structDecls.any fun d =>
    (d.getObjValAs? String "name").toOption == some "Spec.WithRec.sHelper" &&
    (d.getObjValAs? Bool "isOptional").toOption == some true
  let hasClassHelper := structDecls.any fun d =>
    (d.getObjValAs? String "name").toOption == some "Spec.ClsRec.cHelper" &&
    (d.getObjValAs? Bool "isOptional").toOption == some true
  unless hasStructHelper && hasClassHelper do
    throw <| IO.userError s!"missing structure/class default let rec decls: {{structDecls}}"
  for (label, body, want) in #[
      ("mod-meta-sec", "meta section S\nend S\n", "unsupported section/namespace modifier"),
      ("mod-public-meta-sec", "public meta section S\nend S\n", "unsupported section/namespace modifier"),
      ("mod-meta-def", "meta def Spec.m : Nat := 0\n", "unsupported declaration modifier"),
      ("mod-public-meta-def", "public meta def Spec.m : Nat := 0\n", "unsupported declaration modifier"),
      ("mod-local-expose", "@[local expose] public def f : Nat := 0\n", "unsupported attribute"),
      ("mod-erase-expose", "attribute [-expose] Nat.add\n", "unsupported attribute removal")
    ] do
    let ctx := Lean.Parser.mkInputContext body label
    let rejected ← try
      TrustedBoundary.parseAndInspectSpecCommands ctx cmdKinds tacKinds env
        [rootScope] `Spec {{}} {{}} true
      pure false
    catch e =>
      let msg := e.toString
      unless msg.startsWith "policy:" && (msg.splitOn want).length > 1 do
        throw <| IO.userError s!"{{label}}: expected {{want}} in {{msg}}"
      pure true
    unless rejected do
      throw <| IO.userError s!"{{label}}: unexpectedly accepted"
"#,
        adm.prefix.to_string_lossy(),
        vectors_json_path.to_string_lossy(),
        struct_rec_olean.to_string_lossy()
    );
    crate::run_trusted_boundary_probe(
        &mut checker,
        "spec-preflight-roundtrip",
        "SpecPreflightRoundTrip.lean",
        &source,
    );
}
