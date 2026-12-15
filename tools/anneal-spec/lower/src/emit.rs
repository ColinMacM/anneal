// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deterministic `Spec.lean`, `spec_span_map.json`, and
//! `spec-surface.golden.json` emission over
//! `Trusted.Framework.MirEnvelopeSpec`.
//!
//! `Spec.lean` carries no Rust line or column information, so reformatting
//! the Rust source leaves its bytes (and every proof cache keyed on them)
//! unchanged. Source positions live only in the sideband span map.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::Span;
use serde_json::{json, Value};

use crate::{
    ast::{mangle_slug, PureFn, SpecFn, StructId, StructTable, Ty},
    check::{lean_ident, LoweredFn, Uses, INT, VAL},
    closure::{
        render_spec_closure_golden, CapturedBodySummary, CapturedProgramSummary, CapturedSignature,
        ClosureDecl, ClosureEntry, Scope,
    },
    diag::SourceMap,
    safety_docs, Format, LowerError, Source,
};

const LICENSE_HEADER: &[&str] = &[
    "-- Copyright 2026 The Fuchsia Authors",
    "--",
    "-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0",
    "-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT",
    "-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.",
    "-- This file may not be copied, modified, or distributed except according to",
    "-- those terms.",
];

const DOWNSTREAM_GAP_TAGS: &[&str] = &[
    "unverifiedDownstream(rustc_mir_opt)",
    "unverifiedDownstream(llvm_codegen)",
    "unverifiedDownstream(linker)",
    "unverifiedDownstream(microarch_timing)",
];

/// The generated outputs of one specification unit.
pub struct Lowered {
    /// The Lean specification module.
    pub spec_lean: String,
    /// Pretty-printed `spec_span_map.json`, ending in a newline; empty for a
    /// span-free `Format::V2Module` lowering.
    pub span_map: String,
    /// Pretty-printed `spec-surface.golden.json`, ending in a newline; empty
    /// for `Format::V2Specs` (which emits `SpecsV2`, not `MirEnvelopeSpec`).
    pub spec_closure: String,
    /// Where a `Format::V2Module` lowering's module goes, relative to the
    /// output directory (`Specs/<crate>/<claim>.lean`); `None` for
    /// `Format::V1` and `Format::V2Specs`.
    pub module_path: Option<String>,
    /// Non-fatal diagnostics (for example, `/// # Safety` doc-comment drift
    /// when `--safety-docs=warn` is selected).
    pub warnings: Vec<LowerError>,
    /// Zero-TCB `Hints.lean` (`TargetRole::Proof`) when `--hint-span-map` is
    /// provided; `None` otherwise (`Spec.lean` stays 100% hint-free).
    pub hints_lean: Option<String>,
    /// Output path for `hints_lean` relative to the output directory
    /// (`Specs/<crate>/<claim>/Hints.lean` for `Format::V2Module`, or
    /// `Hints.lean` for `Format::V1`/`Format::V2Specs`); `None` when
    /// `hints_lean` is `None`.
    pub hints_path: Option<String>,
}

impl Lowered {
    /// The files to write, as paths relative to the output directory and
    /// their contents.
    pub fn outputs(&self) -> Vec<(&str, &str)> {
        let mut out = match &self.module_path {
            None if self.spec_closure.is_empty() => {
                vec![
                    ("Spec.lean", self.spec_lean.as_str()),
                    ("spec_span_map.json", self.span_map.as_str()),
                ]
            }
            None => vec![
                ("Spec.lean", self.spec_lean.as_str()),
                ("spec_span_map.json", self.span_map.as_str()),
                ("spec-surface.golden.json", self.spec_closure.as_str()),
            ],
            Some(path) => {
                vec![
                    (path.as_str(), self.spec_lean.as_str()),
                    ("spec-surface.golden.json", self.spec_closure.as_str()),
                ]
            }
        };
        if let Some(hints) = &self.hints_lean {
            let path = self.hints_path.as_deref().unwrap_or("Hints.lean");
            out.push((path, hints.as_str()));
        }
        out
    }
}

struct Writer<'a> {
    text: String,
    line: usize,
    entries: Vec<Value>,
    decls: Vec<ClosureDecl>,
    sources: &'a [Source],
    namespace: &'a str,
    /// Whether to record Rust provenance in `entries`.
    spans: bool,
}

impl Writer<'_> {
    fn push(&mut self, s: &str) {
        self.text.push_str(s);
        self.text.push('\n');
        self.line += s.matches('\n').count() + 1;
    }

    /// Emits a generated runtime declaration without a Rust span.
    fn runtime_def(&mut self, name: &str, decl: &str) {
        self.push(decl);
        self.decls.push(ClosureDecl { name: name.to_string(), kind: "def" });
    }

    /// Emits `decl` (one or more lines), records it in `decls`, and records
    /// its Rust provenance in `span_map` when enabled.
    fn decl(&mut self, name: &str, decl: &str, file: usize, span: Span) {
        let start = self.line;
        self.push(decl);
        self.decls.push(ClosureDecl { name: name.to_string(), kind: "def" });
        if !self.spans {
            return;
        }
        let src = &self.sources[file];
        let s = SourceMap::new(&src.text).span(span);
        self.entries.push(json!({
            "lean_decl": format!("{}.{name}", self.namespace),
            "lean_line_start": start,
            "lean_line_end": self.line - 1,
            "rust": {
                "file": src.label,
                "start_byte": s.start_byte,
                "end_byte": s.end_byte,
                "lo_line": s.lo_line,
                "lo_col": s.lo_col,
                "hi_line": s.hi_line,
                "hi_col": s.hi_col,
            },
        }));
    }
}

/// The Lean type of a helper parameter or result. Later binder types and the
/// result type are in scope of earlier parameters, so these come from
/// `check`'s capture-checked names (see `check::INT`).
fn lean_ty(t: Ty) -> &'static str {
    match t {
        Ty::Bool => "Prop",
        Ty::Unit | Ty::Never | Ty::Struct(_) => VAL,
        Ty::Int(_) | Ty::Math => INT,
    }
}

fn lean_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Text for a doc comment. Lean block comments nest, so both `/-` and `-/`
/// are defused; otherwise user-derived text could close the comment and
/// inject commands.
fn doc_text(s: &str) -> String {
    s.replace("/-", "/ -").replace("-/", "- /")
}

/// Renders `text` (already defused by `doc_text`) as a `/-- ... -/` doc
/// comment that wraps at 80 columns. Words are split only at spaces outside
/// backtick code spans, so a code span is never broken across lines. A word
/// wider than 80 columns gets a line of its own. The closing `-/` is attached
/// to the last word, so it never sits alone on a line.
fn doc_comment(text: &str) -> String {
    const WIDTH: usize = 80;
    let mut words = vec![String::from("/--")];
    let mut word = String::new();
    let mut in_code = false;
    for c in text.chars() {
        if c == '`' {
            in_code = !in_code;
        }
        if c == ' ' && !in_code {
            if !word.is_empty() {
                words.push(std::mem::take(&mut word));
            }
        } else {
            word.push(c);
        }
    }
    if !word.is_empty() {
        words.push(word);
    }
    // Keep the closing `-/` on the same line as the last word.
    let last = words.last_mut().expect("starts with `/--`");
    last.push_str(" -/");
    let mut out = String::new();
    let mut col = 0;
    for w in words {
        let n = w.chars().count();
        if col > 0 && col + 1 + n > WIDTH {
            out.push('\n');
            col = 0;
        } else if col > 0 {
            out.push(' ');
            col += 1;
        }
        out.push_str(&w);
        col += n;
    }
    out
}

pub(crate) fn has_struct_sig(f: &SpecFn) -> bool {
    f.params.iter().any(|p| p.ty.is_struct()) || f.ret.is_struct()
}

pub(crate) fn mir_ty(t: Ty) -> String {
    match t {
        Ty::Bool => ".bool".into(),
        Ty::Unit => ".unit".into(),
        Ty::Never => ".never".into(),
        Ty::Int(t) => {
            let width = if t.pointer_sized {
                ".isize"
            } else {
                match t.bits {
                    8 => ".i8",
                    16 => ".i16",
                    32 => ".i32",
                    64 => ".i64",
                    128 => ".i128",
                    _ => unreachable!("unsupported integer bit width {}", t.bits),
                }
            };
            format!(".int {width} {}", t.signed)
        }
        Ty::Struct(_) => {
            unreachable!("struct signature must use captured layout or structural predicate")
        }
        Ty::Math => unreachable!("`math` is not a function signature type"),
    }
}

fn mir_signature_record(f: &SpecFn, captured: Option<&CapturedSignature>) -> String {
    if has_struct_sig(f) {
        let sig =
            captured.expect("struct signature under `v1`/`v2-module` requires Profile v2 capture");
        return format!(
            "{{ isUnsafe := {}, abi := .rust, params := [{}], ret := {} }}",
            f.is_unsafe,
            sig.params_lean.join(", "),
            sig.ret_lean
        );
    }
    let params: Vec<String> = f.params.iter().map(|p| mir_ty(p.ty)).collect();
    format!(
        "{{ isUnsafe := {}, abi := .rust, params := [{}], ret := {} }}",
        f.is_unsafe,
        params.join(", "),
        mir_ty(f.ret)
    )
}

fn captured_mir_signature_record(b: &CapturedBodySummary, sig: &CapturedSignature) -> String {
    format!(
        "{{ isUnsafe := {}, abi := .rust, params := [{}], ret := {} }}",
        b.is_unsafe,
        sig.params_lean.join(", "),
        sig.ret_lean
    )
}

fn signature(f: &SpecFn, structs: &StructTable) -> String {
    let params: Vec<String> =
        f.params.iter().map(|p| format!("{}: {}", p.name, p.ty.describe_with(structs))).collect();
    let unsafety = if f.is_unsafe { "unsafe " } else { "" };
    format!("{unsafety}fn {}({}) -> {}", f.path, params.join(", "), f.ret.describe_with(structs))
}

const SPEC_INT_DEF: &str = "\
/-- Mathematical value of an integer `Val` (`0` for any other value, which a\n\
well-typed argument or return value never is). -/\n\
noncomputable def specInt : Val → Int\n  \
| .scalar _s__anneal => scalarAsInt _s__anneal\n  \
| _ => 0";

const SPEC_NAT_DEF: &str = "\
/-- Mathematical value of an unsigned integer `Val` as `Nat` (`0` for any\n\
other or negative value, which a well-typed unsigned argument never is). -/\n\
noncomputable def specNat : Val → Nat\n  \
| .scalar _s__anneal => (scalarAsInt _s__anneal).toNat\n  \
| _ => 0";

const SPEC_BOOL_DEF: &str = "\
/-- Payload of a `bool` `Val` (`false` for any other value, which a\n\
well-typed argument or return value never is). -/\n\
noncomputable def specBool : Val → Bool\n  \
| .bool _b__anneal => _b__anneal\n  \
| _ => false";

const SPEC_ARG_DEF: &str = "\
/-- The `i`-th entry argument (`()` when absent, which `ValidEntryArgs` rules\n\
out). -/\n\
noncomputable def specArg (_q__anneal : Query) (_i__anneal : Nat) : Val :=\n  \
match Trusted.MirSemantics.getElem? _q__anneal.args _i__anneal with\n  \
| some _v__anneal => _v__anneal\n  \
| none => .unit";

const SPEC_FIELD_DEF: &str = "\
/-- The `i`-th field of a struct or tuple-struct `Val` (`()` when absent, which\n\
`ValidEntryArgsV2` rules out). -/\n\
noncomputable def specField (_v__anneal : Val) (_i__anneal : Nat) : Val :=\n  \
match _v__anneal with\n  \
| .tuple _fields__anneal =>\n    \
  match Trusted.MirSemantics.getElem? _fields__anneal _i__anneal with\n    \
  | some _f__anneal => _f__anneal\n    \
  | none => .unit\n  \
| _ => .unit";

fn emit_scalar_runtime_defs(w: &mut Writer<'_>, runtime: &Uses) {
    if runtime.val_int.get() {
        w.push("");
        w.runtime_def("specInt", SPEC_INT_DEF);
    }
    if runtime.val_nat.get() {
        w.push("");
        w.runtime_def("specNat", SPEC_NAT_DEF);
    }
    if runtime.val_bool.get() {
        w.push("");
        w.runtime_def("specBool", SPEC_BOOL_DEF);
    }
    if runtime.arg.get() {
        w.push("");
        w.runtime_def("specArg", SPEC_ARG_DEF);
    }
    if runtime.field.get() {
        w.push("");
        w.runtime_def("specField", SPEC_FIELD_DEF);
    }
}

pub(crate) fn format_hint_runtime_defs(runtime: &Uses) -> String {
    let mut out = String::new();
    for (used, def) in [
        (runtime.val_int.get(), SPEC_INT_DEF),
        (runtime.val_nat.get(), SPEC_NAT_DEF),
        (runtime.val_bool.get(), SPEC_BOOL_DEF),
        (runtime.field.get(), SPEC_FIELD_DEF),
    ] {
        if used {
            out.push('\n');
            out.push_str(def);
            out.push('\n');
        }
    }
    out
}

fn emit_reaches_done_within_v2(w: &mut Writer<'_>) {
    w.runtime_def(
        "reachesDoneWithin",
        "/-- State `s` reaches `.done out` satisfying `post out` within at most `bound`\n\
         Profile v2 MIR small steps (`StepV2`), without faulting. Bounds abstract MIR\n\
         transitions, not physical wall-clock time or hardware cycles. -/\n\
         noncomputable def reachesDoneWithin (_p__anneal : Program)\n    \
         (_post__anneal : TerminalOut → Prop) : Nat → State → Prop :=\n  \
         @Nat.rec (fun _ => State → Prop)\n    \
         (fun _ => False)\n    \
         (fun _ _ih__anneal _s__anneal =>\n      \
         (∃ _out__anneal : TerminalOut,\n        \
         StepV2 _p__anneal _s__anneal (.done _out__anneal) ∧\n        \
         _post__anneal _out__anneal) ∨\n      \
         (∃ _sNext__anneal : State,\n        \
         StepV2 _p__anneal _s__anneal (.step _sNext__anneal) ∧\n        \
         _ih__anneal _sNext__anneal))",
    );
}

fn format_pure_helper_decl(h: &PureFn, body: &str) -> String {
    let params: Vec<String> =
        h.params.iter().map(|p| format!("({} : {})", lean_ident(&p.name), lean_ty(p.ty))).collect();
    let sep = if params.is_empty() { "" } else { " " };
    format!(
        "{}\nnoncomputable def pure_{}{sep}{} : {} :=\n  {body}",
        doc_comment(&format!("`#[anneal::pure]` helper `{}`.", doc_text(&h.name))),
        h.name,
        params.join(" "),
        lean_ty(h.ret),
    )
}

pub(crate) fn format_pure_helpers(helpers: &[(&PureFn, String)]) -> String {
    let mut out = String::new();
    for (h, body) in helpers {
        out.push('\n');
        out.push_str(&format_pure_helper_decl(h, body));
        out.push('\n');
    }
    out
}

fn emit_pure_helpers(w: &mut Writer<'_>, helpers: &[(&PureFn, String)]) {
    for (h, body) in helpers {
        w.push("");
        let decl = format_pure_helper_decl(h, body);
        w.decl(&format!("pure_{}", h.name), &decl, h.file, h.span);
    }
}

#[allow(clippy::too_many_arguments)]
pub fn emit(
    sources: &[Source],
    structs: &StructTable,
    helpers: &[(&PureFn, String)],
    fns: &[(&SpecFn, LoweredFn)],
    resolved_def_ids: &[Option<usize>],
    resolved_sigs: &[Option<&CapturedSignature>],
    unannotated_safe_callees: &[(&CapturedBodySummary, &CapturedSignature)],
    external_stubs: &[(&CapturedBodySummary, &CapturedSignature)],
    capture: Option<&CapturedProgramSummary>,
    format: Format,
    scope: Scope,
    runtime: &Uses,
    namespace: &str,
    lean_module: &str,
    module_path: Option<String>,
    emit_safety_doc_metadata: bool,
) -> Lowered {
    if format == Format::V2Specs {
        return emit_v2_specs(
            sources,
            structs,
            helpers,
            fns,
            resolved_def_ids,
            resolved_sigs,
            runtime,
            namespace,
        );
    }
    let module = module_path.is_some();
    let mut w = Writer {
        text: String::new(),
        line: 1,
        entries: Vec::new(),
        decls: Vec::new(),
        sources,
        namespace,
        spans: !module,
    };
    for line in LICENSE_HEADER {
        w.push(line);
    }
    w.push("");
    w.push("-- Generated by `anneal-spec-lower` from Rust `anneal::spec` items. Do not edit;");
    w.push("-- change the Rust specification and regenerate instead.");
    if module {
        w.push("module");
        w.push("prelude");
        w.push("public import Trusted.MirSemantics");
        w.push("public import Trusted.Framework.Bridge");
        w.push("");
        w.push("@[expose] public section");
    } else {
        w.push("prelude");
        w.push("import Trusted.MirSemantics");
        w.push("import Trusted.Framework.Bridge");
    }
    w.push("");
    w.push(&format!("namespace {namespace}"));
    w.push("");
    w.push("open Trusted.MirAst Trusted.MirSemantics Trusted.Framework");

    let any_max_steps = fns.iter().any(|(_, l)| l.max_steps.is_some());
    emit_scalar_runtime_defs(&mut w, runtime);
    let is_profile_v2 = capture.is_some_and(|c| c.mir_profile_version == 2);
    if any_max_steps {
        w.push("");
        if is_profile_v2 {
            emit_reaches_done_within_v2(&mut w);
        } else {
            w.runtime_def(
                "reachesDoneWithin",
                "/-- State `s` reaches `.done out` satisfying `post out` within at most `bound`\n\
                 deterministic MIR small steps (`Step`), without faulting. Bounds abstract MIR\n\
                 transitions, not physical wall-clock time or hardware cycles. -/\n\
                 noncomputable def reachesDoneWithin (_p__anneal : Program)\n    \
                 (_post__anneal : TerminalOut → Prop) : Nat → State → Prop :=\n  \
                 @Nat.rec (fun _ => State → Prop)\n    \
                 (fun _ => False)\n    \
                 (fun _ _ih__anneal _s__anneal =>\n      \
                 (∃ _out__anneal : TerminalOut,\n        \
                 Step _p__anneal _s__anneal (.done _out__anneal) ∧\n        \
                 _post__anneal _out__anneal) ∨\n      \
                 (∃ _sNext__anneal : State,\n        \
                 Step _p__anneal _s__anneal (.step _sNext__anneal) ∧\n        \
                 _ih__anneal _sNext__anneal))",
            );
        }
        w.push("");
        w.runtime_def(
            "contractTerminalPost",
            "/-- Terminal-outcome predicate of `c : Trusted.Framework.FnContract` on entry\n\
             `q` (gating `.aborted` by `c.effects.noAbort = false`, `.unwound` by\n\
             `c.effects.noUnwind = false`, and checking `c.postReturn` on normal return). -/\n\
             noncomputable def contractTerminalPost\n    \
             (_c__anneal : Trusted.Framework.FnContract Query Val CallerMemory)\n    \
             (_q__anneal : Query) (_out__anneal : TerminalOut) : Prop :=\n  \
             match _out__anneal with\n  \
             | .returned _retOut__anneal =>\n    \
             _c__anneal.postReturn _q__anneal _retOut__anneal.ret _retOut__anneal.callerMem\n  \
             | .unwound _uwMem__anneal =>\n    \
             _c__anneal.effects.noUnwind = false ∧\n      \
             _c__anneal.postUnwind _q__anneal _uwMem__anneal\n  \
             | .aborted _abMem__anneal =>\n    \
             _c__anneal.effects.noAbort = false ∧\n      \
             _c__anneal.postAbort _q__anneal _abMem__anneal",
        );
        w.push("");
        if is_profile_v2 {
            w.runtime_def(
                "entrySatisfiesStepBound",
                "/-- Bounded-step adequacy obligation for one `MirVerifiedEntry` under Profile\n\
                 v2: the body in `p` matching `identity` and `sig` initializes cleanly and\n\
                 reaches a contract-admissible terminal outcome within `bound q` Profile v2\n\
                 MIR small steps on every valid entry `q` in `c.effectiveBehaviorPre`. -/\n\
                 noncomputable def entrySatisfiesStepBound (_p__anneal : Program)\n    \
                 (_identity__anneal : String) (_sig__anneal : MirSignature)\n    \
                 (_c__anneal : Trusted.Framework.FnContract Query Val CallerMemory)\n    \
                 (_bound__anneal : Query → Nat) : Prop :=\n  \
                 ∃ (_defId__anneal : DefId) (_body__anneal : Body),\n    \
                 Trusted.MirSemantics.getElem? _p__anneal.bodies _defId__anneal =\n      \
                 some _body__anneal ∧\n    \
                 stringBeq _body__anneal.identity _identity__anneal = true ∧\n    \
                 bodyMatchesMirSignature _body__anneal _sig__anneal = true ∧\n    \
                 ∀ _q__anneal : Query,\n      \
                 ValidEntryArgsV2 _body__anneal _q__anneal →\n      \
                 _c__anneal.effectiveBehaviorPre _body__anneal.isUnsafe _q__anneal →\n      \
                 ∃ _s0__anneal : State,\n        \
                 initStateV2 (entryProgForBody _p__anneal _defId__anneal)\n          \
                 _q__anneal = .ok _s0__anneal ∧\n        \
                 reachesDoneWithin (entryProgForBody _p__anneal _defId__anneal)\n          \
                 (contractTerminalPost _c__anneal _q__anneal)\n          \
                 (_bound__anneal _q__anneal) _s0__anneal",
            );
        } else {
            w.runtime_def(
                "entrySatisfiesStepBound",
                "/-- Bounded-step adequacy obligation for one `MirVerifiedEntry` under Profile\n\
                 v1: the body in `p` matching `identity` and `sig` initializes cleanly and\n\
                 reaches a contract-admissible terminal outcome within `bound { args := args }`\n\
                 MIR small steps on every valid entry in `c.effectiveBehaviorPre`. -/\n\
                 noncomputable def entrySatisfiesStepBound (_p__anneal : Program)\n    \
                 (_identity__anneal : String) (_sig__anneal : MirSignature)\n    \
                 (_c__anneal : Trusted.Framework.FnContract Query Val CallerMemory)\n    \
                 (_bound__anneal : Query → Nat) : Prop :=\n  \
                 ∃ (_defId__anneal : DefId) (_body__anneal : Body),\n    \
                 Trusted.MirSemantics.getElem? _p__anneal.bodies _defId__anneal =\n      \
                 some _body__anneal ∧\n    \
                 stringBeq _body__anneal.identity _identity__anneal = true ∧\n    \
                 bodyMatchesMirSignature _body__anneal _sig__anneal = true ∧\n    \
                 ∀ _args__anneal : List Val,\n      \
                 ValidEntryArgs _body__anneal _args__anneal →\n      \
                 _c__anneal.effectiveBehaviorPre _body__anneal.isUnsafe\n        \
                 { args := _args__anneal } →\n      \
                 ∃ _s0__anneal : State,\n        \
                 initState (entryProgForBody _p__anneal _defId__anneal)\n          \
                 { args := _args__anneal } = .ok _s0__anneal ∧\n        \
                 reachesDoneWithin (entryProgForBody _p__anneal _defId__anneal)\n          \
                 (contractTerminalPost _c__anneal { args := _args__anneal })\n          \
                 (_bound__anneal { args := _args__anneal }) _s0__anneal",
            );
        }
    }
    emit_pure_helpers(&mut w, helpers);

    let mut closure_entries = Vec::new();
    let mut lean_entries = Vec::new();
    let mut gap_lean_prefix = Vec::new();
    let mut gap_tags = Vec::new();

    if scope == Scope::Unit {
        gap_lean_prefix.push(".selectedUnitScope".to_string());
        gap_tags.push("selectedUnitScope".to_string());
    }
    if let Some(cap) = capture {
        if cap.mir_profile_version == 2 {
            gap_lean_prefix.push(".unbridgedSemantics \"mir_profile_v2\"".to_string());
            gap_tags.push("unbridgedSemantics(mir_profile_v2)".to_string());
            gap_lean_prefix.push(".callerMemoryThreadIsolation \"mir_profile_v2\"".to_string());
            gap_tags.push("callerMemoryThreadIsolation(mir_profile_v2)".to_string());
            if cap.bodies.iter().any(|b| b.has_raw_ptr_local) {
                gap_lean_prefix.push(".callerRawPtrAliasing \"mir_profile_v2\"".to_string());
                gap_tags.push("callerRawPtrAliasing(mir_profile_v2)".to_string());
            }
            if !external_stubs.is_empty() {
                gap_lean_prefix.push(".unverifiedDownstream \"uninspected_stub_body\"".to_string());
                gap_tags.push("unverifiedDownstream(uninspected_stub_body)".to_string());
            }
        }
    }

    for (k, (f, l)) in fns.iter().enumerate() {
        let full_id = format!("rust-path-v1::{}", f.path);
        let sig_doc = signature(f, structs);
        w.push("");
        let id = format!(
            "{}\ndef fn{k}_id : String :=\n  {}",
            doc_comment(&format!("`{}`", doc_text(&sig_doc))),
            lean_string(&full_id)
        );
        w.decl(&format!("fn{k}_id"), &id, f.file, f.sig_span);

        w.push("");
        let sig_decl = format!(
            "{}\ndef fn{k}_sig : MirSignature :=\n  {}",
            doc_comment(&format!("MIR signature of `{}`.", doc_text(&f.path))),
            mir_signature_record(f, resolved_sigs[k])
        );
        w.decl(&format!("fn{k}_sig"), &sig_decl, f.file, f.sig_span);

        let clause_span = |pick: &dyn Fn(&crate::ast::Clause) -> bool| {
            f.clauses
                .iter()
                .filter(|c| pick(&c.clause))
                .map(|c| c.span)
                .reduce(|a, b| a.join(b).unwrap_or(a))
                .unwrap_or(f.attr_span)
        };
        use crate::ast::Clause as C;
        if let Some(p) = &l.safety_pre {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_safety (_q__anneal : Query) : Prop :=\n  {p}",
                doc_comment(&format!("Caller safety obligation of `{}`.", doc_text(&f.path))),
            );
            let span = clause_span(&|c| matches!(c, C::Requires(_) | C::SafetyRequires(_)));
            w.decl(&format!("fn{k}_safety"), &decl, f.file, span);
        }
        if let Some(p) = &l.behavior_pre {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_pre (_q__anneal : Query) : Prop :=\n  {p}",
                doc_comment(&format!("Behavioral precondition of `{}`.", doc_text(&f.path))),
            );
            w.decl(
                &format!("fn{k}_pre"),
                &decl,
                f.file,
                clause_span(&|c| matches!(c, C::Requires(_))),
            );
        }
        if let Some(p) = &l.post {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_post (_q__anneal : Query) (_ret__anneal : Val)\n    \
                 (_mem__anneal : CallerMemory) : Prop :=\n  {p}",
                doc_comment(&format!("Normal-return postcondition of `{}`.", doc_text(&f.path))),
            );
            w.decl(
                &format!("fn{k}_post"),
                &decl,
                f.file,
                clause_span(&|c| matches!(c, C::Ensures { .. })),
            );
        }
        if let Some(ms) = &l.max_steps {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_max_steps (_q__anneal : Query) : Nat :=\n  {ms}",
                doc_comment(&format!(
                    "Deterministic MIR small-step bound of `{}` (abstract `Step` transitions, \
                     not physical wall-clock time).",
                    doc_text(&f.path)
                )),
            );
            w.decl(
                &format!("fn{k}_max_steps"),
                &decl,
                f.file,
                clause_span(&|c| matches!(c, C::MaxSteps(_))),
            );
        }
        let mut fields = Vec::new();
        if l.safety_pre.is_some() {
            fields.push(format!("  safetyPre := fn{k}_safety"));
        }
        if l.behavior_pre.is_some() {
            fields.push(format!("  behaviorPre := fn{k}_pre"));
        }
        if l.post.is_some() {
            fields.push(format!("  postReturn := fn{k}_post"));
        }
        fields.push(format!(
            "  effects := {{ terminates := {}, noUnwind := {}, noAbort := true }}",
            l.terminates, l.no_unwind
        ));
        w.push("");
        let decl = format!(
            "noncomputable def fn{k}_contract :\n    \
             Trusted.Framework.FnContract Query Val CallerMemory := {{\n{}\n}}",
            fields.join("\n")
        );
        w.decl(&format!("fn{k}_contract"), &decl, f.file, f.attr_span);

        let require_inhabited = f.vacuous_ok.is_none();
        if let Some(reason) = &f.vacuous_ok {
            let reason = reason.split_whitespace().collect::<Vec<_>>().join(" ");
            gap_lean_prefix.push(format!(".waivedInhabitation fn{k}_id"));
            gap_tags.push(format!("waivedInhabitation({full_id})"));
            lean_entries.push((
                Some(format!("    -- vacuous_ok: {reason}")),
                format!(
                    "    {{ identity := fn{k}_id, sig := fn{k}_sig, contract := fn{k}_contract, \
                     requireInhabited := false }}"
                ),
            ));
        } else {
            lean_entries.push((
                None,
                format!(
                    "    {{ identity := fn{k}_id, sig := fn{k}_sig, contract := fn{k}_contract }}"
                ),
            ));
        }

        let (safety_clauses, safety_doc) = if emit_safety_doc_metadata {
            let clauses = safety_docs::safety_requires_clauses_with(f, structs);
            let doc = safety_docs::render_safety_doc_comment(&clauses);
            (clauses, doc)
        } else {
            (Vec::new(), None)
        };
        closure_entries.push(ClosureEntry {
            identity: full_id,
            signature: sig_doc,
            is_unsafe: f.is_unsafe,
            safety_pre: l.safety_pre.clone(),
            behavior_pre: l.behavior_pre.clone(),
            post_return: l.post.clone(),
            max_steps: l.max_steps.clone(),
            terminates: l.terminates,
            no_unwind: l.no_unwind,
            no_abort: true,
            require_inhabited,
            safety_clauses,
            safety_doc,
        });
    }

    for (m, (callee, sig)) in unannotated_safe_callees.iter().enumerate() {
        let sig_str = captured_mir_signature_record(callee, sig);
        let short_path = callee.identity.strip_prefix("rust-path-v1::").unwrap_or(&callee.identity);
        w.push("");
        w.runtime_def(
            &format!("callee{m}_id"),
            &format!(
                "{}\ndef callee{m}_id : String :=\n  {}",
                doc_comment(&format!(
                    "Unannotated safe callee `{}` (default UB-freedom entry).",
                    doc_text(short_path)
                )),
                lean_string(&callee.identity),
            ),
        );
        w.push("");
        w.runtime_def(
            &format!("callee{m}_sig"),
            &format!(
                "{}\ndef callee{m}_sig : MirSignature :=\n  {sig_str}",
                doc_comment(&format!("Captured MIR signature of `{}`.", doc_text(short_path))),
            ),
        );
        w.push("");
        w.runtime_def(
            &format!("callee{m}_contract"),
            &format!(
                "noncomputable def callee{m}_contract :\n    \
                 Trusted.Framework.FnContract Query Val CallerMemory := {{\n  \
                 effects := {{ terminates := false, noUnwind := false, noAbort := false }}\n}}"
            ),
        );
        lean_entries.push((
            None,
            format!(
                "    {{ identity := callee{m}_id, sig := callee{m}_sig, \
                 contract := callee{m}_contract }}"
            ),
        ));
        closure_entries.push(ClosureEntry {
            identity: callee.identity.clone(),
            signature: format!("fn {short_path}"),
            is_unsafe: false,
            safety_pre: None,
            behavior_pre: None,
            post_return: None,
            max_steps: None,
            terminates: false,
            no_unwind: false,
            no_abort: false,
            require_inhabited: true,
            safety_clauses: Vec::new(),
            safety_doc: None,
        });
    }

    let mut lean_stubs = Vec::new();
    let mut closure_stubs = Vec::new();
    for (s, (stub, sig)) in external_stubs.iter().enumerate() {
        let sig_str = captured_mir_signature_record(stub, sig);
        let short_path = stub.identity.strip_prefix("rust-path-v1::").unwrap_or(&stub.identity);
        w.push("");
        w.runtime_def(
            &format!("stub{s}_id"),
            &format!(
                "{}\ndef stub{s}_id : String :=\n  {}",
                doc_comment(&format!(
                    "Assumed external stub `{}` (`isExternal = true`).",
                    doc_text(short_path)
                )),
                lean_string(&stub.identity),
            ),
        );
        w.push("");
        w.runtime_def(
            &format!("stub{s}_sig"),
            &format!(
                "{}\ndef stub{s}_sig : MirSignature :=\n  {sig_str}",
                doc_comment(&format!(
                    "Captured MIR signature of assumed stub `{}`.",
                    doc_text(short_path)
                )),
            ),
        );
        w.push("");
        w.runtime_def(
            &format!("stub{s}_contract"),
            &format!(
                "noncomputable def stub{s}_contract :\n    \
                 Trusted.Framework.FnContract Query Val CallerMemory := {{\n  \
                 effects := {{ terminates := false, noUnwind := false, noAbort := false }}\n}}"
            ),
        );
        gap_lean_prefix.push(format!(".assumedExternalCallee stub{s}_id"));
        gap_tags.push(format!("assumedExternalCallee({})", stub.identity));
        lean_stubs.push(format!(
            "    {{ identity := stub{s}_id, sig := stub{s}_sig, contract := stub{s}_contract }}"
        ));
        closure_stubs.push(stub.identity.clone());
    }

    let is_v2 = capture.is_some_and(|c| c.mir_profile_version == 2);
    if is_v2 {
        gap_tags.push("panicRuntimeAbstraction(mir_profile_v2)".to_string());
    }
    for tag in DOWNSTREAM_GAP_TAGS {
        gap_tags.push((*tag).to_string());
    }

    let any_terminates = closure_entries.iter().any(|e| e.terminates);
    let (claim_shapes_lean, claim_shapes_tags): (&str, &[&str]) = if any_terminates {
        ("[.forallSafety, .termination]", &["forallSafety", "termination"])
    } else {
        ("[.forallSafety]", &["forallSafety"])
    };

    let base_model_gaps_lean =
        if is_v2 { "mirProfileV2ModelGaps" } else { "defaultMirDownstreamGaps" };
    let gaps_lean = if gap_lean_prefix.is_empty() {
        base_model_gaps_lean.to_string()
    } else {
        format!("{} :: {base_model_gaps_lean}", gap_lean_prefix.join(" :: "))
    };

    let mut formatted_entries = Vec::new();
    let total_entries = lean_entries.len();
    for (idx, (comment, item)) in lean_entries.into_iter().enumerate() {
        let sep = if idx + 1 == total_entries { "" } else { "," };
        if let Some(c) = comment {
            formatted_entries.push(c);
        }
        formatted_entries.push(format!("{item}{sep}"));
    }

    let mut spec_fields = vec![format!("  entries := [\n{}\n  ]", formatted_entries.join("\n"))];
    if !lean_stubs.is_empty() {
        spec_fields.push(format!("  stubs := [\n{}\n  ]", lean_stubs.join(",\n")));
    }
    spec_fields.push(format!("  claimShapes := {claim_shapes_lean}"));
    spec_fields.push(format!("  gaps := {gaps_lean}"));
    spec_fields.push("  laws := []".to_string());
    if any_max_steps {
        let mut step_items = Vec::new();
        for (k, (_, l)) in fns.iter().enumerate() {
            if l.max_steps.is_some() {
                step_items.push(format!(
                    "    entrySatisfiesStepBound _p__anneal fn{k}_id fn{k}_sig fn{k}_contract \
                     fn{k}_max_steps"
                ));
            }
        }
        spec_fields
            .push(format!("  stepBounds := fun _p__anneal => [\n{}\n  ]", step_items.join(",\n")));
    }

    w.push("");
    w.runtime_def(
        "specs",
        &format!("noncomputable def specs : MirEnvelopeSpec := {{\n{}\n}}", spec_fields.join("\n")),
    );
    w.push("");
    w.push(&format!("end {namespace}"));
    if module {
        w.push("");
        w.push("end");
    }

    let spec_closure = render_spec_closure_golden(
        lean_module,
        &w.text,
        &w.decls,
        &closure_entries,
        &closure_stubs,
        claim_shapes_tags,
        &gap_tags,
        any_max_steps,
    );

    if module {
        return Lowered {
            spec_lean: w.text,
            span_map: String::new(),
            spec_closure,
            module_path,
            warnings: Vec::new(),
            hints_lean: None,
            hints_path: None,
        };
    }
    let map = json!({
        "schema_version": 1,
        "columns": "1-based Unicode scalar values",
        "entries": w.entries,
    });
    let mut span_map = serde_json::to_string_pretty(&map).expect("span map serializes");
    span_map.push('\n');
    Lowered {
        spec_lean: w.text,
        span_map,
        spec_closure,
        module_path,
        warnings: Vec::new(),
        hints_lean: None,
        hints_path: None,
    }
}

fn collect_struct_deps(
    ty: Ty,
    structs: &StructTable,
    visited: &mut BTreeSet<StructId>,
    order: &mut Vec<StructId>,
) {
    if let Ty::Struct(id) = ty {
        if visited.insert(id) {
            for field in &structs.get(id).fields {
                collect_struct_deps(field.ty, structs, visited, order);
            }
            order.push(id);
        }
    }
}

/// Emits Profile v2 `SpecsV2` + `SafeContractV2` (`EffectMaskV2.noAbort` vs.
/// `{ allowAbort := true }`), signature pinning, direct `DefId` index binding
/// when `capture` resolved each item, and explicit non-vacuity obligations.
#[allow(clippy::too_many_arguments)]
fn emit_v2_specs(
    sources: &[Source],
    structs: &StructTable,
    helpers: &[(&PureFn, String)],
    fns: &[(&SpecFn, LoweredFn)],
    resolved_def_ids: &[Option<usize>],
    resolved_sigs: &[Option<&CapturedSignature>],
    runtime: &Uses,
    namespace: &str,
) -> Lowered {
    let mut w = Writer {
        text: String::new(),
        line: 1,
        entries: Vec::new(),
        decls: Vec::new(),
        sources,
        namespace,
        spans: true,
    };
    for line in LICENSE_HEADER {
        w.push(line);
    }
    w.push("");
    w.push("-- Generated by `anneal-spec-lower` from Rust `anneal::spec` items. Do not edit;");
    w.push("-- change the Rust specification and regenerate instead.");
    w.push("prelude");
    w.push("import Trusted.MirSemantics");
    w.push("");
    w.push(&format!("namespace {namespace}"));
    w.push("");
    w.push("open Trusted.MirAst Trusted.MirSemantics");

    let any_max_steps = fns.iter().any(|(_, l)| l.max_steps.is_some());
    let any_body_matches =
        fns.iter().enumerate().any(|(k, (f, _))| !has_struct_sig(f) || resolved_sigs[k].is_some());
    emit_scalar_runtime_defs(&mut w, runtime);
    if any_body_matches {
        w.push("");
        w.runtime_def(
            "bodyMatchesSpecSigV2",
            "/-- Checks that a captured Profile v2 `Body` matches the specified `isUnsafe`\n\
             flag, parameter `MirTy` list (`locals[1..=argumentCount]`), and return `MirTy`\n\
             (`locals[0]`). -/\n\
             noncomputable def bodyMatchesSpecSigV2 (_body__anneal : Body)\n    \
             (_isUnsafe__anneal : Bool) (_params__anneal : List MirTy)\n    \
             (_retTySpec__anneal : MirTy) : Prop :=\n  \
             _body__anneal.isUnsafe = _isUnsafe__anneal ∧\n  \
             Nat.beq _body__anneal.argumentCount _params__anneal.length = true ∧\n  \
             MirTy.beqList\n    \
             ((_body__anneal.locals.drop 1).take _body__anneal.argumentCount)\n    \
             _params__anneal = true ∧\n  \
             match _body__anneal.locals with\n  \
             | _retTy__anneal :: _ => MirTy.beq _retTy__anneal _retTySpec__anneal = true\n  \
             | [] => False",
        );
    }
    let mut struct_visited = BTreeSet::new();
    let mut struct_order = Vec::new();
    for (k, (f, _)) in fns.iter().enumerate() {
        if has_struct_sig(f) && resolved_sigs[k].is_none() {
            for p in &f.params {
                collect_struct_deps(p.ty, structs, &mut struct_visited, &mut struct_order);
            }
            collect_struct_deps(f.ret, structs, &mut struct_visited, &mut struct_order);
        }
    }
    let mut used_pred_names: BTreeSet<String> = BTreeSet::new();
    let mut struct_pred_names: BTreeMap<StructId, String> = BTreeMap::new();
    for id in &struct_order {
        let def = structs.get(*id);
        let base = format!("specTy_{}", mangle_slug(&def.path));
        let name = if used_pred_names.insert(base.clone()) {
            base
        } else {
            let disamb = format!("{base}_{}", id.0);
            used_pred_names.insert(disamb.clone());
            disamb
        };
        struct_pred_names.insert(*id, name);
    }
    for id in &struct_order {
        let def = structs.get(*id);
        let pred_name = &struct_pred_names[id];
        let doc = doc_comment(&format!(
            "Checks that a `MirTy` matches the field structure of struct `{}`.",
            doc_text(&def.path)
        ));
        let decl = if def.fields.is_empty() {
            format!(
                "{doc}\nnoncomputable def {pred_name} : MirTy → Bool\n  \
                 | .struct_ _ [] => true\n  \
                 | _ => false"
            )
        } else {
            let binders: Vec<String> =
                (0..def.fields.len()).map(|i| format!("_f{i}__anneal")).collect();
            let checks: Vec<String> = def
                .fields
                .iter()
                .enumerate()
                .map(|(i, field)| match field.ty {
                    Ty::Struct(inner) => format!("{} _f{i}__anneal", struct_pred_names[&inner]),
                    other => format!("MirTy.beq _f{i}__anneal ({})", mir_ty(other)),
                })
                .collect();
            format!(
                "{doc}\nnoncomputable def {pred_name} : MirTy → Bool\n  \
                 | .struct_ _ [{}] =>\n    {}\n  \
                 | _ => false",
                binders.join(", "),
                checks.join(" && ")
            )
        };
        w.push("");
        w.runtime_def(pred_name, &decl);
    }
    if any_max_steps {
        w.push("");
        emit_reaches_done_within_v2(&mut w);
        w.push("");
        w.runtime_def(
            "bodySatisfiesSafeStepBoundV2",
            "/-- Bounded-step adequacy obligation for one `SafeContractV2` under Profile\n\
             v2: `body` at `defId` in `p` initializes cleanly and reaches a\n\
             contract-admissible terminal outcome within `bound q` Profile v2 MIR small\n\
             steps (`StepV2`) on every valid entry `q` in `contract.behaviorPre`. -/\n\
             noncomputable def bodySatisfiesSafeStepBoundV2 (_p__anneal : Program)\n    \
             (_defId__anneal : DefId) (_body__anneal : Body)\n    \
             (_contract__anneal : SafeContractV2)\n    \
             (_bound__anneal : Query → Nat) : Prop :=\n  \
             Trusted.MirSemantics.getElem? _p__anneal.bodies _defId__anneal =\n    \
             some _body__anneal ∧\n  \
             ∀ _q__anneal : Query,\n    \
             ValidEntryArgsV2 _body__anneal _q__anneal →\n    \
             _contract__anneal.behaviorPre _q__anneal →\n    \
             ∃ _s0__anneal : State,\n      \
             initStateV2 (entryProgForBody _p__anneal _defId__anneal)\n        \
             _q__anneal = .ok _s0__anneal ∧\n      \
             reachesDoneWithin (entryProgForBody _p__anneal _defId__anneal)\n        \
             (_contract__anneal.post _q__anneal)\n        \
             (_bound__anneal _q__anneal) _s0__anneal",
        );
    }

    emit_pure_helpers(&mut w, helpers);

    let mut safety_dispatch = Vec::new();
    let mut obligations = Vec::new();

    for (k, ((f, l), &resolved_def_id)) in fns.iter().zip(resolved_def_ids.iter()).enumerate() {
        let full_id = format!("rust-path-v1::{}", f.path);
        let sig_doc = signature(f, structs);
        w.push("");
        let id = format!(
            "{}\ndef fn{k}_id : String :=\n  {}",
            doc_comment(&format!("`{}`", doc_text(&sig_doc))),
            lean_string(&full_id)
        );
        w.decl(&format!("fn{k}_id"), &id, f.file, f.sig_span);

        if let Some(def_id) = resolved_def_id {
            w.push("");
            let def_id_decl = format!(
                "{}\ndef fn{k}_defId : DefId :=\n  {def_id}",
                doc_comment(&format!(
                    "Resolved `DefId` index of `{}` in `Captured.program.bodies`.",
                    doc_text(&f.path)
                )),
            );
            w.decl(&format!("fn{k}_defId"), &def_id_decl, f.file, f.sig_span);
        }

        let clause_span = |pick: &dyn Fn(&crate::ast::Clause) -> bool| {
            f.clauses
                .iter()
                .filter(|c| pick(&c.clause))
                .map(|c| c.span)
                .reduce(|a, b| a.join(b).unwrap_or(a))
                .unwrap_or(f.attr_span)
        };
        use crate::ast::Clause as C;
        if let Some(p) = &l.safety_pre {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_safety (_q__anneal : Query) : Prop :=\n  {p}",
                doc_comment(&format!("Caller safety obligation of `{}`.", doc_text(&f.path))),
            );
            let span = clause_span(&|c| matches!(c, C::Requires(_) | C::SafetyRequires(_)));
            w.decl(&format!("fn{k}_safety"), &decl, f.file, span);
            safety_dispatch.push(k);
        }
        // For `unsafe fn`, `check::lower_fn` already conjoins `requires` into
        // `l.safety_pre` and `fn{k}_contract.behaviorPre` binds `fn{k}_safety`,
        // so emitting `fn{k}_pre` would leave a dead declaration.
        if !f.is_unsafe {
            if let Some(p) = &l.behavior_pre {
                w.push("");
                let decl = format!(
                    "{}\nnoncomputable def fn{k}_pre (_q__anneal : Query) : Prop :=\n  {p}",
                    doc_comment(&format!("Behavioral precondition of `{}`.", doc_text(&f.path))),
                );
                w.decl(
                    &format!("fn{k}_pre"),
                    &decl,
                    f.file,
                    clause_span(&|c| matches!(c, C::Requires(_))),
                );
            }
        }
        if let Some(p) = &l.post {
            w.push("");
            let body = if l.uses_post_out {
                format!("let _ret__anneal : Val := _out__anneal.ret\n  {p}")
            } else {
                p.clone()
            };
            let decl = format!(
                "{}\nnoncomputable def fn{k}_post (_q__anneal : Query) (_out__anneal : Out) : \
                 Prop :=\n  {body}",
                doc_comment(&format!("Normal-return postcondition of `{}`.", doc_text(&f.path))),
            );
            w.decl(
                &format!("fn{k}_post"),
                &decl,
                f.file,
                clause_span(&|c| matches!(c, C::Ensures { .. })),
            );
        }
        if let Some(ms) = &l.max_steps {
            w.push("");
            let decl = format!(
                "{}\nnoncomputable def fn{k}_max_steps (_q__anneal : Query) : Nat :=\n  {ms}",
                doc_comment(&format!(
                    "Deterministic MIR small-step bound of `{}` (abstract `StepV2` transitions, \
                     not physical wall-clock time).",
                    doc_text(&f.path)
                )),
            );
            w.decl(
                &format!("fn{k}_max_steps"),
                &decl,
                f.file,
                clause_span(&|c| matches!(c, C::MaxSteps(_))),
            );
        }

        let behavior_pre_expr = if f.is_unsafe && l.safety_pre.is_some() {
            format!("fn{k}_safety")
        } else if !f.is_unsafe && l.behavior_pre.is_some() {
            format!("fn{k}_pre")
        } else {
            "fun _ => True".to_string()
        };
        let effects_expr = match (l.no_unwind, l.allow_abort) {
            (true, false) => "EffectMaskV2.noAbort",
            (true, true) => "{ allowAbort := true }",
            (false, false) => "{ noUnwind := false, allowAbort := false }",
            (false, true) => "{ noUnwind := false, allowAbort := true }",
        };
        let post_unwind_line = if !l.no_unwind { "\n  postUnwind := fun _ _ => True" } else { "" };
        let post_abort_expr = if l.allow_abort { "fun _ _ => True" } else { "fun _ _ => False" };
        let post_return_expr =
            if l.post.is_some() { format!("fn{k}_post") } else { "fun _ _ => True".to_string() };

        w.push("");
        let contract_decl = format!(
            "{}\nnoncomputable def fn{k}_contract : SafeContractV2 := {{\n  \
             behaviorPre := {behavior_pre_expr}\n  \
             effects := {effects_expr}\n  \
             postReturn := {post_return_expr}{post_unwind_line}\n  \
             postAbort := {post_abort_expr}\n}}",
            doc_comment(&format!("Profile v2 `SafeContractV2` for `{}`.", doc_text(&f.path))),
        );
        w.decl(&format!("fn{k}_contract"), &contract_decl, f.file, f.attr_span);

        let require_inhabited = f.vacuous_ok.is_none();
        if require_inhabited {
            w.push("");
            let non_vac_decl = format!(
                "{}\nnoncomputable def fn{k}_nonVacuous (_body__anneal : Body) : Prop :=\n  \
                 ∃ _q__anneal : Query,\n    \
                 ValidEntryArgsV2 _body__anneal _q__anneal ∧\n    \
                 fn{k}_contract.behaviorPre _q__anneal",
                doc_comment(&format!(
                    "Explicit non-vacuity obligation for `{}`: some valid Profile v2 entry \
                     satisfies `fn{k}_contract.behaviorPre`.",
                    doc_text(&f.path)
                )),
            );
            w.decl(&format!("fn{k}_nonVacuous"), &non_vac_decl, f.file, f.attr_span);
        } else if let Some(reason) = &f.vacuous_ok {
            let reason = reason.split_whitespace().collect::<Vec<_>>().join(" ");
            w.push("");
            w.push(&format!("-- vacuous_ok: {reason}"));
        }

        let def_id_expr = if resolved_def_id.is_some() {
            format!("fn{k}_defId")
        } else {
            "_defId__anneal".to_string()
        };
        let sig_check = if has_struct_sig(f) && resolved_sigs[k].is_none() {
            let mut pat_parts = vec!["_retTy__anneal".to_string()];
            let mut ty_checks = Vec::new();
            let check_one = |var: &str, ty: Ty| -> String {
                match ty {
                    Ty::Struct(id) => format!("{} {var} = true", struct_pred_names[&id]),
                    other => format!("MirTy.beq {var} ({}) = true", mir_ty(other)),
                }
            };
            ty_checks.push(check_one("_retTy__anneal", f.ret));
            for (i, p) in f.params.iter().enumerate() {
                let var = format!("_p{i}__anneal");
                pat_parts.push(var.clone());
                ty_checks.push(check_one(&var, p.ty));
            }
            pat_parts.push("_".to_string());
            let sig_matches_decl = format!(
                "{}\nnoncomputable def fn{k}_sigMatches (_body__anneal : Body) : Prop :=\n  \
                 _body__anneal.isUnsafe = {} ∧\n  \
                 Nat.beq _body__anneal.argumentCount {} = true ∧\n  \
                 match _body__anneal.locals with\n  \
                 | {} =>\n    {}\n  \
                 | _ => False",
                doc_comment(&format!(
                    "Checks that a captured Profile v2 `Body` matches the signature structure of \
                     `{}`.",
                    doc_text(&f.path)
                )),
                f.is_unsafe,
                f.params.len(),
                pat_parts.join(" :: "),
                ty_checks.join(" ∧\n    "),
            );
            w.push("");
            w.decl(&format!("fn{k}_sigMatches"), &sig_matches_decl, f.file, f.sig_span);
            format!("fn{k}_sigMatches _body__anneal")
        } else {
            let (sig_params, sig_ret) = if has_struct_sig(f) {
                let cap_sig = resolved_sigs[k].expect("checked above");
                (cap_sig.params_lean.clone(), cap_sig.ret_lean.clone())
            } else {
                (f.params.iter().map(|p| mir_ty(p.ty)).collect(), mir_ty(f.ret))
            };
            format!(
                "bodyMatchesSpecSigV2 _body__anneal {} [{}] ({sig_ret})",
                f.is_unsafe,
                sig_params.join(", ")
            )
        };
        let mut checks = vec![
            format!("_body__anneal.identity = fn{k}_id"),
            sig_check,
            format!(
                "BodySatisfiesSafeContractV2 _p__anneal {def_id_expr} _body__anneal \
                 fn{k}_contract"
            ),
        ];
        if l.max_steps.is_some() {
            checks.push(format!(
                "bodySatisfiesSafeStepBoundV2 _p__anneal {def_id_expr} _body__anneal \
                 fn{k}_contract fn{k}_max_steps"
            ));
        } else if l.terminates {
            checks.push(format!(
                "(∀ _q__anneal : Query, ValidEntryArgsV2 _body__anneal _q__anneal → \
                 fn{k}_contract.behaviorPre _q__anneal → \
                 ¬ DivergesV2 (entryProgForBody _p__anneal {def_id_expr}) _q__anneal)"
            ));
        }
        if require_inhabited {
            checks.push(format!("fn{k}_nonVacuous _body__anneal"));
        }

        w.push("");
        let ob_decl = if resolved_def_id.is_some() {
            format!(
                "{}\nnoncomputable def fn{k}_obligation (_p__anneal : Program) : Prop :=\n  \
                 match Trusted.MirSemantics.getElem? _p__anneal.bodies fn{k}_defId with\n  \
                 | none => False\n  \
                 | some _body__anneal =>\n    {}",
                doc_comment(&format!(
                    "Profile v2 `SafeContractV2` obligation for `{}` pinned directly by `DefId`.",
                    doc_text(&f.path)
                )),
                checks.join(" ∧\n    "),
            )
        } else {
            format!(
                "{}\nnoncomputable def fn{k}_obligation (_p__anneal : Program) : Prop :=\n  \
                 ∃ (_defId__anneal : DefId) (_body__anneal : Body),\n    \
                 Trusted.MirSemantics.getElem? _p__anneal.bodies _defId__anneal =\n      \
                 some _body__anneal ∧\n    {}",
                doc_comment(&format!(
                    "Profile v2 `SafeContractV2` obligation for `{}`.",
                    doc_text(&f.path)
                )),
                checks.join(" ∧\n    "),
            )
        };
        w.decl(&format!("fn{k}_obligation"), &ob_decl, f.file, f.attr_span);
        obligations.push(format!("fn{k}_obligation _p__anneal"));
    }

    let safety_field = if safety_dispatch.is_empty() {
        "fun _ _ => True".to_string()
    } else {
        let mut expr = "True".to_string();
        for (depth, &k) in safety_dispatch.iter().enumerate().rev() {
            let indent = "  ".repeat(depth + 1);
            expr = format!(
                "(match stringBeq _id__anneal fn{k}_id with\n\
                 {indent}| true => fn{k}_safety _q__anneal\n\
                 {indent}| false => {expr})"
            );
        }
        w.push("");
        w.runtime_def(
            "safety",
            &format!(
                "{}\n\
                 noncomputable def safety (_id__anneal : String) (_q__anneal : Query) : Prop :=\n  \
                 {expr}",
                doc_comment("Caller safety preconditions indexed by canonical item identity."),
            ),
        );
        "safety".to_string()
    };

    w.push("");
    w.runtime_def(
        "property",
        &format!(
            "{}\nnoncomputable def property (_p__anneal : Program) : Prop :=\n  {}",
            doc_comment(
                "Program-wide Profile v2 `SafeContractV2` conjunction over all specified items."
            ),
            obligations.join(" ∧\n  ")
        ),
    );

    w.push("");
    w.runtime_def(
        "specs",
        &format!(
            "noncomputable def specs : SpecsV2 := {{\n  \
             safety := {safety_field}\n  \
             property := property\n}}"
        ),
    );
    w.push("");
    w.push(&format!("end {namespace}"));

    let map = json!({
        "schema_version": 1,
        "columns": "1-based Unicode scalar values",
        "entries": w.entries,
    });
    let mut span_map = serde_json::to_string_pretty(&map).expect("span map serializes");
    span_map.push('\n');
    Lowered {
        spec_lean: w.text,
        span_map,
        spec_closure: String::new(),
        module_path: None,
        warnings: Vec::new(),
        hints_lean: None,
        hints_path: None,
    }
}
