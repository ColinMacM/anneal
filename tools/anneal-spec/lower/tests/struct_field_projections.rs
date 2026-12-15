// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit and integration tests for file-local struct and tuple-struct types and
//! field projections (`x.field`, `x.0`, nested projections) in
//! `anneal-spec-lower`.

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    closure::parse_capture_json,
    emit_checks::{emit_checks, EmitChecksOptions},
    lower_with, Format, Lowered, Options, PanicStrategy, SafetyDocsPolicy, Scope, Source,
};
use serde_json::json;

fn src(text: &str) -> [Source; 1] {
    [Source { label: "src/lib.rs".into(), text: text.into(), module: Vec::new() }]
}

fn v2_opts() -> Options {
    Options { format: Format::V2Specs, panic: PanicStrategy::Abort, ..Options::default() }
}

fn lower_ok(text: &str, opts: &Options) -> Lowered {
    let sources = src(text);
    lower_with(&sources, opts).unwrap_or_else(|errs| {
        let rendered: String = errs.iter().map(|e| e.render(&sources)).collect();
        panic!("expected lowering to succeed, got:\n{rendered}")
    })
}

fn expect_err(text: &str, opts: &Options, expected_code: &str, expected_substr: &str) -> String {
    let sources = src(text);
    let Err(errs) = lower_with(&sources, opts) else {
        panic!("expected {expected_code}, but lowering succeeded for:\n{text}");
    };
    let matched = errs.iter().find(|e| e.diag.code == expected_code).unwrap_or_else(|| {
        let rendered: String = errs.iter().map(|e| e.render(&sources)).collect();
        panic!("expected {expected_code}, got:\n{rendered}");
    });
    let rendered = matched.render(&sources);
    assert!(
        rendered.contains(expected_substr),
        "expected `{expected_substr}` in {expected_code}:\n{rendered}"
    );
    rendered
}

fn assert_doc_comments_fit_80_cols(spec_lean: &str) {
    let mut in_doc = false;
    for (idx, line) in spec_lean.lines().enumerate() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("/--") {
            in_doc = true;
        }
        if in_doc {
            let width = line.chars().count();
            assert!(
                width <= 80,
                "doc comment line {} exceeds 80 columns ({width} chars): `{line}`",
                idx + 1
            );
            if line.contains("-/") {
                in_doc = false;
            }
        }
    }
}

#[test]
fn named_and_tuple_structs_lower_deterministically_in_v2_specs() {
    let code = r#"
struct Foo {
    a: u32,
    b: u64,
    flag: bool,
    unit: (),
}

struct Pair(u32, u64);

struct Wrapper(usize);

struct UnitStruct;

struct EmptyBraced {}

struct EmptyTuple();

#[cfg_attr(anneal, anneal::spec(
    requires(f.flag && f.unit == () && f.a <= 100u32),
    ensures(|ret| ret == f.a.wrapping_add(1) && math(f.b) >= 0),
))]
pub fn inspect_foo(f: Foo) -> u32 {
    f.a.wrapping_add(1)
}

#[cfg_attr(anneal, anneal::spec(
    requires(p.0 < 10u32 && w.0 > 0usize),
    ensures(|ret| ret.0 == p.0 && ret.1 == p.1 && ret == p),
))]
pub fn echo_pair(p: Pair, w: Wrapper) -> Pair {
    let _ = w;
    p
}

#[cfg_attr(anneal, anneal::spec(
    ensures(|ret| ret == u),
))]
pub fn echo_units(u: UnitStruct, _b: EmptyBraced, _t: EmptyTuple) -> UnitStruct {
    u
}
"#;
    let out = lower_ok(code, &v2_opts());
    let lean = &out.spec_lean;

    assert_doc_comments_fit_80_cols(lean);

    // Every selected function uses struct signatures without `--capture-json`,
    // so `bodyMatchesSpecSigV2` must not be emitted as an unused binding.
    assert!(
        !lean.contains("def bodyMatchesSpecSigV2"),
        "expected unused `bodyMatchesSpecSigV2` to be omitted:\n{lean}"
    );
    assert!(
        lean.contains("noncomputable def specField (_v__anneal : Val) (_i__anneal : Nat) : Val :="),
        "{lean}"
    );
    assert!(lean.contains("noncomputable def specTy_Foo : MirTy → Bool"), "{lean}");
    assert!(
        lean.contains(
            "| .struct_ _ [_f0__anneal, _f1__anneal, _f2__anneal, _f3__anneal] =>\n    \
             MirTy.beq _f0__anneal (.int .i32 false) && \
             MirTy.beq _f1__anneal (.int .i64 false) && \
             MirTy.beq _f2__anneal (.bool) && \
             MirTy.beq _f3__anneal (.unit)"
        ),
        "{lean}"
    );
    assert!(lean.contains("noncomputable def specTy_Pair : MirTy → Bool"), "{lean}");
    assert!(lean.contains("noncomputable def specTy_Wrapper : MirTy → Bool"), "{lean}");
    assert!(
        lean.contains(
            "noncomputable def specTy_UnitStruct : MirTy → Bool\n  | .struct_ _ [] => true"
        ),
        "{lean}"
    );
    assert!(
        lean.contains("noncomputable def fn0_sigMatches (_body__anneal : Body) : Prop :="),
        "{lean}"
    );
    assert!(lean.contains("specTy_Pair _retTy__anneal = true"), "{lean}");
    assert!(lean.contains("specTy_Foo _p0__anneal = true"), "{lean}");
    assert!(lean.contains("(specBool (specField (specArg _q__anneal 0) 2) = true)"), "{lean}");
    assert!(lean.contains("(specInt (specField (specArg _q__anneal 0) 0))"), "{lean}");
    assert!(lean.contains("(specInt (specField _ret__anneal 0))"), "{lean}");
    assert!(lean.contains("(_ret__anneal = (specArg _q__anneal 0))"), "{lean}");

    // Reformatting the Rust source leaves `Spec.lean` byte-identical.
    let reformatted = format!("\n\n{}\n\n", code.replace("    ", "        "));
    let out2 = lower_ok(&reformatted, &v2_opts());
    assert_eq!(out.spec_lean, out2.spec_lean);
}

#[test]
fn nested_and_mixed_projections_respect_topological_order() {
    // Declare outer structs before inner structs to verify order independence.
    let code = r#"
struct Outer {
    pair: MidPair,
    meta: Meta,
}

struct MidPair(Inner, u8);

struct Inner {
    val: u32,
}

struct Meta(bool, ());

struct DeepTuple(MidTuple);
struct MidTuple(LeafTuple);
struct LeafTuple(u16, u32, u64);

#[cfg_attr(anneal, anneal::spec(
    requires(o.meta.0 && o.pair.0.val < 100u32 && t.0.0.2 == 7u64),
    ensures(|ret|
        ret == (if o.meta.0 { o } else { o }).pair.0.val
        && math(o.pair.1) == math(o.pair.1)
    ),
))]
pub fn nested_read(o: Outer, t: DeepTuple) -> u32 {
    let _ = t;
    o.pair.0.val
}
"#;
    let out = lower_ok(code, &v2_opts());
    let lean = &out.spec_lean;
    assert_doc_comments_fit_80_cols(lean);

    // Topological order: `Inner` before `MidPair`, `MidPair` and `Meta` before
    // `Outer`; `LeafTuple` before `MidTuple` before `DeepTuple`.
    let pos_inner = lean.find("def specTy_Inner").expect("specTy_Inner");
    let pos_mid_pair = lean.find("def specTy_MidPair").expect("specTy_MidPair");
    let pos_meta = lean.find("def specTy_Meta").expect("specTy_Meta");
    let pos_outer = lean.find("def specTy_Outer").expect("specTy_Outer");
    assert!(pos_inner < pos_mid_pair, "Inner must precede MidPair:\n{lean}");
    assert!(pos_mid_pair < pos_outer, "MidPair must precede Outer:\n{lean}");
    assert!(pos_meta < pos_outer, "Meta must precede Outer:\n{lean}");

    let pos_leaf = lean.find("def specTy_LeafTuple").expect("specTy_LeafTuple");
    let pos_mid_t = lean.find("def specTy_MidTuple").expect("specTy_MidTuple");
    let pos_deep = lean.find("def specTy_DeepTuple").expect("specTy_DeepTuple");
    assert!(pos_leaf < pos_mid_t && pos_mid_t < pos_deep, "{lean}");

    // Deep named + tuple projections and triple-chained `.0.0.2`.
    assert!(
        lean.contains("(specInt (specField (specField (specField (specArg _q__anneal 0) 0) 0) 0))"),
        "expected `o.pair.0.val` lowering:\n{lean}"
    );
    assert!(
        lean.contains("(specInt (specField (specField (specField (specArg _q__anneal 1) 0) 0) 2))"),
        "expected `t.0.0.2` lowering:\n{lean}"
    );
}

#[test]
fn zerocopy_dst_layout_impl_modules_use_aliases_and_external_spec_parity() {
    let inline = r#"
pub struct DstLayout {
    pub align: usize,
    pub size: usize,
}

pub trait LayoutExt {
    fn padded_size(self) -> usize;
    fn identity(self) -> Self;
}

impl LayoutExt for DstLayout {
    #[cfg_attr(anneal, anneal::spec(
        requires(self.align.is_power_of_two() && self.size <= 1024usize),
        ensures(|ret| ret >= self.size && ret.is_multiple_of(self.align)),
    ))]
    fn padded_size(self) -> usize {
        self.size
    }

    #[cfg_attr(anneal, anneal::spec(
        ensures(|ret| ret == self && ret.align == self.align && ret.size == self.size),
    ))]
    fn identity(self) -> Self {
        self
    }
}

impl DstLayout {
    #[cfg_attr(anneal, anneal::spec(
        target = "DstLayout::align_val",
        ensures(|ret| ret == self.align),
    ))]
    pub fn align_val(self) -> usize {
        self.align
    }
}
"#;

    let external = r#"
pub struct DstLayout {
    pub align: usize,
    pub size: usize,
}

anneal::external_spec! {
    impl LayoutExt for DstLayout {
        #[anneal::spec(
            requires(self.align.is_power_of_two() && self.size <= 1024usize),
            ensures(|ret| ret >= self.size && ret.is_multiple_of(self.align)),
        )]
        fn padded_size(self) -> usize;

        #[anneal::spec(
            ensures(|ret| ret == self && ret.align == self.align && ret.size == self.size),
        )]
        fn identity(self) -> Self;
    }

    #[anneal::spec(
        target = "DstLayout::align_val",
        ensures(|ret| ret == self.align),
    )]
    fn align_val(self: DstLayout) -> usize;
}
"#;
    // Check inline lowering succeeds and exercises `self` / `Self`.
    let out_inline = lower_ok(inline, &v2_opts());
    assert!(out_inline.spec_lean.contains("rust-path-v1::<DstLayout as LayoutExt>::identity"));
    assert!(out_inline.spec_lean.contains("rust-path-v1::<DstLayout as LayoutExt>::padded_size"));
    assert!(out_inline.spec_lean.contains("rust-path-v1::DstLayout::align_val"));

    // Verify `external_spec!` lowers identically on trait impl methods.
    let ext_trait_only = external
        .split("    #[anneal::spec(\n        target = \"DstLayout::align_val\"")
        .next()
        .unwrap();
    let ext_trait_src = format!("{ext_trait_only}\n}}\n");
    let inline_opts = Options {
        targets: vec![
            "<DstLayout as LayoutExt>::identity".into(),
            "<DstLayout as LayoutExt>::padded_size".into(),
        ],
        ..v2_opts()
    };
    let out_inline_trait = lower_ok(inline, &inline_opts);
    let out_ext_trait = lower_ok(&ext_trait_src, &inline_opts);
    assert_eq!(out_inline_trait.spec_lean, out_ext_trait.spec_lean);

    // Inline submodules resolve a struct through an import of its name, an
    // `as` alias, or its path.
    let mod_code = r#"
struct RootPair(u32, u64);

mod inner {
    use super::RootPair as AliasPair;

    pub struct Local {
        pub p: AliasPair,
    }

    #[cfg_attr(anneal, anneal::spec(
        ensures(|ret| ret == x.p.0),
    ))]
    pub fn read_alias(x: Local) -> u32 {
        x.p.0
    }
}

mod named_mod {
    use super::RootPair;

    #[cfg_attr(anneal, anneal::spec(
        ensures(|ret| ret == p.1),
    ))]
    pub fn read_named(p: RootPair) -> u64 {
        p.1
    }

    #[cfg_attr(anneal, anneal::spec(
        ensures(|ret| ret == x.p.0),
    ))]
    pub fn read_sibling(x: super::inner::Local) -> u32 {
        x.p.0
    }
}
"#;
    let out_mod = lower_ok(mod_code, &v2_opts());
    assert!(out_mod.spec_lean.contains("specTy_RootPair"));
    assert!(out_mod.spec_lean.contains("specTy_inner__Local"));
}

#[test]
fn struct_names_resolve_only_through_definitions_and_named_imports() {
    // A glob import is never consulted: here `rustc` reads `Pair` as
    // `crate::other::Pair`, since `a::Pair` is private to `a`, and the two
    // may order their fields differently.
    let private_behind_glob = r#"
mod a {
    struct Pair {
        x: u32,
        y: u32,
    }
}
use a::*;
use crate::other::*;

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == p.x)))]
pub fn first(p: Pair) -> u32 {
    p.x
}
"#;
    let rendered = expect_err(
        private_behind_glob,
        &v2_opts(),
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "type `Pair` is not supported",
    );
    assert!(rendered.contains("never through a glob import"), "{rendered}");
    assert!(rendered.contains("src/lib.rs:12:"), "{rendered}");

    // Not even a glob of an enclosing module, whose items a macro in the
    // importing module could shadow unseen.
    let parent_glob = r#"
struct RootPair(u32, u64);

mod glob_mod {
    use super::*;

    #[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == p.1)))]
    pub fn read_glob(p: RootPair) -> u64 {
        p.1
    }
}
"#;
    expect_err(parent_glob, &v2_opts(), "E_ANNEAL_UNSUPPORTED_TYPE", "use path::RootPair;");

    // A field under `#[cfg(..)]` moves the fields after it.
    let gated_field = r#"
pub struct Header {
    #[cfg(feature = "wide")]
    pub pad: u32,
    pub len: u32,
}

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == h.len)))]
pub fn len(h: Header) -> u32 {
    h.len
}
"#;
    let rendered = expect_err(
        gated_field,
        &v2_opts(),
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "struct `Header` has a field under `#[cfg(..)]`",
    );
    assert!(rendered.contains("src/lib.rs:3:"), "{rendered}");

    // So does one that `cfg_attr` gates, but not one that it only documents.
    let cfg_attr_field = gated_field
        .replace("#[cfg(feature = \"wide\")]", "#[cfg_attr(docsrs, cfg(feature = \"wide\"))]");
    expect_err(
        &cfg_attr_field,
        &v2_opts(),
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "field under `#[cfg(..)]`",
    );
    let documented_field = gated_field
        .replace("#[cfg(feature = \"wide\")]", "#[cfg_attr(docsrs, doc(cfg(feature = \"wide\")))]");
    let out = lower_ok(&documented_field, &v2_opts());
    assert!(out.spec_lean.contains("(specInt (specField (specArg _q__anneal 0) 1))"));

    // A definition, an import, or an enclosing module under `#[cfg(..)]`
    // names a struct in some configurations only.
    let gated_struct = r#"
#[cfg(target_pointer_width = "64")]
pub struct Word(u64);

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == w.0)))]
pub fn get(w: Word) -> u64 {
    w.0
}
"#;
    expect_err(
        gated_struct,
        &v2_opts(),
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "struct `Word` is defined under `#[cfg(..)]`",
    );
    let gated_module = r#"
#[cfg(unix)]
mod imp {
    pub struct Word(pub u64);
}

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == w.0)))]
pub fn get(w: imp::Word) -> u64 {
    w.0
}
"#;
    expect_err(
        gated_module,
        &v2_opts(),
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "struct `Word` is defined under `#[cfg(..)]`",
    );
    let gated_import = r#"
mod imp {
    pub struct Word(pub u64);
}
#[cfg(unix)]
use imp::Word;

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == w.0)))]
pub fn get(w: Word) -> u64 {
    w.0
}
"#;
    expect_err(gated_import, &v2_opts(), "E_ANNEAL_UNSUPPORTED_TYPE", "ambiguous type `Word`");

    // A `cfg_attr` that only adds a derive or a `repr` gates nothing.
    let derived = r#"
#[cfg_attr(feature = "derive", derive(Clone, Copy))]
#[cfg_attr(not(doc), repr(C))]
pub struct Word(pub u64);

#[cfg_attr(anneal, anneal::spec(ensures(|ret| ret == w.0)))]
pub fn get(w: Word) -> u64 {
    w.0
}
"#;
    let out = lower_ok(derived, &v2_opts());
    assert!(out.spec_lean.contains("specTy_Word"));
}

#[test]
fn pure_helpers_capture_resistance_let_max_steps_guards_and_safety_docs() {
    let code = r#"
struct DivCfg {
    num: u32,
    denom: u32,
    len: usize,
}

struct OuterCfg {
    inner: DivCfg,
}

#[cfg_attr(anneal, anneal::pure)]
fn get_num(c: DivCfg) -> u32 {
    c.num
}

#[cfg_attr(anneal, anneal::pure)]
fn unwrap_inner(o: OuterCfg) -> DivCfg {
    o.inner
}

// Parameter names intentionally collide with `specField` / `specInt` to verify
// capture-proof namespace qualification inside pure helper bodies.
#[cfg_attr(anneal, anneal::pure)]
fn shadow_safe(c: DivCfg, specField: u32, specInt: u32) -> u32 {
    c.num.wrapping_add(specField).wrapping_add(specInt)
}

/// # Safety
///
/// The caller must guarantee:
///
/// - `o.inner.denom != 0u32`
/// - `o.inner.denom != 0u32 && o.inner.num <= 128u32`
#[cfg_attr(anneal, anneal::spec(
    safety_requires(o.inner.denom != 0u32),
    requires(o.inner.denom != 0u32 && o.inner.num <= 128u32),
    max_steps = { let c: DivCfg = o.inner; c.len * 4 + 2 },
    ensures(|ret| {
        let c = unwrap_inner(o);
        ret == math(get_num(c) / o.inner.denom) as u32
            && shadow_safe(c, 1u32, 2u32) == c.num.wrapping_add(3)
            && o.inner.num.next_power_of_two() >= o.inner.num
            && (c.denom != 0u32 ==> math(c.num / c.denom) >= 0)
    }),
))]
pub unsafe fn guarded_div(o: OuterCfg) -> u32 {
    o.inner.num / o.inner.denom
}
"#;
    let out = lower_ok(code, &v2_opts());
    let lean = &out.spec_lean;
    assert_doc_comments_fit_80_cols(lean);

    // Pure helper bodies qualify `Spec.specField` and `Spec.specInt`.
    assert!(
        lean.contains("(Spec.specInt (Spec.specField «c» 0))"),
        "expected capture-proof qualified runtime calls in pure helpers:\n{lean}"
    );
    // `max_steps` lowers struct field projection with
    // `specNat (specField ...)`.
    assert!(
        lean.contains("(let «c» : Trusted.MirSemantics.Val := (specField (specArg _q__anneal 0) 0); ((specNat (specField «c» 2)) * (4 : Nat)))")
            || lean.contains("(specNat (specField «c» 2))"),
        "expected struct field projection in `max_steps`:\n{lean}"
    );

    // Safety doc drift on struct field projection fails closed.
    let drifted = code.replace("o.inner.denom != 0u32`", "o.inner.denom > 0u32`");
    expect_err(&drifted, &v2_opts(), "E_ANNEAL_SAFETY_DOC_MISMATCH", "does not match");
}

fn struct_capture_json(
    fn_identity: &str,
    is_unsafe: bool,
    mir_profile_version: u32,
    param_ty: serde_json::Value,
    ret_ty: serde_json::Value,
) -> String {
    json!({
        "program": {
            "scope": "unit",
            "mir_profile_version": mir_profile_version,
            "panic": "abort",
            "bodies": [{
                "identity": fn_identity,
                "is_unsafe": is_unsafe,
                "is_external": false,
                "arg_count": 1,
                "local_tys": [ret_ty, param_ty]
            }]
        }
    })
    .to_string()
}

#[test]
fn capture_json_pinning_works_across_v2_specs_v1_and_v2_module_and_rejects_mismatches() {
    let code = r#"
struct Inner {
    x: u32,
}

struct Outer {
    inner: Inner,
    tag: u8,
}

#[cfg_attr(anneal, anneal::spec(
    claim = "outer_claim",
    ensures(|ret| ret == o.inner.x),
))]
pub fn read_outer(o: Outer) -> u32 {
    o.inner.x
}
"#;
    let inner_ty = json!({
        "kind": "struct",
        "layout": { "id": 10, "size": 4, "align_log2": 2, "field_offsets": [0] },
        "fields": [{ "kind": "int", "width": "i32", "signed": false }]
    });
    let outer_ty = json!({
        "kind": "struct",
        "layout": { "id": 11, "size": 8, "align_log2": 2, "field_offsets": [0, 4] },
        "fields": [
            inner_ty,
            { "kind": "int", "width": "i8", "signed": false }
        ]
    });
    let u32_ty = json!({ "kind": "int", "width": "i32", "signed": false });

    let cap_str = struct_capture_json("read_outer", false, 2, outer_ty.clone(), u32_ty.clone());
    let cap = parse_capture_json(&cap_str).expect("valid capture json");

    // 1. `--format v2-specs` with `--capture-json` pins exact `StructLayout`
    //    and `fn0_defId`, omitting `specTy_*` and `fn0_sigMatches`.
    let out_v2 = lower_ok(
        code,
        &Options {
            format: Format::V2Specs,
            panic: PanicStrategy::Abort,
            scope: Scope::Unit,
            capture: Some(cap.clone()),
            ..Options::default()
        },
    );
    assert_doc_comments_fit_80_cols(&out_v2.spec_lean);
    assert!(out_v2.spec_lean.contains("def fn0_defId : DefId :=\n  0"), "{}", out_v2.spec_lean);
    assert!(
        out_v2.spec_lean.contains(
            "bodyMatchesSpecSigV2 _body__anneal false \
             [.struct_ (StructLayout.mk 11 8 2 [0, 4]) \
             [.struct_ (StructLayout.mk 10 4 2 [0]) [.int .i32 false], .int .i8 false]] \
             (.int .i32 false)"
        ),
        "{}",
        out_v2.spec_lean
    );
    assert!(!out_v2.spec_lean.contains("specTy_Outer"), "{}", out_v2.spec_lean);
    assert!(!out_v2.spec_lean.contains("fn0_sigMatches"), "{}", out_v2.spec_lean);

    // 2. `--format v1` with Profile v2 `--capture-json` pins exact `fn0_sig`.
    let out_v1 = lower_ok(
        code,
        &Options {
            format: Format::V1,
            scope: Scope::Unit,
            capture: Some(cap.clone()),
            ..Options::default()
        },
    );
    assert!(
        out_v1.spec_lean.contains(
            "params := [.struct_ (StructLayout.mk 11 8 2 [0, 4]) \
             [.struct_ (StructLayout.mk 10 4 2 [0]) [.int .i32 false], .int .i8 false]]"
        ),
        "{}",
        out_v1.spec_lean
    );
    assert!(out_v1.spec_closure.contains("fn read_outer(o: Outer) -> u32"));

    // 3. `--format v2-module` with Profile v2 `--capture-json` pins exact
    //    `fn0_sig`.
    let out_mod = lower_ok(
        code,
        &Options {
            format: Format::V2Module,
            crate_slug: Some("demo".into()),
            claim: Some("outer_claim".into()),
            scope: Scope::Unit,
            capture: Some(cap),
            ..Options::default()
        },
    );
    assert!(out_mod.spec_lean.contains("StructLayout.mk 11 8 2 [0, 4]"), "{}", out_mod.spec_lean);

    // 4. `--format v1` and `--format v2-module` without `--capture-json` fail
    //    closed (cannot guess `StructLayout`).
    expect_err(code, &Options::default(), "E_ANNEAL_UNSUPPORTED_TYPE", "requires Profile v2");
    expect_err(
        code,
        &Options {
            format: Format::V2Module,
            crate_slug: Some("demo".into()),
            claim: Some("outer_claim".into()),
            ..Options::default()
        },
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "requires Profile v2",
    );

    // 5. `--format v1` with Profile v1 (`mir_profile_version = 1`) capture
    //    fails closed.
    let v1_cap_str = struct_capture_json("read_outer", false, 1, outer_ty.clone(), u32_ty.clone());
    let v1_cap = parse_capture_json(&v1_cap_str).expect("valid v1 capture");
    expect_err(
        code,
        &Options { format: Format::V1, capture: Some(v1_cap), ..Options::default() },
        "E_ANNEAL_UNSUPPORTED_TYPE",
        "mir_profile_version",
    );

    // 6. Capture signature mismatches fail closed with
    //    `E_ANNEAL_SIGNATURE_MISMATCH`.
    let wrong_field_ty = json!({
        "kind": "struct",
        "layout": { "id": 11, "size": 16, "align_log2": 3, "field_offsets": [0, 8] },
        "fields": [
            {
                "kind": "struct",
                "layout": { "id": 10, "size": 8, "align_log2": 3, "field_offsets": [0] },
                "fields": [{ "kind": "int", "width": "i64", "signed": false }]
            },
            { "kind": "int", "width": "i8", "signed": false }
        ]
    });
    let wrong_field_count = json!({
        "kind": "struct",
        "layout": { "id": 11, "size": 4, "align_log2": 2, "field_offsets": [0] },
        "fields": [{ "kind": "int", "width": "i32", "signed": false }]
    });
    let union_ty = json!({
        "kind": "union",
        "layout": { "id": 11, "size": 8, "align_log2": 2, "field_offsets": [0, 0] },
        "fields": [
            {
                "kind": "struct",
                "layout": { "id": 10, "size": 4, "align_log2": 2, "field_offsets": [0] },
                "fields": [{ "kind": "int", "width": "i32", "signed": false }]
            },
            { "kind": "int", "width": "i8", "signed": false }
        ]
    });
    let tuple_ty = json!({
        "kind": "tuple",
        "fields": [
            {
                "kind": "struct",
                "layout": { "id": 10, "size": 4, "align_log2": 2, "field_offsets": [0] },
                "fields": [{ "kind": "int", "width": "i32", "signed": false }]
            },
            { "kind": "int", "width": "i8", "signed": false }
        ]
    });
    for bad_param in [wrong_field_ty, wrong_field_count, union_ty, tuple_ty] {
        let bad_cap = parse_capture_json(&struct_capture_json(
            "read_outer",
            false,
            2,
            bad_param,
            u32_ty.clone(),
        ))
        .unwrap();
        expect_err(
            code,
            &Options { capture: Some(bad_cap), ..v2_opts() },
            "E_ANNEAL_SIGNATURE_MISMATCH",
            "does not match captured body",
        );
    }

    // `is_unsafe` mismatch fails closed too.
    let unsafe_cap =
        parse_capture_json(&struct_capture_json("read_outer", true, 2, outer_ty, u32_ty)).unwrap();
    expect_err(
        code,
        &Options { capture: Some(unsafe_cap), ..v2_opts() },
        "E_ANNEAL_SIGNATURE_MISMATCH",
        "is_unsafe",
    );
}

#[test]
fn claim_isolation_with_structs_and_emit_checks_fail_closed() {
    let mixed = r#"
struct Good {
    x: u32,
}

struct BadPtr {
    p: *const u8,
}

struct Gen<T>(T);

enum Color {
    Red,
    Blue,
}

union Raw {
    a: u32,
    b: u32,
}

#[cfg_attr(anneal, anneal::spec(
    claim = "scalar_only",
    ensures(|r| r == n),
))]
pub fn scalar_id(n: u32) -> u32 {
    n
}

#[cfg_attr(anneal, anneal::spec(
    claim = "good_struct",
    ensures(|r| r == g.x),
))]
pub fn good_read(g: Good) -> u32 {
    g.x
}

#[cfg_attr(anneal, anneal::spec(
    claim = "broken_siblings",
    requires(g.missing == 0u32),
))]
pub fn broken_field(g: Good) -> u32 {
    g.x
}

#[cfg_attr(anneal, anneal::spec(
    claim = "broken_siblings",
    ensures(|r| r == 0u32),
))]
pub fn broken_types(_p: BadPtr, _g: Gen<u32>, _c: Color, _u: Raw) -> u32 {
    0
}
"#;

    // 1. Selecting `scalar_only` emits byte-identical output to a standalone
    //    scalar file (no `specField`, no `specTy_*`).
    let scalar_out = lower_ok(mixed, &Options { claim: Some("scalar_only".into()), ..v2_opts() });
    let standalone_scalar = lower_ok(
        "#[cfg_attr(anneal, anneal::spec(claim = \"scalar_only\", ensures(|r| r == n)))]\n\
         pub fn scalar_id(n: u32) -> u32 { n }\n",
        &Options { claim: Some("scalar_only".into()), ..v2_opts() },
    );
    assert_eq!(scalar_out.spec_lean, standalone_scalar.spec_lean);
    assert!(!scalar_out.spec_lean.contains("specField"));
    assert!(!scalar_out.spec_lean.contains("specTy_"));

    // 2. Selecting `good_struct` succeeds cleanly despite all broken siblings.
    let struct_out = lower_ok(mixed, &Options { claim: Some("good_struct".into()), ..v2_opts() });
    assert!(struct_out.spec_lean.contains("specTy_Good"));
    assert!(struct_out.spec_lean.contains("specField"));

    // 3. `emit-checks` succeeds when selecting `scalar_only`, and fails closed
    //    cleanly when selecting `good_struct`.
    let sources = src(mixed);
    if let Err(errs) = emit_checks(
        &sources,
        &EmitChecksOptions { claim: Some("scalar_only".into()), ..EmitChecksOptions::default() },
    ) {
        let rendered: String = errs.iter().map(|e| e.render(&sources)).collect();
        panic!("scalar claim should emit checks cleanly, got:\n{rendered}");
    }

    let errs = emit_checks(
        &sources,
        &EmitChecksOptions { claim: Some("good_struct".into()), ..EmitChecksOptions::default() },
    )
    .expect_err("struct claim must fail closed in emit-checks");
    assert!(
        errs.iter().any(|e| e.diag.code == "E_ANNEAL_UNSUPPORTED_TYPE"),
        "expected E_ANNEAL_UNSUPPORTED_TYPE, got {:?}",
        errs.iter().map(|e| e.diag.code).collect::<Vec<_>>()
    );
}

#[test]
fn fail_closed_diagnostics_have_spans_for_unsupported_shapes() {
    let cases: &[(&str, &str, &str)] = &[
        // Unknown field on named struct (with did-you-mean hint).
        (
            "struct Foo { alpha: u32 }\n\
             #[cfg_attr(anneal, anneal::spec(requires(x.alpa == 0u32)))]\n\
             fn f(x: Foo) {}\n",
            "E_ANNEAL_SPEC_UNKNOWN_FIELD",
            "did you mean `alpha`?",
        ),
        // Numeric index on named struct.
        (
            "struct Foo { a: u32 }\n\
             #[cfg_attr(anneal, anneal::spec(requires(x.0 == 0u32)))]\n\
             fn f(x: Foo) {}\n",
            "E_ANNEAL_SPEC_UNKNOWN_FIELD",
            "cannot use tuple index `.0` on named struct `Foo`",
        ),
        // Named field on tuple struct.
        (
            "struct Pair(u32, u64);\n\
             #[cfg_attr(anneal, anneal::spec(requires(p.a == 0u32)))]\n\
             fn f(p: Pair) {}\n",
            "E_ANNEAL_SPEC_UNKNOWN_FIELD",
            "tuple struct `Pair` has no named field `a`",
        ),
        // Out-of-range tuple index.
        (
            "struct Pair(u32, u64);\n\
             #[cfg_attr(anneal, anneal::spec(requires(p.2 == 0u32)))]\n\
             fn f(p: Pair) {}\n",
            "E_ANNEAL_SPEC_UNKNOWN_FIELD",
            "field index `2` is out of range for tuple struct `Pair` with 2 field(s)",
        ),
        // Overflowing tuple index.
        (
            "struct Pair(u32, u64);\n\
             #[cfg_attr(anneal, anneal::spec(requires(p.999999999999999999999999 == 0u32)))]\n\
             fn f(p: Pair) {}\n",
            "E_ANNEAL_SPEC_UNKNOWN_FIELD",
            "out of range",
        ),
        // Leading-zero tuple index rejected syntactically.
        (
            "struct Pair(u32, u64);\n\
             #[cfg_attr(anneal, anneal::spec(requires(p.01 == 0u64)))]\n\
             fn f(p: Pair) {}\n",
            "E_ANNEAL_SPEC_SYNTAX",
            "invalid tuple field index `01`",
        ),
        // Field access on unit struct and empty structs.
        (
            "struct Unit;\n\
             #[cfg_attr(anneal, anneal::spec(requires(u.0 == 0u32)))]\n\
             fn f(u: Unit) {}\n",
            "E_ANNEAL_SPEC_UNKNOWN_FIELD",
            "unit struct `Unit` has no fields",
        ),
        (
            "struct Empty {}\n\
             #[cfg_attr(anneal, anneal::spec(requires(e.a == 0u32)))]\n\
             fn f(e: Empty) {}\n",
            "E_ANNEAL_SPEC_UNKNOWN_FIELD",
            "struct `Empty` has no fields",
        ),
        (
            "struct EmptyTuple();\n\
             #[cfg_attr(anneal, anneal::spec(requires(e.0 == 0u32)))]\n\
             fn f(e: EmptyTuple) {}\n",
            "E_ANNEAL_SPEC_UNKNOWN_FIELD",
            "has 0 fields",
        ),
        // Field access on primitives.
        (
            "#[cfg_attr(anneal, anneal::spec(requires(x.a == 0u32)))]\n\
             fn f(x: u32) {}\n",
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            "field accesses are not supported on `u32`",
        ),
        (
            "#[cfg_attr(anneal, anneal::spec(requires(b.0 == true)))]\n\
             fn f(b: bool) {}\n",
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            "field accesses are not supported on `bool`",
        ),
        // Union rejected.
        (
            "union U { a: u32, b: u32 }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_u: U) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "union type `U` is not supported",
        ),
        // Generic structs (instantiated, uninstantiated, lifetime, and const
        // generic).
        (
            "struct Gen<T>(T);\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_g: Gen<u32>) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "generic struct `Gen<u32>` is not supported",
        ),
        (
            "struct Gen<T>(T);\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_g: Gen) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "generic struct `Gen` is not supported",
        ),
        (
            "struct Borrow<'a>(&'a u8);\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_b: Borrow<'static>) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "generic struct",
        ),
        (
            "struct Fixed<const N: usize>(u32);\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_x: Fixed<4>) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "generic struct",
        ),
        // Generic impl block.
        (
            "struct Foo { a: u32 }\n\
             impl<T> Foo {\n\
                 #[cfg_attr(anneal, anneal::spec(target = \"Foo::m\"))]\n\
                 fn m(self) -> u32 { self.a }\n\
             }\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "generic `impl` blocks are not supported",
        ),
        // Raw pointer param, raw pointer field, and raw pointer field deref.
        (
            "struct Foo { a: u32 }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_p: *const Foo) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "raw pointer type `*constFoo` is not supported",
        ),
        (
            "struct HasPtr { p: *mut u8 }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_h: HasPtr) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "raw pointer type `*mutu8` is not supported",
        ),
        (
            "struct Foo { a: u32 }\n\
             #[cfg_attr(anneal, anneal::spec(requires((*p).a == 0u32)))]\n\
             fn f(p: Foo) {}\n",
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            "references and dereferences",
        ),
        // References remain unsupported.
        (
            "struct Foo { a: u32 }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_x: &Foo) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "is not supported",
        ),
        (
            "struct Foo { a: u32 }\n\
             impl Foo {\n\
                 #[cfg_attr(anneal, anneal::spec(target = \"Foo::m\"))]\n\
                 fn m(&self) -> u32 { self.a }\n\
             }\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "by-value `self`",
        ),
        // Enums, Option, and Result deferred to follow-up phase.
        (
            "enum Mode { Fast, Safe }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_m: Mode) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "enum type `Mode` is not supported yet",
        ),
        (
            "struct Foo { a: u32 }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_x: Option<Foo>) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "enum type `Option<Foo>` is not supported yet",
        ),
        (
            "#[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_x: Result<u32, u8>) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "enum type `Result<u32,u8>` is not supported yet",
        ),
        // Recursive and mutually recursive structs.
        (
            "struct Rec { next: Rec }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_r: Rec) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "recursive struct `Rec` is not supported",
        ),
        (
            "struct SelfRec { next: Self }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_r: SelfRec) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "recursive struct `SelfRec` is not supported",
        ),
        (
            "struct A { b: B }\n\
             struct B { a: A }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_a: A) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "recursive struct `A` is not supported",
        ),
        // Duplicate struct definitions in the same module.
        (
            "struct Dup { a: u32 }\n\
             struct Dup { b: u64 }\n\
             #[cfg_attr(anneal, anneal::spec)]\n\
             fn f(_d: Dup) {}\n",
            "E_ANNEAL_UNSUPPORTED_TYPE",
            "defined multiple times",
        ),
        // Struct in match, ordering, cross-struct eq, undecidable if, cast,
        // signed field in max_steps.
        (
            "struct Foo { a: u32 }\n\
             #[cfg_attr(anneal, anneal::spec(requires(match x { _ => true })))]\n\
             fn f(x: Foo) {}\n",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "a `match` cannot examine struct `Foo`",
        ),
        (
            "struct Foo { a: u32 }\n\
             #[cfg_attr(anneal, anneal::spec(requires(x < y)))]\n\
             fn f(x: Foo, y: Foo) {}\n",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "ordering comparisons on struct `Foo` are not supported",
        ),
        (
            "struct A { x: u32 }\n\
             struct B { x: u32 }\n\
             #[cfg_attr(anneal, anneal::spec(requires(a == b)))]\n\
             fn f(a: A, b: B) {}\n",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "cannot compare `A` with `B`",
        ),
        (
            "struct Foo { a: u32 }\n\
             #[cfg_attr(anneal, anneal::spec(ensures(|r| r == if x == y { 1u32 } else { 2u32 })))]\n\
             fn f(x: Foo, y: Foo) -> u32 { 1 }\n",
            "E_ANNEAL_UNDECIDABLE_SPEC_IF",
            "struct `Foo` values have no decidable equality",
        ),
        (
            "struct Foo { a: u32 }\n\
             #[cfg_attr(anneal, anneal::spec(requires(x as u32 == 0u32)))]\n\
             fn f(x: Foo) {}\n",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "cannot cast struct `Foo` to an integer",
        ),
        (
            "struct Signed { n: i32 }\n\
             #[cfg_attr(anneal, anneal::spec(max_steps = s.n))]\n\
             fn f(s: Signed) {}\n",
            "E_ANNEAL_SPEC_TYPE_MISMATCH",
            "has signed type `i32`",
        ),
    ];

    let opts = Options { safety_docs: SafetyDocsPolicy::Allow, ..v2_opts() };
    for (idx, (code, code_id, substr)) in cases.iter().enumerate() {
        let rendered = expect_err(code, &opts, code_id, substr);
        // Every diagnostic must carry a real source span
        // (`src/lib.rs:<line>:<col>`) with a line number > 1 (the attribute/fn
        // is on line 2+ in all cases except the primitive ones where it's
        // line 1 col > 1).
        assert!(
            rendered.contains("--> src/lib.rs:") && !rendered.contains("--> src/lib.rs:1:1\n"),
            "case #{idx} missing real source span:\n{rendered}"
        );
    }
}

#[test]
fn mixed_scalar_and_struct_unit_and_cli_check_round_trip() {
    let code = r#"
struct Pair(u32, u64);

#[cfg_attr(anneal, anneal::spec(
    ensures(|r| r == x),
))]
pub fn scalar_echo(x: u32) -> u32 {
    x
}

#[cfg_attr(anneal, anneal::spec(
    ensures(|r| r == p.0),
))]
pub fn pair_first(p: Pair) -> u32 {
    p.0
}
"#;
    let out = lower_ok(code, &v2_opts());
    assert_doc_comments_fit_80_cols(&out.spec_lean);
    // Both scalar signature helper and structural struct predicate are emitted
    // and referenced.
    assert!(out.spec_lean.contains("def bodyMatchesSpecSigV2"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("def specTy_Pair"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("def fn0_sigMatches"), "{}", out.spec_lean);
    assert!(out.spec_lean.contains("bodyMatchesSpecSigV2 _body__anneal"), "{}", out.spec_lean);

    // End-to-end CLI `--format v2-specs --out-dir` + `--check` round-trip.
    let dir = std::env::temp_dir().join(format!("anneal-struct-cli-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let out_dir = dir.join("out");
    std::fs::create_dir_all(&out_dir).unwrap();
    let rs = dir.join("lib.rs");
    std::fs::write(&rs, code).unwrap();

    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let write_out = std::process::Command::new(bin)
        .args([
            "--format",
            "v2-specs",
            "--out-dir",
            out_dir.to_str().unwrap(),
            rs.to_str().unwrap(),
        ])
        .output()
        .expect("run anneal-spec-lower --format v2-specs --out-dir");
    assert!(
        write_out.status.success(),
        "expected CLI write to succeed:\n{}",
        String::from_utf8_lossy(&write_out.stderr)
    );
    let check_out = std::process::Command::new(bin)
        .args(["--format", "v2-specs", "--check", out_dir.to_str().unwrap(), rs.to_str().unwrap()])
        .output()
        .expect("run anneal-spec-lower --format v2-specs --check");
    assert!(
        check_out.status.success(),
        "expected CLI --check to succeed:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}
