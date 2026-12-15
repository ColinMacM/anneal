// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Syntax trees shared by the inline-attribute and `external_spec!` forms.
//!
//! Both attachment forms produce the same [`SpecUnit`], so they lower through
//! the same checker and emitter to byte-identical `Spec.lean`.

use proc_macro2::Span;

use crate::diag::Diagnostic;

/// Fixed-width Rust integer types admitted by MIR profile v1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntTy {
    pub bits: u32,
    pub signed: bool,
    /// Whether the type is `usize`/`isize` (64 bits on the profile v1 target).
    pub pointer_sized: bool,
}

impl IntTy {
    pub const U8: IntTy = IntTy { bits: 8, signed: false, pointer_sized: false };

    pub fn rust_name(self) -> String {
        match (self.signed, self.pointer_sized) {
            (false, true) => "usize".into(),
            (true, true) => "isize".into(),
            (false, false) => format!("u{}", self.bits),
            (true, false) => format!("i{}", self.bits),
        }
    }

    /// The inclusive range of mathematical values the type represents.
    pub fn range(self) -> (i128, u128) {
        if self.signed {
            let half = 1u128 << (self.bits - 1);
            (if self.bits == 128 { i128::MIN } else { -(half as i128) }, half - 1)
        } else {
            (0, if self.bits == 128 { u128::MAX } else { (1u128 << self.bits) - 1 })
        }
    }

    /// Whether every value of `self` lies within `target`'s range, so a cast
    /// `self as target` preserves its mathematical integer value unchanged.
    pub fn fits_in(self, target: IntTy) -> bool {
        let (src_lo, src_hi) = self.range();
        let (dst_lo, dst_hi) = target.range();
        src_lo >= dst_lo && src_hi <= dst_hi
    }
}

/// Index of a file-local struct or tuple-struct definition in [`StructTable`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructId(pub usize);

/// The syntactic form of a file-local Rust struct definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StructKind {
    /// Named-field struct (`struct Foo { a: u32, b: u64 }`, including empty
    /// braced `struct Foo {}`).
    Named,
    /// Tuple struct (`struct Pair(u32, u64);`, including empty
    /// `struct Empty();`).
    Tuple,
    /// Unit struct (`struct Unit;`).
    Unit,
}

/// One field of a file-local struct or tuple-struct, in source declaration
/// order.
#[derive(Clone, Debug)]
pub struct FieldDef {
    /// Field identifier for named structs, or decimal index (`"0"`, `"1"`, ...)
    /// for tuple structs.
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

/// A resolved non-generic file-local struct or tuple-struct definition.
#[derive(Clone, Debug)]
pub struct StructDef {
    /// Unqualified struct identifier (e.g. `Foo`).
    pub name: String,
    /// Module-qualified path within the file/crate (e.g. `Foo` or `sub::Foo`).
    pub path: String,
    pub kind: StructKind,
    /// Fields in source declaration order.
    pub fields: Vec<FieldDef>,
    pub span: Span,
    pub file: usize,
}

/// Table of resolved file-local struct and tuple-struct definitions.
#[derive(Clone, Debug, Default)]
pub struct StructTable {
    defs: Vec<StructDef>,
}

impl StructTable {
    pub const fn empty() -> Self {
        Self { defs: Vec::new() }
    }

    pub fn push(&mut self, def: StructDef) -> StructId {
        let id = StructId(self.defs.len());
        self.defs.push(def);
        id
    }

    pub fn get(&self, id: StructId) -> &StructDef {
        &self.defs[id.0]
    }

    pub fn len(&self) -> usize {
        self.defs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (StructId, &StructDef)> {
        self.defs.iter().enumerate().map(|(i, d)| (StructId(i), d))
    }

    pub fn describe_ty(&self, ty: Ty) -> String {
        ty.describe_with(self)
    }
}

/// Types of specification expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Bool,
    Unit,
    /// A Rust machine integer. Arithmetic on it must say whether it wraps
    /// (`wrapping_*`) or is mathematical (`math`).
    Int(IntTy),
    /// An unbounded mathematical integer, produced only inside `math`.
    Math,
    /// Never return type (`-> !`), valid only as a specified function's output.
    Never,
    /// A file-local named struct, tuple struct, or unit struct.
    Struct(StructId),
}

impl Ty {
    pub fn describe(self) -> String {
        match self {
            Ty::Bool => "bool".into(),
            Ty::Unit => "()".into(),
            Ty::Int(t) => t.rust_name(),
            Ty::Math => "math integer".into(),
            Ty::Never => "!".into(),
            Ty::Struct(id) => format!("struct#{}", id.0),
        }
    }

    pub fn describe_with(self, structs: &StructTable) -> String {
        match self {
            Ty::Struct(id) => structs.get(id).path.clone(),
            other => other.describe(),
        }
    }

    pub fn is_integer(self) -> bool {
        matches!(self, Ty::Int(_) | Ty::Math)
    }

    pub fn is_struct(self) -> bool {
        matches!(self, Ty::Struct(_))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Iff,
    Implies,
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    BitOr,
    BitXor,
    BitAnd,
    Shl,
    Shr,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl BinOp {
    pub fn rust(self) -> &'static str {
        match self {
            BinOp::Iff => "<==>",
            BinOp::Implies => "==>",
            BinOp::Or => "||",
            BinOp::And => "&&",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::BitAnd => "&",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
        }
    }

    pub fn is_comparison(self) -> bool {
        matches!(self, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
    }

    pub fn is_arith(self) -> bool {
        matches!(self, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
}

/// An integer associated constant that a specification may name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntConst {
    /// `T::MIN`, of type `T`.
    Min,
    /// `T::MAX`, of type `T`.
    Max,
    /// `T::BITS`, of type `u32`.
    Bits,
}

impl IntConst {
    pub fn rust_name(self) -> &'static str {
        match self {
            IntConst::Min => "MIN",
            IntConst::Max => "MAX",
            IntConst::Bits => "BITS",
        }
    }

    pub fn from_rust_name(name: &str) -> Option<Self> {
        match name {
            "MIN" => Some(IntConst::Min),
            "MAX" => Some(IntConst::Max),
            "BITS" => Some(IntConst::Bits),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Bool(bool),
    /// An integer literal and its optional type suffix (`5u8`).
    Int(u128, Option<IntTy>),
    /// An integer associated constant such as `usize::MAX`, whose value is
    /// fixed by the profile v1 target (64-bit `usize` and `isize`).
    IntConst(IntTy, IntConst),
    Unit,
    Ident(String),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// `e as T`, a cast to the fixed-width integer type `T`.
    Cast(Box<Expr>, IntTy),
    /// `name(args)`: a `#[anneal::pure]` helper or a built-in intrinsic.
    Call(String, Vec<Expr>),
    /// `receiver.name(args)`: an integer method.
    Method(String, Box<Expr>, Vec<Expr>),
    /// `math(e)` or `math { e }`.
    Math(Box<Expr>),
    /// `old(e)`; rejected by profile v1 lowering.
    Old(Box<Expr>),
    /// A parenthesized expression, kept so `(!a) == b` is distinguishable
    /// from the ambiguous `!a == b`.
    Paren(Box<Expr>),
    /// `if cond { then } else { otherwise }`, where an `else if` chain nests
    /// another `If` as `otherwise`. The `else` branch is required.
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `let name [: ty] = init;` followed by `body`, the rest of its block.
    /// A block `{ let a = x; let b = y; e }` nests as `Let(a, Let(b, e))`.
    Let(Box<LetBinding>, Box<Expr>),
    /// `match scrutinee { arms }`.
    Match(Box<Expr>, Vec<Arm>),
    /// `matches!(scrutinee, pat)` or `matches!(scrutinee, pat if guard)`,
    /// with the arms `pat [if guard] => true` and `_ => false`.
    Matches(Box<Expr>, Vec<Arm>),
    /// `e.field` or `e.0` (struct/tuple-struct field projections, plus hints
    /// and `#[anneal::invariant]`).
    Field(Box<Expr>, String),
    /// `*e` (only admitted in hints and `#[anneal::invariant]`).
    Deref(Box<Expr>),
    /// `e[idx]` (only admitted in hints and `#[anneal::invariant]`).
    Index(Box<Expr>, Box<Expr>),
    /// `e@` model view (only admitted in hints and `#[anneal::invariant]`).
    Model(Box<Expr>),
}

/// One `match` arm: `pats => body`, where `pats` are the alternatives of an
/// or-pattern, or `name @ pats => body`, where `at` holds `name` and its span,
/// either optionally followed by a guard, `if guard`.
#[derive(Clone, Debug)]
pub struct Arm {
    pub at: Option<(String, Span)>,
    pub pats: Vec<Pat>,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum PatKind {
    /// `_`.
    Wild,
    /// A name that binds the scrutinee.
    Bind(String),
    Bool(bool),
    /// An integer literal: its sign, magnitude, and optional suffix.
    Int {
        neg: bool,
        mag: u128,
        suffix: Option<IntTy>,
    },
    /// `T::MIN`, `T::MAX`, or `T::BITS`.
    IntConst(IntTy, IntConst),
    /// `lo..=hi`, whose bounds are `Int` or `IntConst` patterns.
    Range(Box<Pat>, Box<Pat>),
}

/// The binding of one `let` statement.
#[derive(Clone, Debug)]
pub struct LetBinding {
    pub name: String,
    /// The type annotation, if any.
    pub ty: Option<Ty>,
    pub init: Expr,
    /// The span of the bound name.
    pub name_span: Span,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    MayDiverge,
    MayUnwind,
    MayPanic,
    MayAbort,
}

#[derive(Clone, Debug)]
pub enum Clause {
    /// `requires(P)`: the caller safety obligation on an `unsafe fn` and the
    /// behavioral domain on every function.
    Requires(Expr),
    /// `safety_requires(P)`: a caller safety obligation on an `unsafe fn`
    /// that does not restrict the behavioral domain.
    SafetyRequires(Expr),
    /// `ensures(|ret| Q)`; `binder` is `None` for `|_|` or a missing closure.
    Ensures {
        binder: Option<String>,
        body: Expr,
    },
    Effect(Effect),
    /// `max_steps = E`: deterministic MIR small-step upper bound over entry
    /// arguments (counts abstract `Step` transitions, not wall-clock time).
    MaxSteps(Expr),
    /// `target = "path"`: overrides the derived item path.
    Target(String),
    /// `claim = "id"`: groups the item into the verification claim `id`
    /// instead of its singleton claim.
    Claim(String),
    /// `vacuous_ok = "reason"`: waives the non-vacuity obligation.
    VacuousOk(String),
    /// `instantiate = [["u8"], ["u32"]]`: generic instantiations to verify.
    /// Profile v1 has no generics, so the lowering rejects it.
    Instantiate(Vec<Vec<String>>),
}

#[derive(Clone, Debug)]
pub struct SpannedClause {
    pub clause: Clause,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

/// One outer attribute entry on a function item, used to extract and
/// byte-compare `/// # Safety` doc comments without dropping intervening
/// attributes or non-literal `#[doc = ...]` directives.
#[derive(Clone, Debug)]
pub enum DocItem {
    /// A `#[doc = "..."]` string-literal attribute (covering `///`,
    /// `/** ... */`, and explicit `#[doc = "..."]`).
    Doc { value: String, span: Span },
    /// A non-literal `#[doc = <expr>]` attribute (such as `include_str!` or
    /// `concat!`) whose expanded text cannot be statically byte-compared.
    OpaqueDoc { span: Span },
    /// Any non-doc attribute (or metadata-only `#[doc(...)]` attribute).
    NonDoc,
}

/// One specified function.
#[derive(Clone, Debug)]
pub struct SpecFn {
    /// The `rust-path-v1` item path (without the scheme prefix).
    pub path: String,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub is_unsafe: bool,
    pub clauses: Vec<SpannedClause>,
    /// `Some(reason)` when `vacuous_ok = "..."` inside `#[anneal::spec(...)]`
    /// or `#[anneal::model(...)]` waives the non-vacuity obligation.
    pub vacuous_ok: Option<String>,
    /// The `claim = "..."` clause, if any; see [`SpecFn::claim_id`].
    pub claim: Option<String>,
    /// Whether the item was declared in `anneal::external_spec!` rather than
    /// by an inline attribute on the function itself.
    pub external: bool,
    /// Outer doc-comment attributes (and non-doc attribute boundaries) on the
    /// function item, in source order.
    pub doc_items: Vec<DocItem>,
    /// The span of the function signature.
    pub sig_span: Span,
    /// The span of the `anneal::spec(...)` attribute.
    pub attr_span: Span,
    /// Index of the source file the item came from.
    pub file: usize,
    /// Item-level parse diagnostics (unsupported types, clauses, or
    /// expressions) deferred until this item is selected or lowered in
    /// full-file mode, so unselected claims in the same file do not block
    /// lowering.
    pub deferred_errors: Vec<Diagnostic>,
}

impl SpecFn {
    /// The verification claim the item belongs to: its `claim = "..."`
    /// clause, or else its singleton claim [`mangle_slug`]`(path)`.
    pub fn claim_id(&self) -> String {
        self.claim.clone().unwrap_or_else(|| mangle_slug(&self.path))
    }
}

/// The singleton claim identifier of item `path`: `<T as Tr>::f` becomes
/// `impl_Tr_for_T__f` (with `unit` for a `()` self type), `::` becomes `__`,
/// and any other character that cannot appear in a Lean identifier becomes
/// `_`. A result that does not start with a letter gets a `c_` prefix.
pub fn mangle_slug(path: &str) -> String {
    let mut out = mangle_path(path);
    if !out.starts_with(|c: char| c.is_ascii_alphabetic()) {
        out.insert_str(0, "c_");
    }
    out
}

fn mangle_path(path: &str) -> String {
    if path == "()" {
        return "unit".to_string();
    }
    let mut out = String::new();
    let mut rest = path;
    while !rest.is_empty() {
        if let Some(stripped) = rest.strip_prefix("::") {
            out.push_str("__");
            rest = stripped;
        } else if let Some(inner) = rest.strip_prefix('<').and_then(|r| {
            // `<T as Tr>`: the qualified self type of a trait impl item.
            let end = r.find('>')?;
            let (ty, tr) = r[..end].split_once(" as ")?;
            Some((ty.to_string(), tr.to_string(), &r[end + 1..]))
        }) {
            let (ty, tr, after) = inner;
            out.push_str(&format!("impl_{}_for_{}", mangle_path(&tr), mangle_path(&ty)));
            rest = after;
        } else {
            let c = rest.chars().next().expect("non-empty");
            out.push(if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' });
            rest = &rest[c.len_utf8()..];
        }
    }
    out
}

/// One `#[anneal::pure]` specification helper.
#[derive(Clone, Debug)]
pub struct PureFn {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: Ty,
    pub body: Expr,
    pub span: Span,
    /// Index of the source file the item came from.
    pub file: usize,
    /// Helper-level parse diagnostics (unsupported types or body expressions)
    /// deferred until this helper is transitively reached by a selected item
    /// or lowered in full-file mode.
    pub deferred_errors: Vec<Diagnostic>,
}

#[derive(Clone, Debug, Default)]
pub struct SpecUnit {
    pub fns: Vec<SpecFn>,
    pub helpers: Vec<PureFn>,
}

/// The three fixed zero-TCB in-body hint verbs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HintVerb {
    ProofAssert,
    LoopInvariant,
    Snapshot,
}

impl HintVerb {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ProofAssert => "proof_assert",
            Self::LoopInvariant => "loop_invariant",
            Self::Snapshot => "snapshot",
        }
    }

    pub fn parse_str(s: &str) -> Option<Self> {
        match s {
            "proof_assert" => Some(Self::ProofAssert),
            "loop_invariant" => Some(Self::LoopInvariant),
            "snapshot" => Some(Self::Snapshot),
            _ => None,
        }
    }
}

/// Parsed argument payload of an in-body hint invocation.
#[derive(Clone, Debug)]
pub enum HintBody {
    /// `loop_invariant!(P)`, `loop_invariant!(P, decreases: R)`,
    /// `loop_invariant!(decreases: R)`, `loop_invariant!(lean: "...")`, or
    /// `loop_invariant!(lean: "...", decreases: R)`.
    LoopInvariant { pred: Option<Expr>, lean: Option<String>, decreases: Option<Vec<Expr>> },
    /// `proof_assert!(P)`, `proof_assert!(P, by { ... })`, or
    /// `proof_assert!(P, lean: "...")`.
    ProofAssert { pred: Expr, lean: Option<String>, sub_hints: Vec<ParsedHint> },
    /// `snapshot!(name = E)`
    Snapshot { name: String, name_span: Span, expr: Expr },
}

/// One parsed in-body hint invocation in a Rust source file.
#[derive(Clone, Debug)]
pub struct ParsedHint {
    pub verb: HintVerb,
    pub body: HintBody,
    pub span: Span,
}
