// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Parsing of specification clauses, expressions, and attachment forms.
//!
//! Clause expressions are parsed by a dedicated Pratt parser over token trees
//! rather than by `syn::Expr`, for two reasons: `==>` and `<==>` are not Rust
//! operators, and several Rust spellings that `syn` accepts silently (eager
//! `&`, `!a == b`, chained comparisons) must be rejected with a diagnostic.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, Spacing, Span, TokenStream, TokenTree};
use quote::ToTokens;
use syn::{
    parse::{Parse, ParseStream},
    spanned::Spanned,
    Attribute, Token,
};

use crate::{
    ast::{
        Arm, BinOp, Clause, DocItem, Effect, Expr, ExprKind, FieldDef, HintBody, HintVerb,
        IntConst, IntTy, LetBinding, Param, ParsedHint, Pat, PatKind, PureFn, SpannedClause,
        SpecFn, StructDef, StructId, StructKind, StructTable, Ty, UnOp,
    },
    diag::{Diagnostic, SourceMap},
};

/// Multi-character operators, longest first so matching is maximal munch.
const OPERATORS: &[&str] = &[
    "<==>", "==>", "<<=", ">>=", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=", "-=", "*=",
    "/=", "%=", "^=", "&=", "|=", "::", "->", "=>", "..=", "..", "<", ">", "=", "!", "&", "|", "^",
    "+", "-", "*", "/", "%", ".", ",", ";", ":", "?", "#", "@", "$", "~",
];

#[derive(Clone, Debug)]
enum Tok {
    Ident(String, Span),
    Lit(proc_macro2::Literal, Span),
    Op(String, Span),
    Group(Delimiter, TokenStream, Span),
}

impl Tok {
    fn span(&self) -> Span {
        match self {
            Tok::Ident(_, s) | Tok::Lit(_, s) | Tok::Op(_, s) | Tok::Group(_, _, s) => *s,
        }
    }

    fn is_op(&self, op: &str) -> bool {
        matches!(self, Tok::Op(o, _) if o == op)
    }
}

fn join(a: Span, b: Span) -> Span {
    a.join(b).unwrap_or(a)
}

/// Flattens a token stream, combining joint punctuation into operators.
fn tokenize(stream: TokenStream) -> Vec<Tok> {
    let mut out = Vec::new();
    let mut pending: Vec<(char, Span)> = Vec::new();
    let flush = |pending: &mut Vec<(char, Span)>, out: &mut Vec<Tok>| {
        let mut i = 0;
        while i < pending.len() {
            let rest: String = pending[i..].iter().map(|(c, _)| *c).collect();
            let len = OPERATORS
                .iter()
                .find(|op| rest.starts_with(**op))
                .map_or(1, |op| op.chars().count());
            let text: String = pending[i..i + len].iter().map(|(c, _)| *c).collect();
            let span = join(pending[i].1, pending[i + len - 1].1);
            out.push(Tok::Op(text, span));
            i += len;
        }
        pending.clear();
    };
    for tt in stream {
        match tt {
            TokenTree::Punct(p) => {
                pending.push((p.as_char(), p.span()));
                if p.spacing() == proc_macro2::Spacing::Alone {
                    flush(&mut pending, &mut out);
                }
            }
            other => {
                flush(&mut pending, &mut out);
                match other {
                    TokenTree::Ident(i) => out.push(Tok::Ident(i.to_string(), i.span())),
                    TokenTree::Literal(l) => {
                        let span = l.span();
                        out.push(Tok::Lit(l, span));
                    }
                    TokenTree::Group(g) => {
                        out.push(Tok::Group(g.delimiter(), g.stream(), g.span()))
                    }
                    TokenTree::Punct(_) => unreachable!(),
                }
            }
        }
    }
    flush(&mut pending, &mut out);
    out
}

fn binop(op: &str) -> Option<BinOp> {
    Some(match op {
        "<==>" => BinOp::Iff,
        "==>" => BinOp::Implies,
        "||" => BinOp::Or,
        "&&" => BinOp::And,
        "==" => BinOp::Eq,
        "!=" => BinOp::Ne,
        "<" => BinOp::Lt,
        "<=" => BinOp::Le,
        ">" => BinOp::Gt,
        ">=" => BinOp::Ge,
        "|" => BinOp::BitOr,
        "^" => BinOp::BitXor,
        "&" => BinOp::BitAnd,
        "<<" => BinOp::Shl,
        ">>" => BinOp::Shr,
        "+" => BinOp::Add,
        "-" => BinOp::Sub,
        "*" => BinOp::Mul,
        "/" => BinOp::Div,
        "%" => BinOp::Rem,
        _ => return None,
    })
}

/// `(left, right)` binding powers. A larger right power than left makes an
/// operator left-associative; `==>` is right-associative.
fn binding_power(op: BinOp) -> (u8, u8) {
    match op {
        BinOp::Iff => (1, 2),
        BinOp::Implies => (4, 3),
        BinOp::Or => (5, 6),
        BinOp::And => (7, 8),
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => (9, 10),
        BinOp::BitOr => (11, 12),
        BinOp::BitXor => (13, 14),
        BinOp::BitAnd => (15, 16),
        BinOp::Shl | BinOp::Shr => (17, 18),
        BinOp::Add | BinOp::Sub => (19, 20),
        BinOp::Mul | BinOp::Div | BinOp::Rem => (21, 22),
    }
}

/// The left binding power of `as`, which as in Rust binds tighter than every
/// binary operator and looser than prefix `!` and `-`, so `-x as u8 * y` is
/// `((-x) as u8) * y`. Its right side is a type, so it has no right power,
/// and a chain `x as u16 as i8` is left-associative.
const CAST_BP: u8 = 23;

const PREFIX_BP: u8 = 25;

/// Rejects operator `op` (at `op_span`) directly after `lhs` if `lhs` ends
/// with a block, which must be parenthesized first.
fn reject_unparenthesized(lhs: &Expr, op: &str, op_span: Span) -> Result<(), Diagnostic> {
    let mut cur = lhs;
    while let ExprKind::Unary(_, inner) = &cur.kind {
        cur = inner;
    }
    let Some(what) = (match cur.kind {
        ExprKind::If(..) => Some("an `if` expression"),
        ExprKind::Let(..) => Some("a block"),
        ExprKind::Match(..) => Some("a `match` expression"),
        _ => None,
    }) else {
        return Ok(());
    };
    Err(Diagnostic::new(
        "E_ANNEAL_SPEC_SYNTAX",
        op_span,
        format!("{what} must be parenthesized before `{op}`"),
    )
    .help(format!(
        "parenthesize the expression that ends with the `if`, as in \
         `(if c {{ a }} else {{ b }}) {op} ...` or `(x == if c {{ a }} else {{ b }}) {op} ...`"
    )))
}

const INT_CONST_HELP: &str =
    "the only paths a specification may name are the integer constants `T::MIN`, `T::MAX`, \
     and `T::BITS`, where `T` is a fixed-width integer type such as `usize`";

/// Context for resolving type annotations in `let x: T = ...;` against
/// file-local struct declarations.
struct LetTypeCtx<'r, 'f> {
    resolver: &'r mut TypeResolver<'f>,
    self_ty: Option<&'r Result<Ty, Diagnostic>>,
    cur_mod: &'r [String],
    ext_root_fallback: bool,
}

impl LetTypeCtx<'_, '_> {
    fn resolve_type(&mut self, ty: &syn::Type) -> Result<Ty, Diagnostic> {
        self.resolver.resolve_type(ty, self.self_ty, self.cur_mod, self.ext_root_fallback)
    }
}

/// Whether `s` is a canonical decimal tuple-field index (`"0"`, `"1"`, ...,
/// with no leading zeros on multi-digit indices, no underscores, and no
/// suffix).
fn is_valid_tuple_index(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) && (s.len() == 1 || !s.starts_with('0'))
}

struct ExprParser<'c, 'r, 'f> {
    toks: Vec<Tok>,
    pos: usize,
    end_span: Span,
    /// Whether an `if` condition is being parsed. As in Rust, a condition
    /// ends at the first `{` group in operator position, which opens the
    /// `then` branch.
    in_cond: bool,
    /// Whether hint-only expression extensions (`*e`, `s[i]`, `e@`) are
    /// admitted. False for `#[anneal::spec]` clauses; true for in-body hints
    /// and `#[anneal::invariant(...)]`.
    allow_hints_ext: bool,
    /// Optional file-local type resolver for `let x: T = ...;` annotations.
    let_ctx: Option<&'c mut LetTypeCtx<'r, 'f>>,
}

impl<'c, 'r, 'f> ExprParser<'c, 'r, 'f> {
    fn new(stream: TokenStream, end_span: Span) -> Self {
        ExprParser {
            toks: tokenize(stream),
            pos: 0,
            end_span,
            in_cond: false,
            allow_hints_ext: false,
            let_ctx: None,
        }
    }

    fn new_with(
        stream: TokenStream,
        end_span: Span,
        let_ctx: Option<&'c mut LetTypeCtx<'r, 'f>>,
    ) -> Self {
        ExprParser {
            toks: tokenize(stream),
            pos: 0,
            end_span,
            in_cond: false,
            allow_hints_ext: false,
            let_ctx,
        }
    }

    fn new_hint(stream: TokenStream, end_span: Span) -> Self {
        ExprParser {
            toks: tokenize(stream),
            pos: 0,
            end_span,
            in_cond: false,
            allow_hints_ext: true,
            let_ctx: None,
        }
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).cloned();
        self.pos += 1;
        t
    }

    fn parse_all(mut self) -> Result<Expr, Diagnostic> {
        let e = self.parse(0)?;
        if let Some(t) = self.peek() {
            return Err(unexpected(t));
        }
        Ok(e)
    }

    fn parse(&mut self, min_bp: u8) -> Result<Expr, Diagnostic> {
        let mut lhs = self.parse_prefix()?;
        loop {
            let Some(tok) = self.peek().cloned() else { break };
            if self.in_cond && matches!(tok, Tok::Group(Delimiter::Brace, ..)) {
                break;
            }
            if let Tok::Ident(kw, as_span) = &tok {
                if kw == "as" {
                    if CAST_BP < min_bp {
                        break;
                    }
                    reject_unparenthesized(&lhs, "as", *as_span)?;
                    self.pos += 1;
                    let (dst, ty_span) = self.parse_cast_ty(*as_span)?;
                    let span = join(lhs.span, ty_span);
                    lhs = Expr { kind: ExprKind::Cast(Box::new(lhs), dst), span };
                    continue;
                }
            }
            if let Tok::Op(dot, dot_span) = &tok {
                if dot == "." {
                    // A method call or field access binds tighter than every
                    // prefix and infix operator, so it never ends an operand
                    // early.
                    lhs = self.parse_method(lhs, *dot_span)?;
                    continue;
                }
                if dot == "@" && self.allow_hints_ext {
                    self.pos += 1;
                    let span = join(lhs.span, *dot_span);
                    lhs = Expr { kind: ExprKind::Model(Box::new(lhs)), span };
                    continue;
                }
            }
            if let Tok::Group(Delimiter::Bracket, inner, gspan) = &tok {
                if self.allow_hints_ext {
                    self.pos += 1;
                    let idx = ExprParser::new_hint(inner.clone(), *gspan).parse_all()?;
                    let span = join(lhs.span, *gspan);
                    lhs = Expr { kind: ExprKind::Index(Box::new(lhs), Box::new(idx)), span };
                    continue;
                }
            }
            let Tok::Op(op, op_span) = &tok else { return Err(unexpected(&tok)) };
            if op == "," {
                return Err(unexpected(&tok));
            }
            let Some(bin) = binop(op) else {
                return Err(match op.as_str() {
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "^=" | "&=" | "|=" | "<<=" | ">>=" => {
                        Diagnostic::new(
                            "E_ANNEAL_IMPURE_SPEC_EXPR",
                            *op_span,
                            format!("assignment `{op}` is not allowed in a specification"),
                        )
                        .help("specifications are pure; compare with `==` instead")
                    }
                    _ => unexpected(&tok),
                });
            };
            reject_unparenthesized(&lhs, op, *op_span)?;
            let (l_bp, r_bp) = binding_power(bin);
            if l_bp < min_bp {
                break;
            }
            self.pos += 1;
            if bin.is_comparison() {
                if let ExprKind::Binary(prev, _, _) = &lhs.kind {
                    if prev.is_comparison() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_CHAINED_COMPARISON",
                            *op_span,
                            "comparison operators cannot be chained",
                        )
                        .help("join the comparisons with `&&`"));
                    }
                }
                if matches!(bin, BinOp::Eq | BinOp::Ne) {
                    if let ExprKind::Unary(UnOp::Not, _) = &lhs.kind {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_AMBIGUOUS_NEGATION",
                            lhs.span,
                            format!("`!a {} b` negates only `a`, which is easy to misread", op),
                        )
                        .help(format!("write `(!a) {op} b` or `!(a {op} b)`")));
                    }
                }
            }
            let rhs = self.parse(r_bp)?;
            let span = join(lhs.span, rhs.span);
            lhs = Expr { kind: ExprKind::Binary(bin, Box::new(lhs), Box::new(rhs)), span };
        }
        Ok(lhs)
    }

    fn parse_prefix(&mut self) -> Result<Expr, Diagnostic> {
        let Some(tok) = self.next() else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                self.end_span,
                "expected an expression",
            ));
        };
        match tok {
            Tok::Op(op, span) if op == "!" || op == "-" => {
                let un = if op == "!" { UnOp::Not } else { UnOp::Neg };
                let inner = self.parse(PREFIX_BP)?;
                let span = join(span, inner.span);
                Ok(Expr { kind: ExprKind::Unary(un, Box::new(inner)), span })
            }
            Tok::Op(op, span) if op == "*" && self.allow_hints_ext => {
                let inner = self.parse(PREFIX_BP)?;
                let full = join(span, inner.span);
                Ok(Expr { kind: ExprKind::Deref(Box::new(inner)), span: full })
            }
            Tok::Op(op, span) if op == "&" || op == "*" => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                span,
                format!(
                    "prefix `{op}` (references and dereferences) is not supported in profile v1"
                ),
            )),
            Tok::Lit(lit, span) => parse_literal(lit, span),
            Tok::Ident(name, span) => self.parse_ident(name, span),
            Tok::Group(Delimiter::Parenthesis, inner, span) => {
                if inner.is_empty() {
                    return Ok(Expr { kind: ExprKind::Unit, span });
                }
                let e = ExprParser {
                    toks: tokenize(inner),
                    pos: 0,
                    end_span: span,
                    in_cond: false,
                    allow_hints_ext: self.allow_hints_ext,
                    let_ctx: self.let_ctx.as_deref_mut(),
                }
                .parse_all()?;
                Ok(Expr { kind: ExprKind::Paren(Box::new(e)), span })
            }
            Tok::Group(Delimiter::Brace, inner, span) => parse_block_with(
                inner,
                span,
                true,
                self.allow_hints_ext,
                self.let_ctx.as_deref_mut(),
            ),
            other => Err(unexpected(&other)),
        }
    }

    fn parse_ident(&mut self, name: String, span: Span) -> Result<Expr, Diagnostic> {
        match name.as_str() {
            "true" | "false" => {
                return Ok(Expr { kind: ExprKind::Bool(name == "true"), span });
            }
            "if" => return self.parse_if(span),
            "as" => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    span,
                    "expected an expression, found keyword `as`",
                ));
            }
            "match" => return self.parse_match(span),
            "let" | "loop" | "while" | "for" | "return" | "unsafe" | "async" | "move" => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_IMPURE_SPEC_EXPR",
                    span,
                    format!("`{name}` is not allowed in a profile v1 specification"),
                ));
            }
            _ => {}
        }
        if self.peek().is_some_and(|t| t.is_op("!"))
            && matches!(self.toks.get(self.pos + 1), Some(Tok::Group(..)))
        {
            return self.parse_macro(name, span);
        }
        if self.peek().is_some_and(|t| t.is_op("::")) {
            if let Some(t) = int_ty(&name) {
                return self.parse_int_const(t, span);
            }
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                span,
                "paths are not supported in profile v1 specifications",
            )
            .help(INT_CONST_HELP));
        }
        match self.peek().cloned() {
            Some(Tok::Group(Delimiter::Parenthesis, inner, gspan)) => {
                self.pos += 1;
                let full = join(span, gspan);
                let args = parse_args_with(
                    inner,
                    gspan,
                    self.allow_hints_ext,
                    self.let_ctx.as_deref_mut(),
                )?;
                let one = |args: Vec<Expr>, what: &str| -> Result<Box<Expr>, Diagnostic> {
                    let mut args = args;
                    if args.len() != 1 {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            full,
                            format!("`{what}` takes exactly one argument"),
                        ));
                    }
                    Ok(Box::new(args.remove(0)))
                };
                match name.as_str() {
                    "math" => Ok(Expr { kind: ExprKind::Math(one(args, "math")?), span: full }),
                    "old" => Ok(Expr { kind: ExprKind::Old(one(args, "old")?), span: full }),
                    _ => Ok(Expr { kind: ExprKind::Call(name, args), span: full }),
                }
            }
            Some(Tok::Group(Delimiter::Brace, _, gspan)) if name == "math" && self.in_cond => {
                Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    join(span, gspan),
                    "`math { .. }` cannot appear in an `if` condition, where `{` opens the \
                     `then` branch",
                )
                .help("write `math(..)` instead"))
            }
            Some(Tok::Group(Delimiter::Brace, inner, gspan)) if name == "math" => {
                self.pos += 1;
                let e = parse_block_with(
                    inner,
                    gspan,
                    false,
                    self.allow_hints_ext,
                    self.let_ctx.as_deref_mut(),
                )?;
                Ok(Expr { kind: ExprKind::Math(Box::new(e)), span: join(span, gspan) })
            }
            _ => Ok(Expr { kind: ExprKind::Ident(name), span }),
        }
    }

    /// Parses the rest of a macro invocation `name!(..)` after `name`. Only
    /// `matches!(scrutinee, pat [if guard])`, with an optional trailing comma,
    /// is supported; it becomes the arms `pat [if guard] => true` and
    /// `_ => false` over `scrutinee`.
    fn parse_macro(&mut self, name: String, span: Span) -> Result<Expr, Diagnostic> {
        self.pos += 1;
        let Some(Tok::Group(delim, inner, gspan)) = self.next() else {
            unreachable!("the caller saw a group after the `!`");
        };
        let full = join(span, gspan);
        if name != "matches" || delim != Delimiter::Parenthesis {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                full,
                format!("the macro `{name}!` is not supported in profile v1 specifications"),
            )
            .help("the only supported macro is `matches!(e, pattern)`"));
        }
        let toks = tokenize(inner);
        let mut parts: Vec<&[Tok]> = toks.split(|t| t.is_op(",")).collect();
        if parts.len() == 3 && parts[2].is_empty() {
            parts.pop();
        }
        let arity = || {
            Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                full,
                "`matches!` takes an expression and a pattern, as in `matches!(e, 0..=9)`",
            )
        };
        let [scrutinee, pattern] = parts[..] else {
            return Err(arity());
        };
        if scrutinee.is_empty() || pattern.is_empty() {
            return Err(arity());
        }
        let scrutinee = ExprParser {
            toks: scrutinee.to_vec(),
            pos: 0,
            end_span: gspan,
            in_cond: false,
            allow_hints_ext: self.allow_hints_ext,
            let_ctx: self.let_ctx.as_deref_mut(),
        }
        .parse_all()?;
        let (pat_toks, guard) =
            split_guard(pattern, gspan, self.allow_hints_ext, self.let_ctx.as_deref_mut())?;
        let (at, pats) = parse_arm_pattern(pat_toks, gspan)?;
        let catch_all = pats.iter().any(|p| matches!(p.kind, PatKind::Wild | PatKind::Bind(_)));
        if catch_all && guard.is_none() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                full,
                "this `matches!` pattern matches every value",
            )
            .help("write `true`, or add a guard"));
        }
        let pat_span =
            join(at.as_ref().map_or(pats[0].span, |(_, s)| *s), pats[pats.len() - 1].span);
        let arms = vec![
            Arm {
                at,
                pats,
                guard,
                body: Expr { kind: ExprKind::Bool(true), span: full },
                span: full,
            },
            Arm {
                at: None,
                pats: vec![Pat { kind: PatKind::Wild, span: pat_span }],
                guard: None,
                body: Expr { kind: ExprKind::Bool(false), span: full },
                span: full,
            },
        ];
        Ok(Expr { kind: ExprKind::Matches(Box::new(scrutinee), arms), span: full })
    }

    /// Parses the rest of `if cond { a } else { b }` after the `if` keyword,
    /// including any `else if` chain. Unlike a Rust `if` statement, a
    /// specification `if` is an expression, so its `else` branch is required.
    fn parse_if(&mut self, if_span: Span) -> Result<Expr, Diagnostic> {
        if let Some(Tok::Group(Delimiter::Brace, _, gspan)) = self.peek() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                *gspan,
                "expected a condition after `if`",
            ));
        }
        let outer = std::mem::replace(&mut self.in_cond, true);
        let cond = self.parse(0);
        self.in_cond = outer;
        let cond = cond?;
        let then = self.parse_branch(if_span, "the `if` condition")?;
        let else_span = match self.peek() {
            Some(Tok::Ident(name, s)) if name == "else" => *s,
            _ => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    join(if_span, then.span),
                    "`if` without `else`",
                )
                .help(
                    "a specification `if` is an expression, so it needs an `else` branch: \
                     `if c { a } else { b }`",
                ));
            }
        };
        self.pos += 1;
        let otherwise = match self.peek().cloned() {
            Some(Tok::Ident(name, s)) if name == "if" => {
                self.pos += 1;
                self.parse_if(s)?
            }
            _ => self.parse_branch(else_span, "`else`")?,
        };
        let span = join(if_span, otherwise.span);
        Ok(Expr { kind: ExprKind::If(Box::new(cond), Box::new(then), Box::new(otherwise)), span })
    }

    /// Parses the rest of `match scrutinee { pat => body, .. }` after the
    /// `match` keyword. As with an `if` condition, the scrutinee ends at the
    /// first `{`.
    fn parse_match(&mut self, kw_span: Span) -> Result<Expr, Diagnostic> {
        if let Some(Tok::Group(Delimiter::Brace, _, gspan)) = self.peek() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                *gspan,
                "expected a scrutinee after `match`",
            ));
        }
        let outer = std::mem::replace(&mut self.in_cond, true);
        let scrutinee = self.parse(0);
        self.in_cond = outer;
        let scrutinee = scrutinee?;
        let (inner, gspan) = match self.next() {
            Some(Tok::Group(Delimiter::Brace, inner, gspan)) => (inner, gspan),
            other => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    other.map_or(kw_span, |t| t.span()),
                    "expected `{` after the `match` scrutinee",
                ))
            }
        };
        let arms =
            parse_arms_with(inner, gspan, self.allow_hints_ext, self.let_ctx.as_deref_mut())?;
        let span = join(kw_span, gspan);
        Ok(Expr { kind: ExprKind::Match(Box::new(scrutinee), arms), span })
    }

    /// Parses one `{ .. }` branch of an `if`, a block that may hold `let`
    /// statements before its expression.
    fn parse_branch(&mut self, after: Span, what: &str) -> Result<Expr, Diagnostic> {
        match self.next() {
            Some(Tok::Group(Delimiter::Brace, inner, gspan)) => parse_block_with(
                inner,
                gspan,
                false,
                self.allow_hints_ext,
                self.let_ctx.as_deref_mut(),
            ),
            other => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                other.map_or(after, |t| t.span()),
                format!("expected `{{` after {what}"),
            )),
        }
    }

    /// Parses the target integer type of an `as` cast.
    fn parse_cast_ty(&mut self, as_span: Span) -> Result<(IntTy, Span), Diagnostic> {
        let (t, name, s) = match self.next() {
            Some(Tok::Ident(name, s)) => {
                if let Some(t) = int_ty(&name) {
                    (t, name, s)
                } else if name == "bool" {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_TYPE_MISMATCH",
                        s,
                        "cannot cast to `bool` with `as`",
                    )
                    .help("compare with `!= 0` instead"));
                } else {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        s,
                        format!("unsupported `as` cast target type `{name}`"),
                    )
                    .help("profile v1 `as` casts support fixed-width integer targets"));
                }
            }
            Some(Tok::Group(Delimiter::Parenthesis, inner, s)) if inner.is_empty() => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    s,
                    "cannot cast to `()` with `as`",
                ));
            }
            Some(Tok::Op(op, s)) if op == "*" || op == "&" => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    s,
                    "pointer and reference casts are not supported in profile v1",
                )
                .help("profile v1 `as` casts support fixed-width integer targets"));
            }
            Some(other) => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    other.span(),
                    "expected an integer type after `as`",
                ));
            }
            None => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    as_span,
                    "expected an integer type after `as`",
                ));
            }
        };
        // As in Rust, `<` or `<<` after the type would open its generic
        // arguments rather than compare or shift.
        if let Some(Tok::Op(op, op_span)) = self.peek() {
            if op == "<" || op == "<<" {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    *op_span,
                    format!("`{op}` after a cast is read as generic arguments of `{name}`"),
                )
                .help(format!("parenthesize the cast, as in `(x as {name}) {op} y`")));
            }
        }
        Ok((t, s))
    }

    /// Parses the rest of `T::MIN`, `T::MAX`, or `T::BITS` after the integer
    /// type name `T`. Any other path, a longer path, or a call is rejected,
    /// so a specification names only constants whose values the lowering
    /// knows.
    fn parse_int_const(&mut self, t: IntTy, span: Span) -> Result<Expr, Diagnostic> {
        let colons = self.next().expect("caller peeked `::`");
        let (name, end) = match self.next() {
            Some(Tok::Ident(name, end)) => (name, end),
            Some(other) => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                    join(span, other.span()),
                    "paths are not supported in profile v1 specifications",
                )
                .help(INT_CONST_HELP));
            }
            None => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    join(span, colons.span()),
                    "expected a constant name after `::`",
                )
                .help(INT_CONST_HELP));
            }
        };
        let full = join(span, end);
        let Some(c) = IntConst::from_rust_name(&name) else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                full,
                format!(
                    "`{}::{name}` is not supported in profile v1 specifications",
                    t.rust_name()
                ),
            )
            .help(INT_CONST_HELP));
        };
        match self.peek() {
            Some(tok) if tok.is_op("::") => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                join(full, tok.span()),
                "paths are not supported in profile v1 specifications",
            )
            .help(INT_CONST_HELP)),
            Some(Tok::Group(Delimiter::Parenthesis, _, gspan)) => Err(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                join(full, *gspan),
                format!("`{}::{name}` is a constant, not a function", t.rust_name()),
            )
            .help(INT_CONST_HELP)),
            _ => Ok(Expr { kind: ExprKind::IntConst(t, c), span: full }),
        }
    }
    /// Parses a method call `.name(args)` or field / tuple-index projection
    /// `.field` / `.0` / `.0.1` after `receiver`.
    fn parse_method(&mut self, receiver: Expr, dot_span: Span) -> Result<Expr, Diagnostic> {
        if let ExprKind::Cast(..) = receiver.kind {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                dot_span,
                "a cast cannot be followed by a method call",
            )
            .help("parenthesize the cast, as in `(x as u8).min(y)`"));
        }
        reject_unparenthesized(&receiver, ".", dot_span)?;
        self.pos += 1;
        let (name, member_span) = match self.next() {
            Some(Tok::Ident(name, s)) => (name, s),
            Some(Tok::Lit(lit, s)) => {
                let raw = lit.to_string();
                let full = join(receiver.span, s);
                if is_valid_tuple_index(&raw) {
                    return Ok(Expr { kind: ExprKind::Field(Box::new(receiver), raw), span: full });
                }
                if let Some((a, b)) = raw.split_once('.') {
                    if is_valid_tuple_index(a) && is_valid_tuple_index(b) {
                        let inner = Expr {
                            kind: ExprKind::Field(Box::new(receiver), a.to_owned()),
                            span: full,
                        };
                        return Ok(Expr {
                            kind: ExprKind::Field(Box::new(inner), b.to_owned()),
                            span: full,
                        });
                    }
                }
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    join(dot_span, s),
                    format!("invalid tuple field index `{raw}` after `.`"),
                )
                .help(
                    "use a non-negative decimal field index without leading zeros, as in `x.0`",
                ));
            }
            Some(other) => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    join(dot_span, other.span()),
                    "expected a field name, tuple index, or method name after `.`",
                ));
            }
            None => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    dot_span,
                    "expected a method name after `.`",
                ));
            }
        };
        let Some(Tok::Group(Delimiter::Parenthesis, inner, gspan)) = self.peek().cloned() else {
            let full = join(receiver.span, member_span);
            return Ok(Expr { kind: ExprKind::Field(Box::new(receiver), name), span: full });
        };
        self.pos += 1;
        let args =
            parse_args_with(inner, gspan, self.allow_hints_ext, self.let_ctx.as_deref_mut())?;
        let span = join(receiver.span, gspan);
        Ok(Expr { kind: ExprKind::Method(name, Box::new(receiver), args), span })
    }
}

/// Parses the arms of a `match`: `pat => body` separated by commas. As in
/// Rust, a body that starts with `{` is a block that ends at its `}` and
/// needs no comma after it; other bodies, including `if` and `match`
/// expressions, need one before the next arm.
fn parse_arms_with(
    stream: TokenStream,
    span: Span,
    allow_hints_ext: bool,
    mut let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<Vec<Arm>, Diagnostic> {
    let toks = tokenize(stream);
    let syntax = |span: Span, msg: &str| Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", span, msg);
    let mut arms = Vec::new();
    let mut i = 0;
    // Whether the previous arm was a block with no comma after it.
    let mut after_block = false;
    while i < toks.len() {
        let arrow = match toks[i..].iter().position(|t| t.is_op("=>") || t.is_op(",")) {
            Some(p) if toks[i + p].is_op("=>") => i + p,
            found => {
                let at = found.map_or(toks[toks.len() - 1].span(), |p| toks[i + p].span());
                let d = syntax(at, "expected `=>` after the pattern of a `match` arm");
                return Err(if after_block {
                    d.help(
                        "a `{ .. }` arm body ends at its `}`, so nothing may follow it \
                         but a comma or the next arm; move the rest of the body inside \
                         the braces",
                    )
                } else {
                    d
                });
            }
        };
        let (pat_toks, guard) =
            split_guard(&toks[i..arrow], span, allow_hints_ext, let_ctx.as_deref_mut())?;
        let (at, pats) = parse_arm_pattern(pat_toks, toks[arrow].span())?;
        i = arrow + 1;
        let block_body = match toks.get(i) {
            Some(Tok::Group(Delimiter::Brace, inner, g)) => Some((inner.clone(), *g)),
            _ => None,
        };
        after_block = block_body.is_some();
        let body = if let Some((inner, g)) = block_body {
            i += 1;
            parse_block_with(inner, g, false, allow_hints_ext, let_ctx.as_deref_mut())?
        } else {
            let end = toks[i..].iter().position(|t| t.is_op(",")).map_or(toks.len(), |p| i + p);
            if end == i {
                return Err(syntax(toks[arrow].span(), "expected an expression after `=>`"));
            }
            let body = ExprParser {
                toks: toks[i..end].to_vec(),
                pos: 0,
                end_span: span,
                in_cond: false,
                allow_hints_ext,
                let_ctx: let_ctx.as_deref_mut(),
            }
            .parse_all()?;
            i = end;
            body
        };
        if toks.get(i).is_some_and(|t| t.is_op(",")) {
            i += 1;
            after_block = false;
        }
        let arm_span = join(at.as_ref().map_or(pats[0].span, |(_, s)| *s), body.span);
        arms.push(Arm { at, pats, guard, body, span: arm_span });
    }
    if arms.is_empty() {
        return Err(Diagnostic::new(
            "E_ANNEAL_NON_EXHAUSTIVE_MATCH",
            span,
            "a `match` must have at least one arm",
        ));
    }
    Ok(arms)
}

/// Splits an arm's tokens `pat [if guard]` into the pattern's tokens and the
/// parsed guard, if any: the guard runs from the first top-level `if` to the
/// end of `toks`.
fn split_guard<'a>(
    toks: &'a [Tok],
    span: Span,
    allow_hints_ext: bool,
    let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<(&'a [Tok], Option<Expr>), Diagnostic> {
    let Some(at) = toks.iter().position(|t| matches!(t, Tok::Ident(k, _) if k == "if")) else {
        return Ok((toks, None));
    };
    if at + 1 == toks.len() {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            toks[at].span(),
            "expected a guard after `if`",
        ));
    }
    let guard = ExprParser {
        toks: toks[at + 1..].to_vec(),
        pos: 0,
        end_span: span,
        in_cond: false,
        allow_hints_ext,
        let_ctx,
    }
    .parse_all()?;
    Ok((&toks[..at], Some(guard)))
}

/// The diagnostic for an unsupported pattern.
fn unsupported_pat(span: Span, msg: &str) -> Diagnostic {
    Diagnostic::new("E_ANNEAL_SPEC_UNSUPPORTED_EXPR", span, msg).help(
        "a pattern may be `_`, a name, `true`, `false`, an integer or byte literal, an integer \
         constant such as `u8::MAX`, an inclusive range of them such as `0..=9`, or several of \
         the literals and ranges joined with `|`, and a name may bind any but `_` or a name, as \
         in `n @ 1..=9` or `n @ (2 | 4)`",
    )
}

/// An arm's `name @` binding, if it has one, and its alternatives.
type ArmPattern = (Option<(String, Span)>, Vec<Pat>);

/// Parses an arm's whole pattern: a pattern, or `name @ pattern`, where an
/// or-pattern after `@` must be parenthesized, as Rust would otherwise
/// read `n @ 1 | 2` as `(n @ 1) | 2`.
fn parse_arm_pattern(toks: &[Tok], arrow: Span) -> Result<ArmPattern, Diagnostic> {
    let [Tok::Ident(name, span), at, rest @ ..] = toks else {
        return Ok((None, parse_pats(toks, arrow)?));
    };
    if !at.is_op("@") {
        return Ok((None, parse_pats(toks, arrow)?));
    }
    if name == "_" || matches!(name.as_str(), "mut" | "ref" | "box") || name.starts_with("r#") {
        return Err(unsupported_pat(*span, "unsupported pattern"));
    }
    let inner;
    let sub = match rest {
        [] => {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                at.span(),
                "expected a pattern after `@`",
            ));
        }
        [Tok::Group(Delimiter::Parenthesis, stream, _)] => {
            inner = tokenize(stream.clone());
            &inner[..]
        }
        _ => {
            if let Some(bar) = rest.iter().find(|t| t.is_op("|")) {
                return Err(unsupported_pat(
                    bar.span(),
                    &format!("parenthesize the alternatives that `{name} @` binds"),
                )
                .help(format!(
                    "write `{name} @ (a | b)`, which binds `{name}` in every alternative"
                )));
            }
            rest
        }
    };
    if let Some(t) = sub.iter().find(|t| t.is_op("@")) {
        return Err(unsupported_pat(t.span(), "nested `@` bindings are not supported"));
    }
    let pats = parse_pats(sub, arrow)?;
    if let Some(p) = pats.iter().find(|p| matches!(p.kind, PatKind::Wild | PatKind::Bind(_))) {
        return Err(unsupported_pat(
            p.span,
            &format!("`{name} @` must bind a pattern other than `_` or a name; write `{name}`"),
        ));
    }
    Ok((Some((name.clone(), *span)), pats))
}

/// Parses an arm's pattern: one or more alternatives separated by `|`.
fn parse_pats(toks: &[Tok], arrow: Span) -> Result<Vec<Pat>, Diagnostic> {
    let unsupported = unsupported_pat;
    if let Some(t) = toks.iter().find(|t| t.is_op("@")) {
        return Err(unsupported(
            t.span(),
            "a binding `name @ ..` must cover the whole pattern, as in `n @ (1 | 2)`",
        ));
    }
    if let Some(t) = toks.iter().find(|t| matches!(t, Tok::Ident(k, _) if k == "if")) {
        return Err(unsupported(
            t.span(),
            "a guard must follow the whole pattern of its arm, as in `p if c => ..`",
        ));
    }
    if toks.is_empty() {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            arrow,
            "expected a pattern before `=>`",
        ));
    }
    let alts: Vec<&[Tok]> = toks.split(|t| t.is_op("|")).collect();
    let mut pats = Vec::new();
    for alt in &alts {
        let span = match (alt.first(), alt.last()) {
            (Some(a), Some(b)) => join(a.span(), b.span()),
            _ => return Err(Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", arrow, "empty pattern")),
        };
        if let Some(at) = alt.iter().position(|t| t.is_op("..=") || t.is_op("..")) {
            let (lo, hi) = (&alt[..at], &alt[at + 1..]);
            if !alt[at].is_op("..=") || lo.is_empty() || hi.is_empty() {
                return Err(unsupported(
                    span,
                    "only inclusive range patterns `lo..=hi`, with both bounds, are supported",
                ));
            }
            let bound = |toks: &[Tok]| -> Result<Pat, Diagnostic> {
                let span = join(toks[0].span(), toks[toks.len() - 1].span());
                match int_pat_toks(toks, &unsupported)? {
                    Some(kind) => Ok(Pat { kind, span }),
                    None => Err(unsupported(
                        span,
                        "a range bound must be an integer literal or an integer constant",
                    )),
                }
            };
            let kind = PatKind::Range(Box::new(bound(lo)?), Box::new(bound(hi)?));
            pats.push(Pat { kind, span });
            continue;
        }
        if let Some(kind) = int_pat_toks(alt, &unsupported)? {
            pats.push(Pat { kind, span });
            continue;
        }
        let kind = match *alt {
            [Tok::Ident(n, _)] if n == "_" => PatKind::Wild,
            [Tok::Ident(n, _)] if n == "true" || n == "false" => PatKind::Bool(n == "true"),
            [Tok::Ident(n, s)]
                if matches!(n.as_str(), "mut" | "ref" | "box") || n.starts_with("r#") =>
            {
                return Err(unsupported(*s, "unsupported pattern"));
            }
            [Tok::Ident(n, _)] => PatKind::Bind(n.clone()),
            _ => return Err(unsupported(span, "unsupported pattern")),
        };
        pats.push(Pat { kind, span });
    }
    if pats.len() > 1 {
        if let Some(p) = pats.iter().find(|p| matches!(p.kind, PatKind::Wild | PatKind::Bind(_))) {
            return Err(unsupported(
                p.span,
                "`_` and names cannot be alternatives of an or-pattern",
            ));
        }
    }
    Ok(pats)
}

/// The integer pattern that `toks` spell, if they spell one: an integer
/// literal, possibly negated, or an integer constant such as `u8::MAX`.
fn int_pat_toks(
    toks: &[Tok],
    unsupported: &dyn Fn(Span, &str) -> Diagnostic,
) -> Result<Option<PatKind>, Diagnostic> {
    Ok(Some(match toks {
        [Tok::Lit(l, s)] => int_pat(l, *s, false, unsupported)?,
        [minus, Tok::Lit(l, s)] if minus.is_op("-") => int_pat(l, *s, true, unsupported)?,
        [Tok::Ident(t, _), colons, Tok::Ident(c, _)] if colons.is_op("::") => {
            match (int_ty(t), IntConst::from_rust_name(c)) {
                (Some(t), Some(c)) => PatKind::IntConst(t, c),
                _ => {
                    let span = join(toks[0].span(), toks[2].span());
                    return Err(unsupported(span, "unsupported pattern"));
                }
            }
        }
        _ => return Ok(None),
    }))
}

fn int_pat(
    lit: &proc_macro2::Literal,
    span: Span,
    neg: bool,
    unsupported: &dyn Fn(Span, &str) -> Diagnostic,
) -> Result<PatKind, Diagnostic> {
    match parse_literal(lit.clone(), span)?.kind {
        ExprKind::Int(mag, suffix) => Ok(PatKind::Int { neg, mag, suffix }),
        _ => Err(unsupported(span, "unsupported pattern")),
    }
}

/// Parses the contents of a block: zero or more `let name [: ty] = init;`
/// statements followed by the block's value, an expression with no trailing
/// `;`. Every block shares this form: an expression-position block (which
/// must bind at least one name, since `{ e }` alone would only obscure `e`),
/// an `if` branch, `math { .. }`, and a `#[anneal::pure]` helper body.
fn parse_block_with(
    stream: TokenStream,
    span: Span,
    require_let: bool,
    allow_hints_ext: bool,
    mut let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<Expr, Diagnostic> {
    let toks = tokenize(stream);
    let mut stmts: Vec<&[Tok]> = toks.split(|t| t.is_op(";")).collect();
    let tail = stmts.pop().expect("`split` yields at least one part");
    if tail.is_empty() && !stmts.is_empty() {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            stmts.last().and_then(|s| s.last()).map_or(span, Tok::span),
            "a block must end with an expression, not `;`",
        )
        .help("remove the final `;`: the block's value is its last expression"));
    }
    if require_let && stmts.is_empty() {
        return Err(Diagnostic::new(
            "E_ANNEAL_IMPURE_SPEC_EXPR",
            span,
            "block expressions are not allowed in a specification",
        )
        .help(
            "a block must bind a name, as in `{ let x = e; x }`; only `math { ... }` and the \
             branches of an `if` may hold a bare expression",
        ));
    }
    let mut bindings = Vec::new();
    for stmt in stmts {
        bindings.push(parse_let_with(stmt, span, allow_hints_ext, let_ctx.as_deref_mut())?);
    }
    let mut body = ExprParser {
        toks: tail.to_vec(),
        pos: 0,
        end_span: span,
        in_cond: false,
        allow_hints_ext,
        let_ctx,
    }
    .parse_all()?;
    for b in bindings.into_iter().rev() {
        let span = join(b.name_span, body.span);
        body = Expr { kind: ExprKind::Let(Box::new(b), Box::new(body)), span };
    }
    Ok(body)
}

/// Parses one `let name [: ty] = init` statement (without its `;`).
fn parse_let_with(
    stmt: &[Tok],
    block_span: Span,
    allow_hints_ext: bool,
    mut let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<LetBinding, Diagnostic> {
    let impure = |span: Span, msg: &str| Diagnostic::new("E_ANNEAL_IMPURE_SPEC_EXPR", span, msg);
    let syntax = |span: Span, msg: String| Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", span, msg);
    let let_span = match stmt.first() {
        Some(Tok::Ident(kw, s)) if kw == "let" => *s,
        Some(t) => {
            return Err(syntax(
                t.span(),
                "only `let` statements may come before the final expression of a block".into(),
            ))
        }
        None => return Err(syntax(block_span, "expected a `let` statement before `;`".into())),
    };
    let (name, name_span) = match stmt.get(1) {
        Some(Tok::Ident(n, s)) if n == "mut" => {
            return Err(impure(
                *s,
                "`let mut` is not allowed: specification bindings are immutable",
            ))
        }
        Some(Tok::Ident(n, s)) if n != "_" && !n.starts_with("r#") => (n.clone(), *s),
        Some(t) => {
            return Err(impure(t.span(), "a `let` statement may bind only a simple identifier")
                .help("patterns, `_`, and raw identifiers are not supported"))
        }
        None => return Err(syntax(let_span, "expected a name after `let`".into())),
    };
    let mut rest = &stmt[2..];
    let mut ty = None;
    if rest.first().is_some_and(|t| t.is_op(":")) {
        let (t, after) = match rest {
            [_, Tok::Group(Delimiter::Parenthesis, inner, _), after @ ..] if inner.is_empty() => {
                (Ty::Unit, after)
            }
            [_, Tok::Ident(first, first_span), ..] => {
                let mut segs: Vec<(&str, Span)> = vec![(first.as_str(), *first_span)];
                let mut idx = 2;
                while idx + 1 < rest.len() && rest[idx].is_op("::") {
                    if let Tok::Ident(seg, seg_span) = &rest[idx + 1] {
                        segs.push((seg.as_str(), *seg_span));
                        idx += 2;
                    } else {
                        break;
                    }
                }
                let path_span = join(segs[0].1, segs[segs.len() - 1].1);
                if rest.get(idx).is_some_and(|t| t.is_op("<")) {
                    let rendered = segs.iter().map(|(s, _)| *s).collect::<Vec<_>>().join("::");
                    let seg_names: Vec<String> =
                        segs.iter().map(|(s, _)| (*s).to_string()).collect();
                    let span = join(path_span, rest[idx].span());
                    if is_builtin_enum_path(&seg_names) {
                        return Err(enum_deferred_diag(span, &rendered));
                    }
                    return Err(Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        span,
                        format!(
                            "generic type `{rendered}<...>` is not supported in `let` \
                             annotations"
                        ),
                    ));
                }
                let resolved = parse_let_type_path(&segs, path_span, let_ctx.as_deref_mut())?;
                (resolved, &rest[idx..])
            }
            [_, Tok::Op(op, s), ..] if op == "*" => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    *s,
                    "raw pointer types are not supported in `let` annotations",
                )
                .help("raw pointers and raw-pointer field dereferences are not supported"));
            }
            [_, t, ..] => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_TYPE",
                    t.span(),
                    "a `let` type annotation must be `bool`, `()`, a fixed-width integer, or a \
                     file-local struct",
                ))
            }
            [colon] => return Err(syntax(colon.span(), "expected a type after `:`".into())),
            [] => unreachable!("`rest` starts with `:`"),
        };
        ty = Some(t);
        rest = after;
    }
    let init = match rest {
        [eq, init @ ..] if eq.is_op("=") => {
            if init.is_empty() {
                return Err(syntax(eq.span(), "expected an expression after `=`".into()));
            }
            init
        }
        [t @ Tok::Group(..), ..] => {
            return Err(impure(t.span(), "a `let` statement may bind only a simple identifier")
                .help("patterns, `_`, and raw identifiers are not supported"))
        }
        [t, ..] => return Err(syntax(t.span(), format!("expected `=` after `{name}`"))),
        [] => {
            return Err(syntax(name_span, format!("`let {name}` needs an initializer"))
                .help("write `let x = e;`"))
        }
    };
    // In an initializer, every `else` belongs to an `if` unless the
    // statement is a `let ... else`.
    let count = |kw: &str| init.iter().filter(|t| matches!(t, Tok::Ident(k, _) if k == kw)).count();
    if count("else") > count("if") {
        let s = init.iter().rev().find(|t| matches!(t, Tok::Ident(k, _) if k == "else"));
        return Err(impure(
            s.map_or(name_span, Tok::span),
            "`let ... else` is not allowed in a specification",
        ));
    }
    let init = ExprParser {
        toks: init.to_vec(),
        pos: 0,
        end_span: block_span,
        in_cond: false,
        allow_hints_ext,
        let_ctx,
    }
    .parse_all()?;
    Ok(LetBinding { name, ty, init, name_span })
}

/// Parses the type path in `let x: T`: `bool`, a fixed-width integer, or (when
/// a file-local type context is active) a file-local struct or `Self`.
fn parse_let_type_path(
    segs: &[(&str, Span)],
    span: Span,
    let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<Ty, Diagnostic> {
    if segs.len() == 1 {
        let name = segs[0].0;
        if name == "bool" {
            return Ok(Ty::Bool);
        }
        if let Some(t) = int_ty(name) {
            return Ok(Ty::Int(t));
        }
    }
    if let Some(ctx) = let_ctx {
        let mut path_segs = syn::punctuated::Punctuated::new();
        for &(seg, seg_span) in segs {
            let ident = syn::parse_str::<syn::Ident>(seg)
                .map(|mut id| {
                    id.set_span(seg_span);
                    id
                })
                .map_err(|_| {
                    Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        seg_span,
                        format!("unsupported `let` type `{seg}`"),
                    )
                })?;
            path_segs.push(syn::PathSegment { ident, arguments: syn::PathArguments::None });
        }
        let syn_ty = syn::Type::Path(syn::TypePath {
            qself: None,
            path: syn::Path { leading_colon: None, segments: path_segs },
        });
        return ctx.resolve_type(&syn_ty);
    }
    let rendered = segs.iter().map(|(s, _)| *s).collect::<Vec<_>>().join("::");
    Err(Diagnostic::new(
        "E_ANNEAL_UNSUPPORTED_TYPE",
        span,
        format!("unsupported `let` type `{rendered}`"),
    )
    .help("a `let` type annotation must be `bool`, `()`, a fixed-width integer, or a file-local struct"))
}

fn unexpected(t: &Tok) -> Diagnostic {
    let what = match t {
        Tok::Ident(s, _) | Tok::Op(s, _) => format!("`{s}`"),
        Tok::Lit(l, _) => format!("`{l}`"),
        Tok::Group(..) => "group".to_string(),
    };
    Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", t.span(), format!("unexpected {what}"))
}

/// Splits `stream` at top-level commas, preserving empty slots (used where
/// trailing commas or empty tuple components must fail closed).
fn split_commas_strict(stream: TokenStream) -> Vec<TokenStream> {
    let mut parts = vec![TokenStream::new()];
    for tt in stream {
        if matches!(&tt, TokenTree::Punct(p) if p.as_char() == ',') {
            parts.push(TokenStream::new());
        } else {
            parts.last_mut().unwrap().extend([tt]);
        }
    }
    parts
}

/// Splits `stream` at top-level commas.
fn split_commas(stream: TokenStream) -> Vec<TokenStream> {
    let mut parts = split_commas_strict(stream);
    if parts.last().is_some_and(TokenStream::is_empty) {
        parts.pop();
    }
    parts
}

fn parse_args_with(
    stream: TokenStream,
    span: Span,
    allow_hints_ext: bool,
    mut let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<Vec<Expr>, Diagnostic> {
    split_commas(stream)
        .into_iter()
        .map(|part| {
            ExprParser {
                toks: tokenize(part),
                pos: 0,
                end_span: span,
                in_cond: false,
                allow_hints_ext,
                let_ctx: let_ctx.as_deref_mut(),
            }
            .parse_all()
        })
        .collect()
}

fn parse_literal(lit: proc_macro2::Literal, span: Span) -> Result<Expr, Diagnostic> {
    match syn::Lit::new(lit) {
        syn::Lit::Bool(b) => Ok(Expr { kind: ExprKind::Bool(b.value), span }),
        syn::Lit::Byte(b) => {
            if !b.suffix().is_empty() {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    span,
                    format!("byte literal cannot have suffix `{}`", b.suffix()),
                ));
            }
            Ok(Expr { kind: ExprKind::Int(u128::from(b.value()), Some(IntTy::U8)), span })
        }
        syn::Lit::Int(i) => {
            let value = i.base10_parse::<u128>().map_err(|e| {
                Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", span, format!("invalid integer: {e}"))
            })?;
            let suffix = match i.suffix() {
                "" => None,
                s => Some(int_ty(s).ok_or_else(|| {
                    Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        span,
                        format!("unsupported integer suffix `{s}`"),
                    )
                })?),
            };
            Ok(Expr { kind: ExprKind::Int(value, suffix), span })
        }
        _ => Err(Diagnostic::new(
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            span,
            "only integer, byte, and boolean literals are supported in profile v1",
        )),
    }
}

/// Parses an expression from a token stream.
pub fn parse_expr(stream: TokenStream, span: Span) -> Result<Expr, Diagnostic> {
    ExprParser::new(stream, span).parse_all()
}

/// Parses a hint / type-invariant expression (allowing field, deref, index,
/// and model view syntax).
pub fn parse_hint_expr(stream: TokenStream, span: Span) -> Result<Expr, Diagnostic> {
    ExprParser::new_hint(stream, span).parse_all()
}

pub fn int_ty(name: &str) -> Option<IntTy> {
    match name {
        "u8" => Some(IntTy { bits: 8, signed: false, pointer_sized: false }),
        "u16" => Some(IntTy { bits: 16, signed: false, pointer_sized: false }),
        "u32" => Some(IntTy { bits: 32, signed: false, pointer_sized: false }),
        "u64" => Some(IntTy { bits: 64, signed: false, pointer_sized: false }),
        "u128" => Some(IntTy { bits: 128, signed: false, pointer_sized: false }),
        "usize" => Some(IntTy { bits: 64, signed: false, pointer_sized: true }),
        "i8" => Some(IntTy { bits: 8, signed: true, pointer_sized: false }),
        "i16" => Some(IntTy { bits: 16, signed: true, pointer_sized: false }),
        "i32" => Some(IntTy { bits: 32, signed: true, pointer_sized: false }),
        "i64" => Some(IntTy { bits: 64, signed: true, pointer_sized: false }),
        "i128" => Some(IntTy { bits: 128, signed: true, pointer_sized: false }),
        "isize" => Some(IntTy { bits: 64, signed: true, pointer_sized: true }),
        _ => None,
    }
}

/// Parses the arguments of one `anneal::spec(...)` attribute.
pub fn parse_clauses(stream: TokenStream, span: Span) -> Result<Vec<SpannedClause>, Diagnostic> {
    let (clauses, deferred) = parse_clauses_deferred_with(stream, span, None)?;
    if let Some(d) = deferred.into_iter().next() {
        return Err(d);
    }
    Ok(clauses)
}

/// Parses the arguments of one `anneal::spec(...)` attribute, deferring
/// unsupported clause/expression diagnostics so unselected items in other
/// claims can still be collected for selection and identity checks.
fn parse_clauses_deferred_with(
    stream: TokenStream,
    span: Span,
    mut let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<(Vec<SpannedClause>, Vec<Diagnostic>), Diagnostic> {
    let mut clauses = Vec::new();
    let mut deferred = Vec::new();
    for part in split_commas(stream) {
        let toks = tokenize(part.clone());
        let Some(Tok::Ident(name, name_span)) = toks.first().cloned() else {
            let s = toks.first().map_or(span, Tok::span);
            return Err(Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", s, "expected a clause name"));
        };
        let clause_span = toks.iter().map(Tok::span).fold(name_span, join);
        let effect = |e| Ok(Clause::Effect(e));
        match (name.as_str(), &toks[1..]) {
            ("modifies" | "ensures_unwind" | "after_expiry", _) => {
                deferred.push(Diagnostic::new(
                    "E_ANNEAL_UNSUPPORTED_CLAUSE",
                    name_span,
                    format!("`{name}` is not supported by the profile v1 lowering yet"),
                ));
                continue;
            }
            ("requires", [Tok::Group(Delimiter::Parenthesis, inner, g)]) => {
                match ExprParser::new_with(inner.clone(), *g, let_ctx.as_deref_mut()).parse_all() {
                    Ok(e) => clauses
                        .push(SpannedClause { clause: Clause::Requires(e), span: clause_span }),
                    Err(d) => deferred.push(d),
                }
                continue;
            }
            ("safety_requires", [Tok::Group(Delimiter::Parenthesis, inner, g)]) => {
                match ExprParser::new_with(inner.clone(), *g, let_ctx.as_deref_mut()).parse_all() {
                    Ok(e) => clauses.push(SpannedClause {
                        clause: Clause::SafetyRequires(e),
                        span: clause_span,
                    }),
                    Err(d) => deferred.push(d),
                }
                continue;
            }
            ("ensures", [Tok::Group(Delimiter::Parenthesis, inner, g)]) => {
                match parse_ensures_with(inner.clone(), *g, let_ctx.as_deref_mut()) {
                    Ok(c) => clauses.push(SpannedClause { clause: c, span: clause_span }),
                    Err(d) => deferred.push(d),
                }
                continue;
            }
            ("max_steps", [eq, rest @ ..]) if eq.is_op("=") => {
                if rest.is_empty() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        eq.span(),
                        "expected an expression",
                    )
                    .help("write `max_steps = <expr>`"));
                }
                match (ExprParser {
                    toks: rest.to_vec(),
                    pos: 0,
                    end_span: clause_span,
                    in_cond: false,
                    allow_hints_ext: false,
                    let_ctx: let_ctx.as_deref_mut(),
                })
                .parse_all()
                {
                    Ok(e) => clauses
                        .push(SpannedClause { clause: Clause::MaxSteps(e), span: clause_span }),
                    Err(d) => deferred.push(d),
                }
                continue;
            }
            _ => {}
        }
        let clause: Result<Clause, Diagnostic> = match (name.as_str(), &toks[1..]) {
            ("total" | "terminates" | "no_panic" | "no_unwind" | "no_abort", _) => {
                Err(Diagnostic::new(
                    "E_ANNEAL_REDUNDANT_EFFECT_DEFAULT",
                    name_span,
                    format!(
                        "`{name}` is redundant: total, panic-free, abort-free normal return is \
                         already the default"
                    ),
                )
                .help(
                    "omit it (use bare `#[anneal::spec]` when no other clauses remain, or opt \
                     out with `may_diverge`, `may_panic`, or `may_unwind`)",
                ))
            }
            ("may_diverge", []) => effect(Effect::MayDiverge),
            ("may_unwind", []) => effect(Effect::MayUnwind),
            ("may_panic", []) => effect(Effect::MayPanic),
            ("may_abort", []) => effect(Effect::MayAbort),
            ("target", [eq, Tok::Lit(lit, lspan)]) if eq.is_op("=") => {
                match syn::Lit::new(lit.clone()) {
                    syn::Lit::Str(s) => Ok(Clause::Target(s.value())),
                    _ => Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        *lspan,
                        "`target` takes a string literal",
                    )),
                }
            }
            ("claim", [eq, Tok::Lit(lit, lspan)]) if eq.is_op("=") => {
                match syn::Lit::new(lit.clone()) {
                    syn::Lit::Str(s) => Ok(Clause::Claim(s.value())),
                    _ => Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        *lspan,
                        "`claim` takes a string literal",
                    )),
                }
            }
            ("vacuous_ok", [eq, Tok::Lit(lit, lspan)]) if eq.is_op("=") => {
                match syn::Lit::new(lit.clone()) {
                    syn::Lit::Str(s)
                        if !s.value().trim().is_empty()
                            && !s.value().chars().any(is_hidden_char) =>
                    {
                        Ok(Clause::VacuousOk(s.value()))
                    }
                    _ => Err(Diagnostic::new(
                        "E_ANNEAL_VACUOUS_OK_REASON",
                        *lspan,
                        "`vacuous_ok` requires a non-empty string literal `vacuous_ok = \"...\"` \
                         without control or invisible characters",
                    )),
                }
            }
            ("vacuous_ok", _) => Err(Diagnostic::new(
                "E_ANNEAL_VACUOUS_OK_REASON",
                clause_span,
                "`vacuous_ok` requires a non-empty string literal `vacuous_ok = \"...\"` \
                 without control or invisible characters",
            )),
            ("instantiate", [eq, Tok::Group(Delimiter::Bracket, inner, g)]) if eq.is_op("=") => {
                parse_instantiate(inner.clone(), *g).map(Clause::Instantiate)
            }
            ("lean", [colon, ..]) if colon.is_op(":") => Err(Diagnostic::new(
                "E_ANNEAL_RAW_LEAN_IN_SPEC",
                name_span,
                "`lean: \"...\"` is not allowed inside `#[anneal::spec(...)]`",
            )
            .help(
                "use `lean: \"...\"` only inside zero-TCB in-body hints (`loop_invariant!`, \
                 `proof_assert!`)",
            )),
            (
                "requires" | "safety_requires" | "ensures" | "may_diverge" | "may_unwind"
                | "may_panic" | "may_abort" | "max_steps" | "target" | "claim" | "instantiate",
                _,
            ) => {
                let mut d = Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    clause_span,
                    format!("malformed `{name}` clause"),
                );
                if name == "max_steps" {
                    d = d.help("write `max_steps = <expr>`");
                }
                Err(d)
            }
            _ => Err(Diagnostic::new(
                "E_ANNEAL_UNKNOWN_CLAUSE",
                name_span,
                format!("unknown specification clause `{name}`"),
            )),
        };
        clauses.push(SpannedClause { clause: clause?, span: clause_span });
    }
    Ok((clauses, deferred))
}

/// Parses the bracketed list of `instantiate = [["u8"], ["u32", "bool"]]`:
/// a non-empty list of non-empty lists of type names as string literals.
fn parse_instantiate(stream: TokenStream, span: Span) -> Result<Vec<Vec<String>>, Diagnostic> {
    let malformed = |s| {
        Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            s,
            "`instantiate` takes a non-empty list of non-empty lists of type names, \
             such as `[[\"u8\"], [\"u32\"]]`",
        )
    };
    let mut out = Vec::new();
    for part in split_commas(stream) {
        let toks = tokenize(part);
        let [Tok::Group(Delimiter::Bracket, inner, g)] = toks.as_slice() else {
            return Err(malformed(toks.first().map_or(span, Tok::span)));
        };
        let mut tys = Vec::new();
        for ty in split_commas(inner.clone()) {
            match tokenize(ty).as_slice() {
                [Tok::Lit(lit, lspan)] => match syn::Lit::new(lit.clone()) {
                    syn::Lit::Str(s) if !s.value().trim().is_empty() => tys.push(s.value()),
                    _ => return Err(malformed(*lspan)),
                },
                _ => return Err(malformed(*g)),
            }
        }
        if tys.is_empty() {
            return Err(malformed(*g));
        }
        out.push(tys);
    }
    if out.is_empty() {
        return Err(malformed(span));
    }
    Ok(out)
}

fn parse_ensures_with(
    stream: TokenStream,
    span: Span,
    let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<Clause, Diagnostic> {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let is_bar = |t: &TokenTree| matches!(t, TokenTree::Punct(p) if p.as_char() == '|');
    // `|ret| Q`, `|_| Q`, or `|| Q`; a missing closure head binds nothing.
    let (binder, skip) = match tts.as_slice() {
        [a, TokenTree::Ident(i), b, ..] if is_bar(a) && is_bar(b) => {
            (if i == "_" { None } else { Some(i.to_string()) }, 3)
        }
        [a, b, ..] if is_bar(a) && is_bar(b) => (None, 2),
        _ => (None, 0),
    };
    let body =
        ExprParser::new_with(tts[skip..].iter().cloned().collect(), span, let_ctx).parse_all()?;
    Ok(Clause::Ensures { binder, body })
}

/// Resolves a Rust type to a profile v1 specification type.
pub fn parse_type(ty: &syn::Type, self_ty: Option<Ty>) -> Result<Ty, Diagnostic> {
    match ty {
        syn::Type::Tuple(t) if t.elems.is_empty() => Ok(Ty::Unit),
        syn::Type::Paren(p) => parse_type(&p.elem, self_ty),
        syn::Type::Path(p) if p.qself.is_none() && p.path.get_ident().is_some() => {
            let name = p.path.get_ident().unwrap().to_string();
            match name.as_str() {
                "bool" => Ok(Ty::Bool),
                "Self" => self_ty.ok_or_else(|| {
                    Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        ty.span(),
                        "`Self` is only meaningful inside an `impl` block",
                    )
                }),
                n => int_ty(n).map(Ty::Int).ok_or_else(|| unsupported_type(ty)),
            }
        }
        _ => Err(unsupported_type(ty)),
    }
}

fn unsupported_type(ty: &syn::Type) -> Diagnostic {
    Diagnostic::new(
        "E_ANNEAL_UNSUPPORTED_TYPE",
        ty.span(),
        format!(
            "type `{}` is not supported by profile v1 specifications",
            ty.to_token_stream().to_string().replace(' ', "")
        ),
    )
    .help("profile v1 supports `bool`, `()`, fixed-width integers, and file-local structs")
}

fn enum_deferred_diag(span: Span, ty_str: &str) -> Diagnostic {
    Diagnostic::new(
        "E_ANNEAL_UNSUPPORTED_TYPE",
        span,
        format!(
            "enum type `{ty_str}` is not supported yet; enums, `Option`, and `Result` are \
             deferred to a follow-up phase"
        ),
    )
    .help("only file-local structs and tuple structs are supported for ADTs in this phase")
}

fn is_builtin_enum_path(segs: &[String]) -> bool {
    let strs: Vec<&str> = segs.iter().map(String::as_str).collect();
    matches!(
        strs.as_slice(),
        ["Option"]
            | ["Result"]
            | ["core", "option", "Option"]
            | ["std", "option", "Option"]
            | ["core", "result", "Result"]
            | ["std", "result", "Result"]
    )
}

#[derive(Clone, Copy)]
enum TypeDecl<'a> {
    Struct(&'a syn::ItemStruct),
    Union,
    Enum,
    Duplicate,
    /// A definition under `#[cfg(..)]`. Which definition a build sees, if
    /// any, depends on the configuration, which this parser does not know.
    CfgGated,
}

/// Whether `attrs` conditionally compile the item or field they are on:
/// `#[cfg(..)]`, or a `#[cfg_attr(.., ..)]` that may expand to one.
fn is_cfg_gated(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| meta_is_cfg(&attr.meta))
}

fn meta_is_cfg(meta: &syn::Meta) -> bool {
    if path_is_unraw_ident(meta.path(), "cfg") {
        return true;
    }
    let syn::Meta::List(ml) = meta else { return false };
    if !path_is_unraw_ident(&ml.path, "cfg_attr") {
        return false;
    }
    match syn::parse::Parser::parse2(
        syn::punctuated::Punctuated::<syn::Meta, Token![,]>::parse_terminated,
        ml.tokens.clone(),
    ) {
        // The first entry is the predicate; the rest are the attributes that
        // `cfg_attr` expands to.
        Ok(metas) => metas.iter().skip(1).any(meta_is_cfg),
        // Fail closed on a `cfg_attr` this parser cannot read.
        Err(_) => true,
    }
}

#[derive(Clone, PartialEq, Eq)]
struct UseAlias {
    target_mod: Vec<String>,
    target_name: String,
}

enum LookupResult<'a> {
    Found(Vec<String>, String, TypeDecl<'a>),
    Ambiguous,
    NotFound,
}

/// Pass-1 index of file-local `struct`, `union`, `enum`, and `use` items
/// across a single parsed Rust source file (including inline `mod { ... }`).
///
/// A name resolves only through what `rustc` resolves it through first: a
/// definition in the module, or an import of that name. Both are unique in
/// their module, so no other item can stand in for them. Glob imports
/// (`use path::*`) are never consulted. They rank below items that this
/// index cannot see (those a macro expands to) and import only what is
/// visible to the importing module, so following one could pick a struct
/// other than the one `rustc` picks, and with it other field positions.
struct FileTypeIndex<'a> {
    base_module: Vec<String>,
    decls: BTreeMap<(Vec<String>, String), TypeDecl<'a>>,
    /// `None` marks a name whose imports disagree or are under `#[cfg(..)]`.
    uses: BTreeMap<(Vec<String>, String), Option<UseAlias>>,
    /// The modules that contain a glob import, for diagnostics only.
    glob_mods: BTreeSet<Vec<String>>,
}

impl<'a> FileTypeIndex<'a> {
    fn from_items(items: &'a [syn::Item], base_module: &[String]) -> Self {
        let mut idx = Self {
            base_module: base_module.to_vec(),
            decls: BTreeMap::new(),
            uses: BTreeMap::new(),
            glob_mods: BTreeSet::new(),
        };
        idx.index_items(items, &[], false);
        idx
    }

    fn insert_decl(&mut self, cur_mod: &[String], name: String, decl: TypeDecl<'a>) {
        let key = (cur_mod.to_vec(), name);
        match self.decls.get_mut(&key) {
            Some(existing) => *existing = TypeDecl::Duplicate,
            None => {
                self.decls.insert(key, decl);
            }
        }
    }

    /// Indexes `items`, the contents of module `cur_mod`. `gated` is whether
    /// an enclosing inline module is under `#[cfg(..)]`, in which case
    /// another configuration may define the module's items elsewhere.
    fn index_items(&mut self, items: &'a [syn::Item], cur_mod: &[String], gated: bool) {
        for item in items {
            match item {
                syn::Item::Struct(s) => {
                    let decl = if gated || is_cfg_gated(&s.attrs) {
                        TypeDecl::CfgGated
                    } else {
                        TypeDecl::Struct(s)
                    };
                    self.insert_decl(cur_mod, s.ident.to_string(), decl);
                }
                syn::Item::Union(u) => {
                    self.insert_decl(cur_mod, u.ident.to_string(), TypeDecl::Union);
                }
                syn::Item::Enum(e) => {
                    self.insert_decl(cur_mod, e.ident.to_string(), TypeDecl::Enum);
                }
                syn::Item::Use(u) if u.leading_colon.is_none() => {
                    let gated = gated || is_cfg_gated(&u.attrs);
                    self.index_use_tree(cur_mod, &[], &u.tree, gated);
                }
                syn::Item::Mod(m) => {
                    if let Some((_, sub_items)) = &m.content {
                        let mut sub = cur_mod.to_vec();
                        sub.push(m.ident.to_string());
                        self.index_items(sub_items, &sub, gated || is_cfg_gated(&m.attrs));
                    }
                }
                _ => {}
            }
        }
    }

    fn resolve_mod_prefix(&self, cur_mod: &[String], prefix: &[String]) -> Option<Vec<String>> {
        if prefix.is_empty() {
            return Some(cur_mod.to_vec());
        }
        match prefix[0].as_str() {
            "crate" => {
                let rem = &prefix[1..];
                if rem.starts_with(&self.base_module) {
                    Some(rem[self.base_module.len()..].to_vec())
                } else {
                    None
                }
            }
            "self" => {
                let mut out = cur_mod.to_vec();
                out.extend_from_slice(&prefix[1..]);
                Some(out)
            }
            "super" => {
                let mut out = cur_mod.to_vec();
                for seg in prefix {
                    if seg == "super" {
                        out.pop()?;
                    } else {
                        out.push(seg.clone());
                    }
                }
                Some(out)
            }
            _ => {
                let mut out = cur_mod.to_vec();
                out.extend_from_slice(prefix);
                Some(out)
            }
        }
    }

    /// Records that `local_name` in `cur_mod` imports `alias`. An import
    /// under `#[cfg(..)]` (`gated`) leaves the name unresolvable, since
    /// another configuration may bind it to something else.
    fn insert_use_alias(
        &mut self,
        cur_mod: &[String],
        local_name: String,
        alias: UseAlias,
        gated: bool,
    ) {
        let key = (cur_mod.to_vec(), local_name);
        match self.uses.get_mut(&key) {
            None => {
                self.uses.insert(key, (!gated).then_some(alias));
            }
            Some(Some(existing)) if !gated && *existing == alias => {}
            Some(slot) => *slot = None,
        }
    }

    fn index_use_tree(
        &mut self,
        cur_mod: &[String],
        prefix: &[String],
        tree: &syn::UseTree,
        gated: bool,
    ) {
        match tree {
            syn::UseTree::Path(p) => {
                let mut next = prefix.to_vec();
                next.push(p.ident.to_string());
                self.index_use_tree(cur_mod, &next, &p.tree, gated);
            }
            syn::UseTree::Group(g) => {
                for item in &g.items {
                    self.index_use_tree(cur_mod, prefix, item, gated);
                }
            }
            syn::UseTree::Name(n) => {
                let name = n.ident.to_string();
                if name == "self" {
                    return;
                }
                if let Some(target_mod) = self.resolve_mod_prefix(cur_mod, prefix) {
                    self.insert_use_alias(
                        cur_mod,
                        name.clone(),
                        UseAlias { target_mod, target_name: name },
                        gated,
                    );
                }
            }
            syn::UseTree::Rename(r) => {
                let orig = r.ident.to_string();
                let rename = r.rename.to_string();
                if orig == "self" || rename == "_" {
                    return;
                }
                if let Some(target_mod) = self.resolve_mod_prefix(cur_mod, prefix) {
                    self.insert_use_alias(
                        cur_mod,
                        rename,
                        UseAlias { target_mod, target_name: orig },
                        gated,
                    );
                }
            }
            syn::UseTree::Glob(_) => {
                self.glob_mods.insert(cur_mod.to_vec());
            }
        }
    }

    fn lookup_in_mod(&self, segs: &[String], cur_mod: &[String], depth: usize) -> LookupResult<'a> {
        if depth > 8 || segs.is_empty() {
            return LookupResult::NotFound;
        }
        let (last, prefix) = segs.split_last().expect("non-empty");
        if prefix.is_empty() {
            if let Some(&decl) = self.decls.get(&(cur_mod.to_vec(), last.clone())) {
                return LookupResult::Found(cur_mod.to_vec(), last.clone(), decl);
            }
            if let Some(alias_opt) = self.uses.get(&(cur_mod.to_vec(), last.clone())) {
                return match alias_opt {
                    None => LookupResult::Ambiguous,
                    Some(alias) => self.lookup_in_mod(
                        std::slice::from_ref(&alias.target_name),
                        &alias.target_mod,
                        depth + 1,
                    ),
                };
            }
            LookupResult::NotFound
        } else {
            let Some(target_mod) = self.resolve_mod_prefix(cur_mod, prefix) else {
                return LookupResult::NotFound;
            };
            self.lookup_in_mod(std::slice::from_ref(last), &target_mod, depth + 1)
        }
    }

    fn lookup_path(
        &self,
        segs: &[String],
        cur_mod: &[String],
        ext_root_fallback: bool,
    ) -> LookupResult<'a> {
        let primary = self.lookup_in_mod(segs, cur_mod, 0);
        if matches!(primary, LookupResult::NotFound) && ext_root_fallback && !cur_mod.is_empty() {
            self.lookup_in_mod(segs, &[], 0)
        } else {
            primary
        }
    }
}

/// Lazily resolves Rust types to [`Ty`] using a file's [`FileTypeIndex`],
/// populating a shared [`StructTable`] with cycle detection and fail-closed
/// diagnostics.
struct TypeResolver<'a> {
    index: FileTypeIndex<'a>,
    structs: &'a mut StructTable,
    file_idx: usize,
    resolved: BTreeMap<(Vec<String>, String), StructId>,
    in_progress: Vec<(Vec<String>, String)>,
}

impl<'a> TypeResolver<'a> {
    fn new(
        items: &'a [syn::Item],
        base_module: &[String],
        file_idx: usize,
        structs: &'a mut StructTable,
    ) -> Self {
        Self {
            index: FileTypeIndex::from_items(items, base_module),
            structs,
            file_idx,
            resolved: BTreeMap::new(),
            in_progress: Vec::new(),
        }
    }

    fn resolve_type(
        &mut self,
        ty: &syn::Type,
        self_ty: Option<&Result<Ty, Diagnostic>>,
        cur_mod: &[String],
        ext_root_fallback: bool,
    ) -> Result<Ty, Diagnostic> {
        match ty {
            syn::Type::Tuple(t) if t.elems.is_empty() => Ok(Ty::Unit),
            syn::Type::Paren(p) => self.resolve_type(&p.elem, self_ty, cur_mod, ext_root_fallback),
            syn::Type::Group(g) => self.resolve_type(&g.elem, self_ty, cur_mod, ext_root_fallback),
            syn::Type::Ptr(_) => Err(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_TYPE",
                ty.span(),
                format!(
                    "raw pointer type `{}` is not supported by profile v1 specifications",
                    ty.to_token_stream().to_string().replace(' ', "")
                ),
            )
            .help("raw pointers and raw-pointer field dereferences are not supported")),
            syn::Type::Path(p) if p.qself.is_none() => {
                let ty_str = ty.to_token_stream().to_string().replace(' ', "");
                let has_args = p.path.segments.iter().any(|s| !s.arguments.is_none());
                let segs: Vec<String> =
                    p.path.segments.iter().map(|s| s.ident.to_string()).collect();
                if p.path.leading_colon.is_none() && segs.len() == 1 && !has_args {
                    match segs[0].as_str() {
                        "bool" => return Ok(Ty::Bool),
                        "Self" => {
                            if let Some((_, cur_struct)) = self.in_progress.last() {
                                return Err(Diagnostic::new(
                                    "E_ANNEAL_UNSUPPORTED_TYPE",
                                    ty.span(),
                                    format!("recursive struct `{cur_struct}` is not supported"),
                                ));
                            }
                            return match self_ty {
                                Some(Ok(t)) => Ok(*t),
                                Some(Err(d)) => Err(d.clone()),
                                None => Err(Diagnostic::new(
                                    "E_ANNEAL_UNSUPPORTED_TYPE",
                                    ty.span(),
                                    "`Self` is only meaningful inside an `impl` block",
                                )),
                            };
                        }
                        n => {
                            if let Some(it) = int_ty(n) {
                                return Ok(Ty::Int(it));
                            }
                        }
                    }
                }
                if p.path.leading_colon.is_none() {
                    match self.index.lookup_path(&segs, cur_mod, ext_root_fallback) {
                        LookupResult::Ambiguous => {
                            return Err(Diagnostic::new(
                                "E_ANNEAL_UNSUPPORTED_TYPE",
                                ty.span(),
                                format!("ambiguous type `{ty_str}`"),
                            ));
                        }
                        LookupResult::Found(def_mod, def_name, decl) => {
                            return match decl {
                                TypeDecl::Duplicate => Err(Diagnostic::new(
                                    "E_ANNEAL_UNSUPPORTED_TYPE",
                                    ty.span(),
                                    format!(
                                        "type `{def_name}` is defined multiple times in the same \
                                         module"
                                    ),
                                )),
                                TypeDecl::Union => Err(Diagnostic::new(
                                    "E_ANNEAL_UNSUPPORTED_TYPE",
                                    ty.span(),
                                    format!(
                                        "union type `{ty_str}` is not supported; only structs and \
                                         tuple structs are supported"
                                    ),
                                )),
                                TypeDecl::Enum => Err(enum_deferred_diag(ty.span(), &ty_str)),
                                TypeDecl::CfgGated => Err(Diagnostic::new(
                                    "E_ANNEAL_UNSUPPORTED_TYPE",
                                    ty.span(),
                                    format!(
                                        "struct `{def_name}` is defined under `#[cfg(..)]`, so \
                                         its definition depends on the build configuration"
                                    ),
                                )
                                .help(
                                    "a specification names one struct definition; define the \
                                     struct unconditionally",
                                )),
                                TypeDecl::Struct(item_struct) => {
                                    if has_args
                                        || !item_struct.generics.params.is_empty()
                                        || item_struct.generics.where_clause.is_some()
                                    {
                                        return Err(Diagnostic::new(
                                            "E_ANNEAL_UNSUPPORTED_TYPE",
                                            ty.span(),
                                            format!(
                                                "generic struct `{ty_str}` is not supported: \
                                                 generic struct parameters are not supported yet"
                                            ),
                                        ));
                                    }
                                    self.resolve_struct(def_mod, def_name, item_struct, ty.span())
                                }
                            };
                        }
                        LookupResult::NotFound => {
                            if is_builtin_enum_path(&segs) {
                                return Err(enum_deferred_diag(ty.span(), &ty_str));
                            }
                            if segs.len() == 1 && self.index.glob_mods.contains(cur_mod) {
                                return Err(Diagnostic::new(
                                    "E_ANNEAL_UNSUPPORTED_TYPE",
                                    ty.span(),
                                    format!(
                                        "type `{ty_str}` is not supported by profile v1 \
                                         specifications"
                                    ),
                                )
                                .help(format!(
                                    "a file-local struct is resolved through its definition or \
                                     an import of its name, never through a glob import; write \
                                     `use path::{ty_str};` or the struct's path"
                                )));
                            }
                        }
                    }
                }
                Err(unsupported_type(ty))
            }
            _ => Err(unsupported_type(ty)),
        }
    }

    fn resolve_struct(
        &mut self,
        def_mod: Vec<String>,
        def_name: String,
        item_struct: &'a syn::ItemStruct,
        use_span: Span,
    ) -> Result<Ty, Diagnostic> {
        let key = (def_mod.clone(), def_name.clone());
        if let Some(&id) = self.resolved.get(&key) {
            return Ok(Ty::Struct(id));
        }
        if self.in_progress.contains(&key) {
            return Err(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_TYPE",
                use_span,
                format!("recursive struct `{def_name}` is not supported"),
            ));
        }
        self.in_progress.push(key.clone());
        // A field under `#[cfg(..)]` shifts the positions of the fields after
        // it in some configurations, and a projection lowers to a position.
        let gated_field = match &item_struct.fields {
            syn::Fields::Named(named) => named.named.iter().find(|f| is_cfg_gated(&f.attrs)),
            syn::Fields::Unnamed(unnamed) => {
                unnamed.unnamed.iter().find(|f| is_cfg_gated(&f.attrs))
            }
            syn::Fields::Unit => None,
        };
        if let Some(field) = gated_field {
            self.in_progress.pop();
            return Err(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_TYPE",
                field.span(),
                format!(
                    "struct `{def_name}` has a field under `#[cfg(..)]`, so its field positions \
                     depend on the build configuration"
                ),
            )
            .help(
                "a field projection lowers to a field position; define every field unconditionally",
            ));
        }
        let (kind, raw_fields): (StructKind, Vec<(String, &syn::Type, Span)>) =
            match &item_struct.fields {
                syn::Fields::Named(named) => (
                    StructKind::Named,
                    named
                        .named
                        .iter()
                        .map(|f| {
                            let fname = f.ident.as_ref().expect("named field").to_string();
                            (fname, &f.ty, f.span())
                        })
                        .collect(),
                ),
                syn::Fields::Unnamed(unnamed) => (
                    StructKind::Tuple,
                    unnamed
                        .unnamed
                        .iter()
                        .enumerate()
                        .map(|(i, f)| (i.to_string(), &f.ty, f.span()))
                        .collect(),
                ),
                syn::Fields::Unit => (StructKind::Unit, Vec::new()),
            };
        let mut fields = Vec::with_capacity(raw_fields.len());
        for (fname, fty, fspan) in raw_fields {
            match self.resolve_type(fty, None, &def_mod, false) {
                Ok(resolved_ty) => {
                    fields.push(FieldDef { name: fname, ty: resolved_ty, span: fspan });
                }
                Err(mut d) => {
                    self.in_progress.pop();
                    if d.help.is_none() {
                        d = d.help(format!(
                            "while resolving field `{fname}` of struct `{def_name}`"
                        ));
                    }
                    return Err(d);
                }
            }
        }
        self.in_progress.pop();
        let mut full_mod = self.index.base_module.clone();
        full_mod.extend(def_mod);
        let path = join_path(&full_mod, &def_name);
        let id = self.structs.push(StructDef {
            name: def_name,
            path,
            kind,
            fields,
            span: item_struct.span(),
            file: self.file_idx,
        });
        self.resolved.insert(key, id);
        Ok(Ty::Struct(id))
    }
}

fn token_path(tokens: TokenStream) -> String {
    tokens.to_string().replace(' ', "")
}

/// Closed set of active item-level specification attributes (`4` core + legacy
/// unadvertised `assume_stub` for Ring-0 HIR lockstep).
pub const SPEC_ATTRS: &[&str] = &["spec", "pure", "model", "invariant", "assume_stub"];

/// Retired item-level attributes emitting targeted `E_ANNEAL_RETIRED_ATTRIBUTE`
/// migration diagnostics.
pub const RETIRED_ATTRS: &[&str] =
    &["trait_spec", "law", "lender_footprint", "vacuous_ok", "feature"];

/// Closed set of statement-level in-body proof-hint macros (`3` verbs).
pub const HINT_VERBS: &[&str] = &["loop_invariant", "proof_assert", "snapshot"];

/// Retired in-body hint macros emitting targeted `E_ANNEAL_RETIRED_HINT_MACRO`
/// migration diagnostics.
pub const RETIRED_HINT_VERBS: &[&str] = &["assert_by", "decreases"];

/// Preview unstable features checked for bidirectional parity against
/// `docs/unstable/<id>.toml` by `ci/check_unstable_registry.py`.
pub const PREVIEW_UNSTABLE_FEATURES: &[&str] = &[];

pub(crate) fn retired_attr_diag(name: &str, span: Span) -> Diagnostic {
    let help = match name {
        "trait_spec" => {
            "use `#[anneal::invariant(...)]` or bare `#[anneal::spec]` on the trait instead of \
             `#[anneal::trait_spec]`"
        }
        "law" => "use `#[anneal::invariant(name: Expr)]` instead of `#[anneal::law]`",
        "lender_footprint" => {
            "use `#[anneal::model(footprint = |self| E)]` instead of `#[anneal::lender_footprint]`"
        }
        "vacuous_ok" => {
            "use `vacuous_ok = \"...\"` inside `#[anneal::spec(...)]` or `#[anneal::model(...)]` \
             instead of `#[anneal::vacuous_ok]`"
        }
        "feature" => "use CLI `-Z <feature>` or `request.json` instead of `#[anneal::feature]`",
        _ => "use one of `spec`, `pure`, `model`, or `invariant`",
    };
    Diagnostic::new(
        "E_ANNEAL_RETIRED_ATTRIBUTE",
        span,
        format!("`anneal::{name}` has been retired"),
    )
    .help(help)
}

pub(crate) fn retired_hint_help(name: &str) -> &'static str {
    match name {
        "assert_by" => "use `proof_assert!(P, by { ... })` instead of `assert_by!`",
        "decreases" => {
            "use `loop_invariant!(P, decreases: R)` or `loop_invariant!(decreases: R)` instead of \
             `decreases!`"
        }
        _ => "use `loop_invariant!`, `proof_assert!`, or `snapshot!`",
    }
}

/// The anneal attribute an item carries, if any.
#[allow(dead_code)]
enum AnnealAttr {
    Spec(TokenStream, Span),
    Pure,
    AssumeStub(String),
    Invariant(TokenStream, Span),
    Model,
}

/// Recognizes `#[anneal::X(..)]`, `#[X(..)]` (inside `external_spec!`), and
/// `#[cfg_attr(anneal, anneal::X(..))]`. Returns `Ok(None)` for unrelated
/// attributes such as `#[inline]` or doc comments.
///
/// Every `anneal::` path it accepts is recorded in `handled`, so that
/// [`ignored_anneal_paths`] can report forms this parser does not understand
/// (such as `#[cfg_attr(all(anneal), anneal::spec(..))]`) instead of
/// dropping them silently.
fn classify_attr(
    attr: &Attribute,
    bare_ok: bool,
    handled: &mut Vec<Span>,
) -> Result<Option<AnnealAttr>, Diagnostic> {
    let meta = &attr.meta;
    if meta.path().is_ident("cfg_attr") {
        let syn::Meta::List(list) = meta else { return Ok(None) };
        let parts = split_commas(list.tokens.clone());
        let [pred, inner] = parts.as_slice() else { return Ok(None) };
        if token_path(pred.clone()) != "anneal" {
            return Ok(None);
        }
        let inner_meta: syn::Meta = syn::parse2(inner.clone())?;
        return classify_meta(&inner_meta, attr.span(), false, handled);
    }
    classify_meta(meta, attr.span(), bare_ok, handled)
}

fn classify_meta(
    meta: &syn::Meta,
    span: Span,
    bare_ok: bool,
    handled: &mut Vec<Span>,
) -> Result<Option<AnnealAttr>, Diagnostic> {
    let path = meta.path();
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    let name = match segs.as_slice() {
        [a, n] if norm_ident_str(a) == "anneal" => {
            handled.push(path.segments[0].ident.span());
            norm_ident_str(n)
        }
        [n] if bare_ok => norm_ident_str(n),
        _ => return Ok(None),
    };
    if RETIRED_ATTRS.contains(&name) {
        return Err(retired_attr_diag(name, span));
    }
    match (name, meta) {
        ("spec", syn::Meta::Path(_)) => Ok(Some(AnnealAttr::Spec(TokenStream::new(), span))),
        ("spec", syn::Meta::List(l)) => Ok(Some(AnnealAttr::Spec(l.tokens.clone(), span))),
        ("pure", syn::Meta::Path(_)) => Ok(Some(AnnealAttr::Pure)),
        ("assume_stub", syn::Meta::List(l)) => {
            let nv: syn::MetaNameValue = syn::parse2(l.tokens.clone())?;
            let reason = match (&nv.value, nv.path.is_ident("reason")) {
                (syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }), true)
                    if !s.value().trim().is_empty() && !s.value().chars().any(is_hidden_char) =>
                {
                    s.value()
                }
                _ => {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_ASSUME_STUB_REASON",
                        span,
                        "`assume_stub` requires a non-empty `reason = \"...\"` without control \
                         or invisible characters",
                    ));
                }
            };
            Ok(Some(AnnealAttr::AssumeStub(reason)))
        }
        ("invariant", syn::Meta::List(l)) => {
            check_invariant_syntax(l.tokens.clone(), span)?;
            Ok(Some(AnnealAttr::Invariant(l.tokens.clone(), span)))
        }
        ("model", syn::Meta::Path(_)) => Ok(Some(AnnealAttr::Model)),
        ("model", syn::Meta::List(l)) => {
            check_model_syntax(l.tokens.clone(), span)?;
            Ok(Some(AnnealAttr::Model))
        }
        ("spec" | "pure" | "assume_stub" | "invariant" | "model", _) => Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            format!("malformed `anneal::{name}` attribute"),
        )),
        (other, _) if segs.len() == 2 => Err(Diagnostic::new(
            "E_ANNEAL_UNKNOWN_ATTRIBUTE",
            span,
            format!("unknown attribute `anneal::{other}`"),
        )),
        _ => Ok(None),
    }
}

/// Control and format characters, which can hide or reorder text.
fn is_hidden_char(c: char) -> bool {
    c.is_control()
        || matches!(c, '\u{AD}' | '\u{61C}' | '\u{180E}' | '\u{200B}'..='\u{200F}'
            | '\u{2028}'..='\u{202E}' | '\u{2060}'..='\u{206F}' | '\u{FEFF}')
}

struct FnAttrs {
    spec: Option<(TokenStream, Span)>,
    pure: bool,
    assume_stub: Option<(String, Span)>,
}

impl FnAttrs {
    fn reject_assume_stub(&self, why: &str) -> Result<(), Diagnostic> {
        match &self.assume_stub {
            Some((_, span)) => Err(Diagnostic::new(
                "E_ANNEAL_ASSUME_STUB_REASON",
                *span,
                format!("`assume_stub` is not allowed {why}"),
            )),
            None => Ok(()),
        }
    }
}

fn collect_attrs(
    attrs: &[Attribute],
    bare_ok: bool,
    handled: &mut Vec<Span>,
) -> Result<FnAttrs, Diagnostic> {
    let mut out = FnAttrs { spec: None, pure: false, assume_stub: None };
    for attr in attrs {
        let mut attr_handled = Vec::new();
        match classify_attr(attr, bare_ok, &mut attr_handled)? {
            Some(AnnealAttr::Spec(tokens, span)) => {
                if out.spec.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        span,
                        "an item may carry at most one `anneal::spec` attribute",
                    ));
                }
                handled.extend(attr_handled);
                out.spec = Some((tokens, span));
            }
            Some(AnnealAttr::Pure) => {
                handled.extend(attr_handled);
                out.pure = true;
            }
            Some(AnnealAttr::AssumeStub(r)) => {
                if out.assume_stub.is_some() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        attr.span(),
                        "an item may carry at most one `anneal::assume_stub` attribute",
                    ));
                }
                handled.extend(attr_handled);
                out.assume_stub = Some((r, attr.span()));
            }
            Some(AnnealAttr::Invariant(_, _) | AnnealAttr::Model) => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_IGNORED_ATTRIBUTE",
                    attr.span(),
                    "this `anneal::` type/trait attribute is not allowed on functions or \
                     `external_spec!` items",
                ));
            }
            None => {}
        }
    }
    Ok(out)
}

#[derive(Clone, Copy)]
enum AttrItemKind {
    StructOrEnum,
    Trait,
    TraitMethod,
}

fn collect_type_or_trait_attrs(
    attrs: &[Attribute],
    kind: AttrItemKind,
    _handled: &mut Vec<Span>,
) -> Result<(), Diagnostic> {
    for attr in attrs {
        let mut attr_handled = Vec::new();
        let classified = classify_attr(attr, false, &mut attr_handled)?;
        let allowed = match (kind, classified) {
            (AttrItemKind::StructOrEnum, Some(AnnealAttr::Invariant(_, _) | AnnealAttr::Model)) => {
                true
            }
            (AttrItemKind::Trait, Some(AnnealAttr::Spec(tokens, _))) => tokens.is_empty(),
            (AttrItemKind::Trait, Some(AnnealAttr::Invariant(_, _) | AnnealAttr::Model)) => true,
            (AttrItemKind::TraitMethod, Some(AnnealAttr::Model)) => true,
            _ => false,
        };
        if allowed {
            return Err(Diagnostic::new(
                "E_ANNEAL_UNSUPPORTED_ATTRIBUTE",
                attr.span(),
                "lowering `anneal::invariant`, `anneal::model`, and trait-level `anneal::spec` \
                 attributes into `Spec.lean` is not yet implemented",
            )
            .help(
                "syntax checking is available via the `anneal` facade (`features = [\"spec\"]`), \
                 but `anneal-spec-lower` fails closed until semantic lowering lands",
            ));
        }
    }
    Ok(())
}

fn resolve_type_opt(
    ty: &syn::Type,
    self_ty_plain: Option<Ty>,
    let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<Ty, Diagnostic> {
    if let Some(ctx) = let_ctx {
        ctx.resolve_type(ty)
    } else {
        parse_type(ty, self_ty_plain)
    }
}

fn params_of_deferred_with(
    sig: &syn::Signature,
    self_ty_plain: Option<Ty>,
    mut let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
    deferred: &mut Vec<Diagnostic>,
) -> Result<Vec<Param>, Diagnostic> {
    if !sig.generics.params.is_empty() || sig.generics.where_clause.is_some() {
        deferred.push(Diagnostic::new(
            "E_ANNEAL_UNSUPPORTED_TYPE",
            sig.generics.span(),
            "generic functions are not supported by profile v1 specifications",
        ));
    }
    let mut params = Vec::new();
    let mut seen = BTreeSet::new();
    for input in &sig.inputs {
        match input {
            syn::FnArg::Receiver(r) => {
                if !seen.insert("self".to_string()) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        r.span(),
                        "duplicate parameter name `self`",
                    ));
                }
                if r.reference.is_some() || r.colon_token.is_some() {
                    deferred.push(Diagnostic::new(
                        "E_ANNEAL_UNSUPPORTED_TYPE",
                        r.span(),
                        "only a by-value `self` receiver is supported in profile v1",
                    ));
                    continue;
                }
                let self_res = match let_ctx.as_deref() {
                    Some(ctx) => match ctx.self_ty {
                        Some(Ok(t)) => Ok(*t),
                        Some(Err(d)) => Err(d.clone()),
                        None => Err(Diagnostic::new(
                            "E_ANNEAL_UNSUPPORTED_TYPE",
                            r.span(),
                            "`self` is only meaningful inside an `impl` block",
                        )),
                    },
                    None => self_ty_plain.ok_or_else(|| {
                        Diagnostic::new(
                            "E_ANNEAL_UNSUPPORTED_TYPE",
                            r.span(),
                            "`self` is only meaningful inside an `impl` block",
                        )
                    }),
                };
                match self_res {
                    Ok(ty) => params.push(Param { name: "self".into(), ty, span: r.span() }),
                    Err(d) => deferred.push(d),
                }
            }
            syn::FnArg::Typed(pt) => {
                let syn::Pat::Ident(pi) = &*pt.pat else {
                    deferred.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        pt.pat.span(),
                        "parameters must be plain identifiers",
                    ));
                    continue;
                };
                let name = pi.ident.to_string();
                if !seen.insert(name.clone()) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        pi.ident.span(),
                        format!("duplicate parameter name `{name}`"),
                    ));
                }
                match resolve_type_opt(&pt.ty, self_ty_plain, let_ctx.as_deref_mut()) {
                    Ok(ty) => params.push(Param { name, ty, span: pt.span() }),
                    Err(d) => deferred.push(d),
                }
            }
        }
    }
    Ok(params)
}

fn ret_of_spec_with(
    sig: &syn::Signature,
    self_ty_plain: Option<Ty>,
    let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<Ty, Diagnostic> {
    match &sig.output {
        syn::ReturnType::Default => Ok(Ty::Unit),
        syn::ReturnType::Type(_, ty) => match &**ty {
            syn::Type::Never(_) => Ok(Ty::Never),
            _ => resolve_type_opt(ty, self_ty_plain, let_ctx),
        },
    }
}

fn ret_of_spec_deferred_with(
    sig: &syn::Signature,
    self_ty_plain: Option<Ty>,
    let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
    deferred: &mut Vec<Diagnostic>,
) -> Ty {
    match ret_of_spec_with(sig, self_ty_plain, let_ctx) {
        Ok(ty) => ty,
        Err(d) => {
            deferred.push(d);
            Ty::Unit
        }
    }
}

fn ret_of_with(
    sig: &syn::Signature,
    self_ty_plain: Option<Ty>,
    let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<Ty, Diagnostic> {
    match &sig.output {
        syn::ReturnType::Default => Ok(Ty::Unit),
        syn::ReturnType::Type(_, ty) => resolve_type_opt(ty, self_ty_plain, let_ctx),
    }
}

fn ret_of_deferred_with(
    sig: &syn::Signature,
    self_ty_plain: Option<Ty>,
    let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
    deferred: &mut Vec<Diagnostic>,
) -> Ty {
    match ret_of_with(sig, self_ty_plain, let_ctx) {
        Ok(ty) => ty,
        Err(d) => {
            deferred.push(d);
            Ty::Unit
        }
    }
}

fn ident_eq_unraw(ident: &syn::Ident, target: &str) -> bool {
    let s = ident.to_string();
    s.strip_prefix("r#").unwrap_or(&s) == target
}

fn path_is_unraw_ident(path: &syn::Path, target: &str) -> bool {
    path.leading_colon.is_none()
        && path.segments.len() == 1
        && path.segments[0].arguments.is_empty()
        && ident_eq_unraw(&path.segments[0].ident, target)
}

/// Returns `true` iff `meta` is (or contains inside nested `cfg_attr`) a
/// `doc = ...` attribute whose expanded text cannot be statically checked.
fn meta_contains_cfg_doc(meta: &syn::Meta) -> bool {
    match meta {
        syn::Meta::NameValue(nv) => path_is_unraw_ident(&nv.path, "doc"),
        syn::Meta::List(ml) if path_is_unraw_ident(&ml.path, "cfg_attr") => {
            cfg_attr_tokens_contain_doc(ml.tokens.clone())
        }
        _ => false,
    }
}

/// Recursively scans a token stream for any `doc = ...` attribute pair (used as
/// a fail-closed fallback inside `cfg_attr` attribute payloads that `syn::Meta`
/// cannot parse, such as `cfg_attr(true, ...)` or `unsafe(...)` attributes).
fn tokens_contain_doc_assign(tokens: TokenStream) -> bool {
    let tts: Vec<TokenTree> = tokens.into_iter().collect();
    for (i, tt) in tts.iter().enumerate() {
        if let TokenTree::Ident(id) = tt {
            let s = id.to_string();
            if s.strip_prefix("r#").unwrap_or(&s) == "doc" {
                if let Some(TokenTree::Punct(p)) = tts.get(i + 1) {
                    if p.as_char() == '=' {
                        return true;
                    }
                }
            }
        }
        if let TokenTree::Group(g) = tt {
            if tokens_contain_doc_assign(g.stream()) {
                return true;
            }
        }
    }
    false
}

fn cfg_attr_tokens_contain_doc(tokens: TokenStream) -> bool {
    match syn::parse::Parser::parse2(
        syn::punctuated::Punctuated::<syn::Meta, Token![,]>::parse_terminated,
        tokens.clone(),
    ) {
        Ok(metas) => metas.iter().skip(1).any(meta_contains_cfg_doc),
        // Fail closed on unparseable `cfg_attr(pred, ...)` payloads: skip only
        // the top-level predicate before the first comma, then recursively scan
        // all remaining tokens and nested groups for `doc = ...`.
        Err(_) => {
            let mut after_first_comma = false;
            let mut rest = Vec::new();
            for tt in tokens {
                if !after_first_comma {
                    if matches!(&tt, TokenTree::Punct(p) if p.as_char() == ',') {
                        after_first_comma = true;
                    }
                } else {
                    rest.push(tt);
                }
            }
            if !after_first_comma {
                return false;
            }
            tokens_contain_doc_assign(rest.into_iter().collect())
        }
    }
}

/// Extracts outer `#[doc = ...]` attributes (and non-doc attribute
/// boundaries) in source order for `/// # Safety` byte-identity checking.
fn extract_doc_items(attrs: &[Attribute]) -> Vec<DocItem> {
    attrs
        .iter()
        .map(|attr| {
            if let syn::Meta::NameValue(nv) = &attr.meta {
                if path_is_unraw_ident(&nv.path, "doc") {
                    return match &nv.value {
                        syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) => {
                            DocItem::Doc { value: s.value(), span: attr.span() }
                        }
                        _ => DocItem::OpaqueDoc { span: attr.span() },
                    };
                }
            }
            if let syn::Meta::List(ml) = &attr.meta {
                if path_is_unraw_ident(&ml.path, "cfg_attr")
                    && cfg_attr_tokens_contain_doc(ml.tokens.clone())
                {
                    return DocItem::OpaqueDoc { span: attr.span() };
                }
            }
            DocItem::NonDoc
        })
        .collect()
}

/// Builds a [`SpecFn`] from a signature and its `anneal::spec` attribute.
pub fn spec_fn(
    path: String,
    sig: &syn::Signature,
    self_ty: Option<Ty>,
    spec: (TokenStream, Span),
    vacuous_ok: Option<String>,
) -> Result<SpecFn, Diagnostic> {
    let f = spec_fn_deferred_with(path, sig, self_ty, None, spec, vacuous_ok, Vec::new())?;
    if let Some(d) = f.deferred_errors.into_iter().next() {
        return Err(d);
    }
    Ok(SpecFn { deferred_errors: Vec::new(), ..f })
}

fn spec_fn_deferred_with(
    path: String,
    sig: &syn::Signature,
    self_ty_plain: Option<Ty>,
    mut let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
    spec: (TokenStream, Span),
    vacuous_ok: Option<String>,
    impl_deferred: Vec<Diagnostic>,
) -> Result<SpecFn, Diagnostic> {
    let (clauses, clause_deferred) =
        parse_clauses_deferred_with(spec.0, spec.1, let_ctx.as_deref_mut())?;
    let mut deferred = impl_deferred;
    deferred.extend(clause_deferred);
    let params =
        params_of_deferred_with(sig, self_ty_plain, let_ctx.as_deref_mut(), &mut deferred)?;
    let ret = ret_of_spec_deferred_with(sig, self_ty_plain, let_ctx, &mut deferred);
    Ok(SpecFn {
        path,
        params,
        ret,
        is_unsafe: sig.unsafety.is_some(),
        clauses,
        vacuous_ok,
        claim: None,
        external: false,
        doc_items: Vec::new(),
        sig_span: sig.span(),
        attr_span: spec.1,
        file: 0,
        deferred_errors: deferred,
    })
}

/// Helper names that would be shadowed by built-in intrinsics, or that are not
/// plain ASCII identifiers and so might not name the same thing in Lean.
fn reserved_helper_name(name: &str) -> bool {
    name == "math"
        || name == "old"
        || name.contains("__anneal")
        || name.starts_with("no_overflow_")
        || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn pure_fn_with(
    sig: &syn::Signature,
    body: &syn::Block,
    mut let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
) -> Result<PureFn, Diagnostic> {
    if reserved_helper_name(&sig.ident.to_string()) {
        return Err(Diagnostic::new(
            "E_ANNEAL_RESERVED_HELPER_NAME",
            sig.ident.span(),
            format!(
                "`{}` cannot name a `#[anneal::pure]` helper: it is reserved for an \
                 intrinsic or is not an ASCII identifier",
                sig.ident
            ),
        ));
    }
    if sig.unsafety.is_some() {
        return Err(Diagnostic::new(
            "E_ANNEAL_IMPURE_SPEC_EXPR",
            sig.span(),
            "`#[anneal::pure]` helpers cannot be `unsafe`",
        ));
    }
    let mut deferred = Vec::new();
    // The body is a block like any other: `let` statements, then its value.
    let well_formed = match body.stmts.split_last() {
        Some((syn::Stmt::Expr(_, None), lets)) => {
            lets.iter().all(|s| matches!(s, syn::Stmt::Local(_)))
        }
        _ => false,
    };
    if !well_formed {
        deferred.push(Diagnostic::new(
            "E_ANNEAL_IMPURE_SPEC_EXPR",
            body.span(),
            "a `#[anneal::pure]` helper body must be `let` statements followed by an expression",
        ));
    }
    let params = params_of_deferred_with(sig, None, let_ctx.as_deref_mut(), &mut deferred)?;
    let ret = ret_of_deferred_with(sig, None, let_ctx.as_deref_mut(), &mut deferred);
    let parsed_body = if well_formed {
        let stmts: TokenStream = body.stmts.iter().map(ToTokens::to_token_stream).collect();
        match parse_block_with(stmts, body.span(), false, false, let_ctx) {
            Ok(e) => e,
            Err(d) => {
                deferred.push(d);
                Expr { kind: ExprKind::Unit, span: body.span() }
            }
        }
    } else {
        Expr { kind: ExprKind::Unit, span: body.span() }
    };
    Ok(PureFn {
        name: sig.ident.to_string(),
        params,
        ret,
        body: parsed_body,
        span: sig.span(),
        file: 0,
        deferred_errors: deferred,
    })
}

/// Specification items collected from one file, before checking.
#[derive(Default)]
pub struct Collected {
    pub fns: Vec<SpecFn>,
    pub helpers: Vec<PureFn>,
    /// Spans of the `anneal` segment of every `anneal::` path consumed.
    pub handled: Vec<Span>,
}

impl Collected {
    fn push_helper_with(
        &mut self,
        attrs: &FnAttrs,
        sig: &syn::Signature,
        block: &syn::Block,
        let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
    ) -> Result<(), Diagnostic> {
        if attrs.spec.is_some() {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                sig.span(),
                "a `#[anneal::pure]` helper cannot also carry `anneal::spec`",
            ));
        }
        attrs.reject_assume_stub("on a `#[anneal::pure]` helper")?;
        self.helpers.push(pure_fn_with(sig, block, let_ctx)?);
        Ok(())
    }
}

fn join_path(prefix: &[String], name: &str) -> String {
    prefix.iter().map(String::as_str).chain([name]).collect::<Vec<_>>().join("::")
}

fn type_path(ty: &syn::Type) -> Result<String, Diagnostic> {
    match ty {
        syn::Type::Tuple(t) if t.elems.is_empty() => Ok("()".into()),
        syn::Type::Path(p)
            if p.qself.is_none() && p.path.segments.iter().all(|s| s.arguments.is_none()) =>
        {
            Ok(token_path(p.path.to_token_stream()))
        }
        _ => Err(unsupported_type(ty)),
    }
}

fn trait_path(path: &syn::Path) -> Result<String, Diagnostic> {
    if path.segments.iter().any(|s| !s.arguments.is_none()) {
        return Err(Diagnostic::new(
            "E_ANNEAL_UNSUPPORTED_TYPE",
            path.span(),
            "generic traits are not supported by profile v1 specifications",
        ));
    }
    Ok(token_path(path.to_token_stream()))
}

fn self_spec_ty(ty: &syn::Type) -> Option<Ty> {
    parse_type(ty, None).ok()
}

/// `impl Trait for Ty { fn ...; }` inside `external_spec!`.
struct ExtImpl {
    trait_path: syn::Path,
    self_ty: syn::Type,
    fns: Vec<ExtFn>,
}

/// A bodiless function declaration, or a helper with a body.
struct ExtFn {
    attrs: Vec<Attribute>,
    sig: syn::Signature,
    body: Option<syn::Block>,
}

enum ExtItem {
    Impl(ExtImpl),
    Mod(syn::Path, Vec<ExtFn>),
    Fn(ExtFn),
}

impl Parse for ExtFn {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let sig: syn::Signature = input.parse()?;
        let body = if input.peek(Token![;]) {
            input.parse::<Token![;]>()?;
            None
        } else {
            Some(input.parse()?)
        };
        Ok(ExtFn { attrs, sig, body })
    }
}

fn parse_fns(input: ParseStream<'_>) -> syn::Result<Vec<ExtFn>> {
    let mut fns = Vec::new();
    while !input.is_empty() {
        fns.push(input.parse()?);
    }
    Ok(fns)
}

struct ExternalSpec(Vec<ExtItem>);

impl Parse for ExternalSpec {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let mut items = Vec::new();
        while !input.is_empty() {
            if input.peek(Token![impl]) {
                input.parse::<Token![impl]>()?;
                let trait_path: syn::Path = input.call(syn::Path::parse_mod_style)?;
                input.parse::<Token![for]>()?;
                let self_ty: syn::Type = input.parse()?;
                let content;
                syn::braced!(content in input);
                items.push(ExtItem::Impl(ExtImpl {
                    trait_path,
                    self_ty,
                    fns: parse_fns(&content)?,
                }));
            } else if input.peek(Token![mod]) {
                input.parse::<Token![mod]>()?;
                let path = input.call(syn::Path::parse_mod_style)?;
                let content;
                syn::braced!(content in input);
                items.push(ExtItem::Mod(path, parse_fns(&content)?));
            } else {
                items.push(ExtItem::Fn(input.parse()?));
            }
        }
        Ok(ExternalSpec(items))
    }
}

fn require_spec(attrs: &FnAttrs, sig: &syn::Signature) -> Result<(TokenStream, Span), Diagnostic> {
    attrs.spec.clone().ok_or_else(|| {
        Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            sig.span(),
            "a function declared in `external_spec!` needs an `anneal::spec` attribute",
        )
    })
}

fn collect_ext_fn_with(
    out: &mut Collected,
    f: &ExtFn,
    path: String,
    self_ty_plain: Option<Ty>,
    let_ctx: Option<&mut LetTypeCtx<'_, '_>>,
    impl_deferred: Vec<Diagnostic>,
) -> Result<(), Diagnostic> {
    let attrs = collect_attrs(&f.attrs, true, &mut out.handled)?;
    attrs.reject_assume_stub("inside `external_spec!`")?;
    if attrs.pure {
        let Some(body) = &f.body else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                f.sig.span(),
                "a `#[anneal::pure]` helper needs a body",
            ));
        };
        return out.push_helper_with(&attrs, &f.sig, body, let_ctx);
    }
    if let Some(body) = &f.body {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            body.span(),
            "functions declared in `external_spec!` take no body; end the declaration with `;`",
        ));
    }
    let spec = require_spec(&attrs, &f.sig)?;
    let mut spec_f = apply_target(spec_fn_deferred_with(
        path,
        &f.sig,
        self_ty_plain,
        let_ctx,
        spec,
        None,
        impl_deferred,
    )?)?;
    spec_f.external = true;
    spec_f.doc_items = extract_doc_items(&f.attrs);
    out.fns.push(spec_f);
    Ok(())
}

/// Parses the body of one `external_spec! { ... }` invocation. Paths inside
/// are relative to the crate root.
pub fn parse_external(tokens: TokenStream, out: &mut Collected) -> Result<(), Diagnostic> {
    parse_external_with(tokens, out, None, &[])
}

fn parse_external_with(
    tokens: TokenStream,
    out: &mut Collected,
    mut resolver: Option<&mut TypeResolver<'_>>,
    cur_mod: &[String],
) -> Result<(), Diagnostic> {
    let ExternalSpec(items) = syn::parse2(tokens)?;
    for item in items {
        match item {
            ExtItem::Impl(imp) => {
                let mut impl_deferred = Vec::new();
                let ty_path = match type_path(&imp.self_ty) {
                    Ok(p) => p,
                    Err(d) => {
                        impl_deferred.push(d);
                        token_path(imp.self_ty.to_token_stream())
                    }
                };
                let tr = match trait_path(&imp.trait_path) {
                    Ok(p) => p,
                    Err(d) => {
                        impl_deferred.push(d);
                        token_path(imp.trait_path.to_token_stream())
                    }
                };
                if imp.fns.is_empty() {
                    if let Some(d) = impl_deferred.into_iter().next() {
                        return Err(d);
                    }
                    continue;
                }
                let self_ty_res = resolver
                    .as_deref_mut()
                    .map(|r| r.resolve_type(&imp.self_ty, None, cur_mod, true));
                let self_ty_plain =
                    if self_ty_res.is_none() { self_spec_ty(&imp.self_ty) } else { None };
                for f in &imp.fns {
                    let path = format!("<{ty_path} as {tr}>::{}", f.sig.ident);
                    let mut ctx = resolver.as_deref_mut().map(|r| LetTypeCtx {
                        resolver: r,
                        self_ty: self_ty_res.as_ref(),
                        cur_mod,
                        ext_root_fallback: true,
                    });
                    collect_ext_fn_with(
                        out,
                        f,
                        path,
                        self_ty_plain,
                        ctx.as_mut(),
                        impl_deferred.clone(),
                    )?;
                }
            }
            ExtItem::Mod(path, fns) => {
                let prefix: Vec<String> =
                    path.segments.iter().map(|s| s.ident.to_string()).collect();
                let lookup_mod: &[String] = if cur_mod.is_empty() { &prefix } else { cur_mod };
                for f in &fns {
                    let mut ctx = resolver.as_deref_mut().map(|r| LetTypeCtx {
                        resolver: r,
                        self_ty: None,
                        cur_mod: lookup_mod,
                        ext_root_fallback: true,
                    });
                    collect_ext_fn_with(
                        out,
                        f,
                        join_path(&prefix, &f.sig.ident.to_string()),
                        None,
                        ctx.as_mut(),
                        Vec::new(),
                    )?;
                }
            }
            ExtItem::Fn(f) => {
                let name = f.sig.ident.to_string();
                let mut ctx = resolver.as_deref_mut().map(|r| LetTypeCtx {
                    resolver: r,
                    self_ty: None,
                    cur_mod,
                    ext_root_fallback: true,
                });
                collect_ext_fn_with(out, &f, name, None, ctx.as_mut(), Vec::new())?;
            }
        }
    }
    Ok(())
}

fn is_external_spec_macro(path: &syn::Path) -> bool {
    let segs: Vec<String> = path.segments.iter().map(|s| s.ident.to_string()).collect();
    matches!(segs.as_slice(), [n] if n == "external_spec")
        || matches!(segs.as_slice(), [a, n] if a == "anneal" && n == "external_spec")
}

/// Applies a `target = "..."` clause, which overrides the derived path, and
/// validates and records `claim = "..."` and `vacuous_ok = "..."` clauses.
///
/// The path is emitted into `Spec.lean`, so it is restricted to characters
/// that can appear in a Rust item path: in particular, no `/`, quote,
/// backslash, or control character can open a Lean comment or end a string.
fn apply_target(mut f: SpecFn) -> Result<SpecFn, Diagnostic> {
    // Duplicates are rejected here, not only when lowering, because
    // `list_targets` reports these values without lowering.
    let (mut target_seen, mut claim_seen, mut vacuous_ok_seen) =
        (false, false, f.vacuous_ok.is_some());
    for c in &f.clauses {
        let duplicate = match &c.clause {
            Clause::Target(_) => std::mem::replace(&mut target_seen, true),
            Clause::Claim(_) => std::mem::replace(&mut claim_seen, true),
            Clause::VacuousOk(_) => std::mem::replace(&mut vacuous_ok_seen, true),
            _ => false,
        };
        if duplicate {
            let msg = match &c.clause {
                Clause::VacuousOk(_) => "at most one `vacuous_ok` clause is allowed",
                _ => "at most one `target` and one `claim` clause are allowed",
            };
            return Err(Diagnostic::new("E_ANNEAL_DUPLICATE_CLAUSE", c.span, msg));
        }
        if let Clause::Target(t) = &c.clause {
            let ok = !t.is_empty()
                && t.chars().all(|ch| ch.is_ascii_alphanumeric() || "_:<>(),[]&*;' ".contains(ch));
            if !ok {
                return Err(Diagnostic::new(
                    "E_ANNEAL_INVALID_TARGET",
                    c.span,
                    format!("`{}` is not a Rust item path", t.escape_debug()),
                ));
            }
            f.path = t.clone();
        }
        if let Clause::Claim(id) = &c.clause {
            if !is_claim_ident(id) {
                return Err(Diagnostic::new(
                    "E_ANNEAL_INVALID_CLAIM",
                    c.span,
                    format!(
                        "`{}` is not a valid claim name: use 1 to 64 ASCII letters, digits, and \
                         `_`, starting with a letter, other than a reserved Lean or Anneal name",
                        id.escape_debug()
                    ),
                ));
            }
            f.claim = Some(id.clone());
        }
        if let Clause::VacuousOk(reason) = &c.clause {
            f.vacuous_ok = Some(reason.clone());
        }
    }
    Ok(f)
}

/// Names that a claim identifier may not take, compared case-insensitively:
/// Anneal's module roots and the Lean names a claim namespace could shadow.
const RESERVED_CLAIM_NAMES: &[&str] = &[
    "Trusted",
    "Anneal",
    "Captured",
    "Expected",
    "Specs",
    "Spec",
    "Hints",
    "Unstable",
    "Generated",
    "Proof",
    "ProofLib",
    "Pure",
    "Shared",
    "Handwritten",
    "Bodies",
    "TraitMeta",
    "Init",
    "Lean",
    "Std",
    "Option",
    "List",
    "Nat",
    "Int",
    "Bool",
    "Fin",
    "BitVec",
    "Classical",
    "Prop",
    "Type",
    "Sort",
    "True",
    "False",
    "namespace",
    "section",
    "end",
    "def",
    "theorem",
    "open",
    "import",
    "module",
    "prelude",
    "private",
    "public",
    "fun",
    "match",
    "with",
    "if",
    "then",
    "else",
    "let",
    "do",
    "where",
    "instance",
    "structure",
    "class",
    "inductive",
    "axiom",
    "variable",
    "universe",
    // Identifier components that `cargo-anneal`'s specification preflight
    // rejects anywhere in a specification.
    "autoParam",
    "panic",
    "panicCore",
    "panicWithPos",
    "panicWithPosWithDecl",
    "outOfBounds",
    "repeatM",
    "sliceOrPanic",
];

/// Whether `id` can name a claim: a 1-to-64-character ASCII identifier that
/// starts with a letter and is not reserved.
pub fn is_claim_ident(id: &str) -> bool {
    (1..=64).contains(&id.len())
        && id.starts_with(|c: char| c.is_ascii_alphabetic())
        && id.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !RESERVED_CLAIM_NAMES.iter().any(|r| r.eq_ignore_ascii_case(id))
}

/// Records the leading `anneal` ident span of direct
/// `anneal::{loop_invariant,proof_assert,snapshot}!` invocations inside a
/// function/method body (and any `by { ... }` sub-hints inside `proof_assert!`)
/// while intentionally NOT descending into non-hint macro invocation arguments.
fn record_handled_hint_macro(mac: &syn::Macro, handled: &mut Vec<Span>) {
    if mac.path.segments.len() != 2 {
        return;
    }
    let first = norm_ident_str(&mac.path.segments[0].ident.to_string()).to_owned();
    let second = norm_ident_str(&mac.path.segments[1].ident.to_string()).to_owned();
    if first != "anneal" || !HINT_VERBS.contains(&second.as_str()) {
        return;
    }
    handled.push(mac.path.segments[0].ident.span());
    if second == "proof_assert" {
        record_handled_subhints_in_proof_assert(mac.tokens.clone(), handled);
    }
}

fn record_handled_subhints_in_proof_assert(tokens: TokenStream, handled: &mut Vec<Span>) {
    let parts = split_commas(tokens);
    if parts.len() < 2 {
        return;
    }
    let second: Vec<TokenTree> = parts[1].clone().into_iter().collect();
    if let [TokenTree::Ident(kw), TokenTree::Group(g)] = second.as_slice() {
        if norm_ident_str(&kw.to_string()) == "by" && g.delimiter() == Delimiter::Brace {
            record_handled_hint_macros_in_tokens(g.stream(), handled);
        }
    }
}

/// Scans a flat token stream (a `proof_assert!(..., by { ... })` body or a
/// `macro_rules!` RHS transcriber) for direct `anneal::<hint>!(...)`
/// invocations, skipping the argument groups of any non-hint macro invocation
/// so `other_mac!(anneal::proof_assert!())` is never marked handled.
fn record_handled_hint_macros_in_tokens(stream: TokenStream, handled: &mut Vec<Span>) {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let colon = |j: usize| matches!(tts.get(j), Some(TokenTree::Punct(p)) if p.as_char() == ':');
    let mut i = 0;
    while i < tts.len() {
        if let TokenTree::Ident(id) = &tts[i] {
            let id_name = norm_ident_str(&id.to_string()).to_owned();
            let preceded_by_ident_path = i >= 3
                && colon(i - 1)
                && colon(i - 2)
                && matches!(tts.get(i - 3), Some(TokenTree::Ident(_)));
            if id_name == "anneal"
                && !preceded_by_ident_path
                && colon(i + 1)
                && colon(i + 2)
                && matches!(tts.get(i + 4), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                && matches!(tts.get(i + 5), Some(TokenTree::Group(_)))
            {
                if let Some(TokenTree::Ident(v)) = tts.get(i + 3) {
                    let verb = norm_ident_str(&v.to_string()).to_owned();
                    if HINT_VERBS.contains(&verb.as_str()) {
                        handled.push(id.span());
                        if verb == "proof_assert" {
                            if let Some(TokenTree::Group(g)) = tts.get(i + 5) {
                                record_handled_subhints_in_proof_assert(g.stream(), handled);
                            }
                        }
                        i += 6;
                        continue;
                    }
                }
            }
            // Skip non-hint macro invocation arguments (`foo!(...)` or
            // `a::b!(...)`).
            if matches!(tts.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                && matches!(tts.get(i + 2), Some(TokenTree::Group(_)))
            {
                i += 3;
                continue;
            }
        }
        if let TokenTree::Group(g) = &tts[i] {
            // Recurse into control-flow / block braces inside `macro_rules!`
            // RHS, never into attribute brackets (`#[...]`).
            let is_attr = g.delimiter() == Delimiter::Bracket
                && (i >= 1
                    && matches!(tts.get(i - 1), Some(TokenTree::Punct(p)) if p.as_char() == '#')
                    || i >= 2
                        && matches!(tts.get(i - 2), Some(TokenTree::Punct(p)) if p.as_char() == '#')
                        && matches!(tts.get(i - 1), Some(TokenTree::Punct(p)) if p.as_char() == '!'));
            let is_macro_rep = g.delimiter() == Delimiter::Parenthesis
                && i >= 1
                && matches!(tts.get(i - 1), Some(TokenTree::Punct(p)) if p.as_char() == '$');
            if !is_attr && (g.delimiter() == Delimiter::Brace || is_macro_rep) {
                record_handled_hint_macros_in_tokens(g.stream(), handled);
            }
        }
        i += 1;
    }
}

/// Collects the exact byte offsets (in `text`) of leading `anneal` identifiers
/// belonging to active hint macro invocations (including optional leading `::`
/// and nested `by { ... }` sub-hints) within each `(lo, hi)` hint invocation
/// span reported by `mir_span_map.json`. Attributes (`#[anneal::...]`) and
/// non-hint macro arguments inside those spans are never included.
pub(crate) fn collect_handled_hint_byte_offsets(
    text: &str,
    inv_spans: &[(u32, u32)],
) -> std::collections::BTreeSet<usize> {
    let mut offsets = std::collections::BTreeSet::new();
    for &(lo, hi) in inv_spans {
        let (lo, hi) = (lo as usize, hi as usize);
        if lo >= hi || hi > text.len() || !text.is_char_boundary(lo) || !text.is_char_boundary(hi) {
            continue;
        }
        let slice = &text[lo..hi];
        let Ok(stream) = slice.parse::<TokenStream>() else {
            continue;
        };
        let sm = crate::diag::SourceMap::new(slice);
        let mut local_handled = Vec::new();
        record_handled_hint_macros_in_tokens(stream, &mut local_handled);
        for sp in local_handled {
            offsets.insert(lo + sm.span(sp).start_byte);
        }
    }
    offsets
}

/// Scans ONLY the RHS transcriber groups (after `=>`) of a `macro_rules!` item
/// so legitimate hint-wrapper macros remain allowed while LHS patterns and
/// arbitrary macro arguments are never exempted.
fn record_handled_hint_macros_in_macro_rules(tokens: TokenStream, handled: &mut Vec<Span>) {
    let tts: Vec<TokenTree> = tokens.into_iter().collect();
    let mut i = 0;
    while i < tts.len() {
        let is_arrow = matches!(tts.get(i), Some(TokenTree::Punct(p)) if p.as_char() == '=')
            && matches!(tts.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '>');
        if is_arrow {
            if let Some(TokenTree::Group(rhs)) = tts.get(i + 2) {
                record_handled_hint_macros_in_tokens(rhs.stream(), handled);
                i += 3;
                continue;
            }
        }
        i += 1;
    }
}

fn record_handled_hint_macros_in_block(block: &syn::Block, handled: &mut Vec<Span>) {
    for stmt in &block.stmts {
        record_handled_hint_macros_in_stmt(stmt, handled);
    }
}

fn record_handled_hint_macros_in_stmt(stmt: &syn::Stmt, handled: &mut Vec<Span>) {
    match stmt {
        syn::Stmt::Local(loc) => {
            if let Some(init) = &loc.init {
                record_handled_hint_macros_in_expr(&init.expr, handled);
                if let Some((_, diverge)) = &init.diverge {
                    record_handled_hint_macros_in_expr(diverge, handled);
                }
            }
        }
        syn::Stmt::Expr(e, _) => record_handled_hint_macros_in_expr(e, handled),
        syn::Stmt::Macro(sm) => record_handled_hint_macro(&sm.mac, handled),
        syn::Stmt::Item(it) => record_handled_hint_macros_in_item(it, handled),
    }
}

fn record_handled_hint_macros_in_item(item: &syn::Item, handled: &mut Vec<Span>) {
    match item {
        syn::Item::Fn(f) => record_handled_hint_macros_in_block(&f.block, handled),
        syn::Item::Impl(imp) => {
            for ii in &imp.items {
                if let syn::ImplItem::Fn(f) = ii {
                    record_handled_hint_macros_in_block(&f.block, handled);
                }
            }
        }
        syn::Item::Trait(t) => {
            for ti in &t.items {
                if let syn::TraitItem::Fn(f) = ti {
                    if let Some(block) = &f.default {
                        record_handled_hint_macros_in_block(block, handled);
                    }
                }
            }
        }
        syn::Item::Mod(m) => {
            if let Some((_, items)) = &m.content {
                for it in items {
                    record_handled_hint_macros_in_item(it, handled);
                }
            }
        }
        syn::Item::Macro(m) if m.mac.path.is_ident("macro_rules") => {
            record_handled_hint_macros_in_macro_rules(m.mac.tokens.clone(), handled);
        }
        _ => {}
    }
}

fn record_handled_hint_macros_in_expr(expr: &syn::Expr, handled: &mut Vec<Span>) {
    match expr {
        syn::Expr::Macro(em) => record_handled_hint_macro(&em.mac, handled),
        syn::Expr::Block(b) => record_handled_hint_macros_in_block(&b.block, handled),
        syn::Expr::Unsafe(u) => record_handled_hint_macros_in_block(&u.block, handled),
        syn::Expr::Async(a) => record_handled_hint_macros_in_block(&a.block, handled),
        syn::Expr::TryBlock(t) => record_handled_hint_macros_in_block(&t.block, handled),
        syn::Expr::Const(c) => record_handled_hint_macros_in_block(&c.block, handled),
        syn::Expr::Loop(l) => record_handled_hint_macros_in_block(&l.body, handled),
        syn::Expr::While(w) => {
            record_handled_hint_macros_in_expr(&w.cond, handled);
            record_handled_hint_macros_in_block(&w.body, handled);
        }
        syn::Expr::ForLoop(f) => {
            record_handled_hint_macros_in_expr(&f.expr, handled);
            record_handled_hint_macros_in_block(&f.body, handled);
        }
        syn::Expr::If(i) => {
            record_handled_hint_macros_in_expr(&i.cond, handled);
            record_handled_hint_macros_in_block(&i.then_branch, handled);
            if let Some((_, eb)) = &i.else_branch {
                record_handled_hint_macros_in_expr(eb, handled);
            }
        }
        syn::Expr::Match(m) => {
            record_handled_hint_macros_in_expr(&m.expr, handled);
            for arm in &m.arms {
                if let Some((_, g)) = &arm.guard {
                    record_handled_hint_macros_in_expr(g, handled);
                }
                record_handled_hint_macros_in_expr(&arm.body, handled);
            }
        }
        syn::Expr::Closure(c) => record_handled_hint_macros_in_expr(&c.body, handled),
        syn::Expr::Paren(p) => record_handled_hint_macros_in_expr(&p.expr, handled),
        syn::Expr::Group(g) => record_handled_hint_macros_in_expr(&g.expr, handled),
        syn::Expr::Let(l) => record_handled_hint_macros_in_expr(&l.expr, handled),
        syn::Expr::Assign(a) => {
            record_handled_hint_macros_in_expr(&a.left, handled);
            record_handled_hint_macros_in_expr(&a.right, handled);
        }
        syn::Expr::Binary(b) => {
            record_handled_hint_macros_in_expr(&b.left, handled);
            record_handled_hint_macros_in_expr(&b.right, handled);
        }
        syn::Expr::Unary(u) => record_handled_hint_macros_in_expr(&u.expr, handled),
        syn::Expr::Call(c) => {
            record_handled_hint_macros_in_expr(&c.func, handled);
            for a in &c.args {
                record_handled_hint_macros_in_expr(a, handled);
            }
        }
        syn::Expr::MethodCall(m) => {
            record_handled_hint_macros_in_expr(&m.receiver, handled);
            for a in &m.args {
                record_handled_hint_macros_in_expr(a, handled);
            }
        }
        syn::Expr::Tuple(t) => {
            for e in &t.elems {
                record_handled_hint_macros_in_expr(e, handled);
            }
        }
        syn::Expr::Array(a) => {
            for e in &a.elems {
                record_handled_hint_macros_in_expr(e, handled);
            }
        }
        syn::Expr::Repeat(r) => {
            record_handled_hint_macros_in_expr(&r.expr, handled);
            record_handled_hint_macros_in_expr(&r.len, handled);
        }
        syn::Expr::Struct(s) => {
            for f in &s.fields {
                record_handled_hint_macros_in_expr(&f.expr, handled);
            }
            if let Some(rest) = &s.rest {
                record_handled_hint_macros_in_expr(rest, handled);
            }
        }
        syn::Expr::Index(ix) => {
            record_handled_hint_macros_in_expr(&ix.expr, handled);
            record_handled_hint_macros_in_expr(&ix.index, handled);
        }
        syn::Expr::Field(f) => record_handled_hint_macros_in_expr(&f.base, handled),
        syn::Expr::Cast(c) => record_handled_hint_macros_in_expr(&c.expr, handled),
        syn::Expr::Reference(r) => record_handled_hint_macros_in_expr(&r.expr, handled),
        syn::Expr::Try(t) => record_handled_hint_macros_in_expr(&t.expr, handled),
        syn::Expr::Return(r) => {
            if let Some(e) = &r.expr {
                record_handled_hint_macros_in_expr(e, handled);
            }
        }
        syn::Expr::Break(b) => {
            if let Some(e) = &b.expr {
                record_handled_hint_macros_in_expr(e, handled);
            }
        }
        syn::Expr::Range(r) => {
            if let Some(e) = &r.start {
                record_handled_hint_macros_in_expr(e, handled);
            }
            if let Some(e) = &r.end {
                record_handled_hint_macros_in_expr(e, handled);
            }
        }
        _ => {}
    }
}

/// Walks the items of one Rust source file whose module path is `module`,
/// collecting inline `#[cfg_attr(anneal, anneal::spec(...))]` items and
/// `anneal::external_spec!` invocations.
///
/// This entry point returns no [`StructTable`], so it resolves no file-local
/// struct: a signature that names one is deferred as an unsupported type,
/// and no collected item carries a [`Ty::Struct`] that nothing could look
/// up. [`crate::lower_with`] resolves structs.
pub fn collect_items(
    items: &[syn::Item],
    module: &[String],
    out: &mut Collected,
) -> Result<(), Diagnostic> {
    let mut structs = StructTable::default();
    // An index of no items defines no struct.
    let mut resolver = TypeResolver::new(&[], module, 0, &mut structs);
    collect_items_in(items, module, &[], &mut resolver, out)
}

/// Walks the items of one Rust source file, resolving file-local structs and
/// tuple structs into `structs`.
pub(crate) fn collect_items_with_structs(
    items: &[syn::Item],
    module: &[String],
    file_idx: usize,
    structs: &mut StructTable,
    out: &mut Collected,
) -> Result<(), Diagnostic> {
    let mut resolver = TypeResolver::new(items, module, file_idx, structs);
    collect_items_in(items, module, &[], &mut resolver, out)
}

fn collect_items_in(
    items: &[syn::Item],
    module: &[String],
    rel_mod: &[String],
    resolver: &mut TypeResolver<'_>,
    out: &mut Collected,
) -> Result<(), Diagnostic> {
    for item in items {
        match item {
            syn::Item::Fn(f) => {
                record_handled_hint_macros_in_block(&f.block, &mut out.handled);
                let attrs = collect_attrs(&f.attrs, false, &mut out.handled)?;
                if attrs.pure {
                    let mut ctx = LetTypeCtx {
                        resolver,
                        self_ty: None,
                        cur_mod: rel_mod,
                        ext_root_fallback: false,
                    };
                    out.push_helper_with(&attrs, &f.sig, &f.block, Some(&mut ctx))?;
                } else if let Some(spec) = attrs.spec.clone() {
                    attrs.reject_assume_stub("on a function with `#[anneal::spec]`")?;
                    let path = join_path(module, &f.sig.ident.to_string());
                    let mut ctx = LetTypeCtx {
                        resolver,
                        self_ty: None,
                        cur_mod: rel_mod,
                        ext_root_fallback: false,
                    };
                    let mut spec_f = apply_target(spec_fn_deferred_with(
                        path,
                        &f.sig,
                        None,
                        Some(&mut ctx),
                        spec,
                        None,
                        Vec::new(),
                    )?)?;
                    spec_f.doc_items = extract_doc_items(&f.attrs);
                    out.fns.push(spec_f);
                }
            }
            syn::Item::Impl(imp) => {
                let mut cached_self_ty: Option<Result<Ty, Diagnostic>> = None;
                for ii in &imp.items {
                    let syn::ImplItem::Fn(f) = ii else { continue };
                    record_handled_hint_macros_in_block(&f.block, &mut out.handled);
                    let attrs = collect_attrs(&f.attrs, false, &mut out.handled)?;
                    if attrs.pure {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            f.sig.span(),
                            "`#[anneal::pure]` helpers must be free functions",
                        ));
                    }
                    let Some(spec) = attrs.spec.clone() else {
                        continue;
                    };
                    attrs.reject_assume_stub("on an impl method with `#[anneal::spec]`")?;
                    let mut impl_deferred = Vec::new();
                    if !imp.generics.params.is_empty() || imp.generics.where_clause.is_some() {
                        impl_deferred.push(Diagnostic::new(
                            "E_ANNEAL_UNSUPPORTED_TYPE",
                            imp.generics.span(),
                            "generic `impl` blocks are not supported by profile v1 specifications",
                        ));
                    }
                    let self_ty_res = cached_self_ty.get_or_insert_with(|| {
                        resolver.resolve_type(&imp.self_ty, None, rel_mod, false)
                    });
                    let base = if module.is_empty() {
                        match &imp.trait_ {
                            Some((None, tr, _)) => {
                                let self_path = match type_path(&imp.self_ty) {
                                    Ok(p) => p,
                                    Err(d) => {
                                        impl_deferred.push(d);
                                        token_path(imp.self_ty.to_token_stream())
                                    }
                                };
                                let tr_path = match trait_path(tr) {
                                    Ok(p) => p,
                                    Err(d) => {
                                        impl_deferred.push(d);
                                        token_path(tr.to_token_stream())
                                    }
                                };
                                format!("<{self_path} as {tr_path}>::{}", f.sig.ident)
                            }
                            _ => String::new(),
                        }
                    } else {
                        String::new()
                    };
                    let mut ctx = LetTypeCtx {
                        resolver,
                        self_ty: Some(&*self_ty_res),
                        cur_mod: rel_mod,
                        ext_root_fallback: false,
                    };
                    let mut spec_f = apply_target(spec_fn_deferred_with(
                        base,
                        &f.sig,
                        None,
                        Some(&mut ctx),
                        spec,
                        None,
                        impl_deferred,
                    )?)?;
                    if spec_f.path.is_empty() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_TARGET_REQUIRED",
                            f.sig.span(),
                            "this `impl` method requires an explicit `target = \"...\"` clause",
                        ));
                    }
                    spec_f.doc_items = extract_doc_items(&f.attrs);
                    out.fns.push(spec_f);
                }
            }
            syn::Item::Mod(m) => {
                if let Some((_, sub_items)) = &m.content {
                    let mut sub = module.to_vec();
                    sub.push(m.ident.to_string());
                    let mut sub_rel = rel_mod.to_vec();
                    sub_rel.push(m.ident.to_string());
                    collect_items_in(sub_items, &sub, &sub_rel, resolver, out)?;
                }
            }
            syn::Item::ForeignMod(fm) => {
                for fi in &fm.items {
                    let syn::ForeignItem::Fn(f) = fi else { continue };
                    let attrs = collect_attrs(&f.attrs, false, &mut out.handled)?;
                    if attrs.pure {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            f.sig.span(),
                            "`#[anneal::pure]` helpers must be free functions",
                        ));
                    }
                    if let Some((_, span)) = attrs.spec {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            span,
                            "`#[anneal::spec]` is not supported directly on `extern` items",
                        ));
                    }
                }
            }
            syn::Item::Struct(s) => {
                collect_type_or_trait_attrs(
                    &s.attrs,
                    AttrItemKind::StructOrEnum,
                    &mut out.handled,
                )?;
            }
            syn::Item::Enum(e) => {
                collect_type_or_trait_attrs(
                    &e.attrs,
                    AttrItemKind::StructOrEnum,
                    &mut out.handled,
                )?;
            }
            syn::Item::Trait(t) => {
                collect_type_or_trait_attrs(&t.attrs, AttrItemKind::Trait, &mut out.handled)?;
                for ti in &t.items {
                    if let syn::TraitItem::Fn(f) = ti {
                        if let Some(block) = &f.default {
                            record_handled_hint_macros_in_block(block, &mut out.handled);
                        }
                        collect_type_or_trait_attrs(
                            &f.attrs,
                            AttrItemKind::TraitMethod,
                            &mut out.handled,
                        )?;
                    }
                }
            }
            syn::Item::Macro(m) if is_external_spec_macro(&m.mac.path) => {
                if m.mac.path.segments.len() == 2 {
                    out.handled.push(m.mac.path.segments[0].ident.span());
                }
                parse_external_with(m.mac.tokens.clone(), out, Some(resolver), rel_mod)?;
            }
            syn::Item::Macro(m) if m.mac.path.is_ident("macro_rules") => {
                record_handled_hint_macros_in_macro_rules(m.mac.tokens.clone(), &mut out.handled);
            }
            _ => {}
        }
    }
    Ok(())
}

/// `anneal::` uses this parser cannot follow, with a diagnostic code:
/// - `anneal::{spec,pure,model,invariant,assume_stub,external_spec}`, retired
///   attributes, and proof-hint paths that are not in `handled`, i.e. in
///   positions this parser does not read (for example inside a function body or
///   a `cfg_attr` with another predicate), which would otherwise be dropped
///   silently; and
/// - imports or renames of the crate (`use anneal::*`, `use anneal::{..}`,
///   `use anneal as a`, `extern crate anneal as a`), after which a bare
///   `#[spec(..)]` or `#[a::spec(..)]` would be a live attribute this parser
///   does not recognize.
pub fn ignored_anneal_paths(stream: TokenStream, handled: &[Span]) -> Vec<(Span, &'static str)> {
    fn key(s: Span) -> (usize, usize) {
        (s.start().line, s.start().column)
    }
    fn walk(
        stream: TokenStream,
        handled: &[(usize, usize)],
        in_attr: bool,
        out: &mut Vec<(Span, &'static str)>,
    ) {
        let tts: Vec<TokenTree> = stream.into_iter().collect();
        let is_attr_bracket = |idx: usize| -> bool {
            let bang_bracket = idx >= 2
                && matches!(tts.get(idx - 2), Some(TokenTree::Punct(p)) if p.as_char() == '#')
                && matches!(tts.get(idx - 1), Some(TokenTree::Punct(p)) if p.as_char() == '!');
            let hash_bracket = idx >= 1
                && matches!(tts.get(idx - 1), Some(TokenTree::Punct(p)) if p.as_char() == '#');
            bang_bracket || hash_bracket
        };
        let colon =
            |j: usize| matches!(tts.get(j), Some(TokenTree::Punct(p)) if p.as_char() == ':');
        for (i, tt) in tts.iter().enumerate() {
            if let TokenTree::Group(g) = tt {
                if g.delimiter() == Delimiter::Bracket && is_attr_bracket(i) {
                    walk(g.stream(), handled, true, out);
                } else if in_attr
                    && g.delimiter() == Delimiter::Parenthesis
                    && i >= 1
                    && matches!(
                        &tts[i - 1],
                        TokenTree::Ident(id) if norm_ident_str(&id.to_string()) == "cfg_attr"
                    )
                {
                    let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                    if let Some(comma) = inner
                        .iter()
                        .position(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ','))
                    {
                        let pred: TokenStream = inner[..comma].iter().cloned().collect();
                        let attrs: TokenStream = inner[comma + 1..].iter().cloned().collect();
                        walk(pred, handled, false, out);
                        walk(attrs, handled, true, out);
                    } else {
                        walk(g.stream(), handled, false, out);
                    }
                } else {
                    walk(g.stream(), handled, false, out);
                }
            }
            let TokenTree::Ident(id) = tt else { continue };
            let path = colon(i + 1) && colon(i + 2);
            let is_final_seg = !(colon(i + 4) && colon(i + 5));
            let attr_head = i == 0
                || matches!(
                    tts.get(i - 1),
                    Some(TokenTree::Punct(p)) if p.as_char() == ',' || p.as_char() == ':'
                );
            let id_raw = id.to_string();
            let id_name = norm_ident_str(&id_raw);
            if id_name == "anneal" {
                let renamed = matches!(tts.get(i + 1), Some(TokenTree::Ident(n)) if n == "as");
                let glob = path
                    && matches!(tts.get(i + 3), Some(TokenTree::Punct(p)) if p.as_char() == '*')
                    || path
                        && matches!(tts.get(i + 3), Some(TokenTree::Group(g))
                            if g.delimiter() == Delimiter::Brace);
                let verb = match tts.get(i + 3) {
                    Some(TokenTree::Ident(n)) => norm_ident_str(&n.to_string()).to_owned(),
                    _ => String::new(),
                };
                let named =
                    path && SPEC_ATTRS.iter().chain(["external_spec"].iter()).any(|k| verb == *k);
                let is_retired_attr = path && RETIRED_ATTRS.iter().any(|k| verb == *k);
                let bang = path
                    && matches!(tts.get(i + 4), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                    && matches!(tts.get(i + 5), Some(TokenTree::Group(_)));
                let is_hint = bang && HINT_VERBS.iter().any(|k| verb == *k);
                let is_retired_hint = bang && RETIRED_HINT_VERBS.iter().any(|k| verb == *k);
                let unknown_macro = bang && !is_hint && !is_retired_hint && verb != "external_spec";
                if renamed || glob {
                    out.push((id.span(), "E_ANNEAL_UNSUPPORTED_IMPORT"));
                } else if is_retired_hint {
                    out.push((id.span(), "E_ANNEAL_RETIRED_HINT_MACRO"));
                } else if unknown_macro {
                    let code = if verb == "assume" {
                        "E_ANNEAL_FORBIDDEN_ASSUME_HINT"
                    } else {
                        "E_ANNEAL_UNKNOWN_HINT_MACRO"
                    };
                    out.push((id.span(), code));
                } else if !bang && is_retired_attr && !handled.contains(&key(id.span())) {
                    out.push((id.span(), "E_ANNEAL_RETIRED_ATTRIBUTE"));
                } else if (is_hint || named) && !handled.contains(&key(id.span())) {
                    out.push((id.span(), "E_ANNEAL_IGNORED_ATTRIBUTE"));
                }
            } else if path && is_final_seg {
                // Reject Cargo-renamed `#[alias::spec(...)]` attributes and
                // `alias::external_spec! { ... }` invocations that bypass
                // `id == "anneal"`.
                let Some(TokenTree::Ident(n)) = tts.get(i + 3) else { continue };
                let raw_name = n.to_string();
                let name = norm_ident_str(&raw_name);
                let is_attr = in_attr
                    && attr_head
                    && (SPEC_ATTRS.contains(&name) || RETIRED_ATTRS.contains(&name));
                let is_macro = name == "external_spec"
                    && matches!(tts.get(i + 4), Some(TokenTree::Punct(p)) if p.as_char() == '!')
                    && matches!(tts.get(i + 5), Some(TokenTree::Group(_)));
                if is_attr || is_macro {
                    out.push((id.span(), "E_ANNEAL_UNSUPPORTED_IMPORT"));
                }
            }
        }
    }
    let handled: Vec<_> = handled.iter().map(|s| key(*s)).collect();
    let mut out = Vec::new();
    walk(stream, &handled, false, &mut out);
    out
}

/// Uses of the `anneal` cfg, or of the identifier `anneal`, other than
/// `#[cfg_attr(anneal, A)]` where `A` is `anneal::spec(..)`, `anneal::pure`,
/// `anneal::model(..)`, `anneal::invariant(..)`, or `anneal::assume_stub(..)`,
/// and `anneal::` paths.
///
/// Those attributes carry specifications and nothing else. Any other code
/// conditional on `anneal` (a `#[cfg(anneal)]` item, a compound predicate such
/// as `cfg_attr(any(anneal, x), ..)`, or `cfg!(anneal)`) would make the crate
/// the specifications describe differ from the crate users build. A macro can
/// assemble such a predicate from tokens that are never adjacent in the source
/// (`#[cfg($p)]` with `m!(not(anneal))`), so the identifier `anneal` is
/// reserved: it may appear only as the predicate of an accepted `cfg_attr` or
/// at the start of an
/// `anneal::{spec,pure,model,invariant,assume_stub,external_spec}` or
/// proof-hint path.
pub fn cfg_anneal_misuse(stream: TokenStream) -> Vec<Span> {
    /// Whether `id` is `name`, written plainly or as the raw identifier
    /// `r#name`, which `rustc` treats identically in a cfg.
    fn is(id: &proc_macro2::Ident, name: &str) -> bool {
        let s = id.to_string();
        s.strip_prefix("r#").unwrap_or(&s) == name
    }
    fn mentions_anneal(stream: TokenStream) -> bool {
        stream.into_iter().any(|tt| match tt {
            TokenTree::Ident(id) => is(&id, "anneal"),
            TokenTree::Group(g) => mentions_anneal(g.stream()),
            _ => false,
        })
    }
    fn is_spec_attr(part: &[TokenTree]) -> bool {
        let colon =
            |t: Option<&TokenTree>| matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == ':');
        let head = matches!(part.first(), Some(TokenTree::Ident(a)) if a == "anneal")
            && colon(part.get(1))
            && colon(part.get(2));
        let name = match part.get(3) {
            Some(TokenTree::Ident(n)) => n.to_string(),
            _ => return false,
        };
        let args_ok = match &part[4.min(part.len())..] {
            [] => true,
            [TokenTree::Group(g)] => g.delimiter() == Delimiter::Parenthesis,
            _ => false,
        };
        head && SPEC_ATTRS.iter().chain(RETIRED_ATTRS.iter()).any(|k| name == *k) && args_ok
    }
    /// Walks `stream`. `in_attr` is set inside `#[..]` and `#![..]`;
    /// `reported` inside a group already reported, so that one misuse yields
    /// one diagnostic; `allow_first` for the arguments of an accepted
    /// `cfg_attr`, whose first token is its `anneal` predicate.
    fn walk(
        stream: TokenStream,
        in_attr: bool,
        reported: bool,
        allow_first: bool,
        out: &mut Vec<Span>,
    ) {
        let tts: Vec<TokenTree> = stream.into_iter().collect();
        let punct = |j: Option<usize>, c: char| matches!(j.and_then(|j| tts.get(j)), Some(TokenTree::Punct(p)) if p.as_char() == c);
        let group = |j: usize| match tts.get(j) {
            Some(TokenTree::Group(g)) => Some(g.stream()),
            _ => None,
        };
        // Groups whose contents are already reported, and the arguments of
        // accepted `cfg_attr`s.
        let mut covered = vec![false; tts.len() + 2];
        let mut accepted = vec![false; tts.len() + 2];
        for (i, tt) in tts.iter().enumerate() {
            if let TokenTree::Group(g) = tt {
                // `#[..]` or `#![..]`.
                let attr = in_attr
                    || (g.delimiter() == Delimiter::Bracket
                        && (punct(i.checked_sub(1), '#')
                            || (punct(i.checked_sub(1), '!') && punct(i.checked_sub(2), '#'))));
                walk(g.stream(), attr, reported || covered[i], accepted[i], out);
                continue;
            }
            let TokenTree::Ident(id) = tt else { continue };
            if reported {
                continue;
            }
            // The index of the arguments of a misused `cfg`, `cfg!`, or
            // `cfg_attr`.
            let mut misused = None;
            if is(id, "anneal") {
                // Exactly `SPEC_ATTRS`, `RETIRED_ATTRS`, `external_spec`,
                // `HINT_VERBS`, or `RETIRED_HINT_VERBS` under `anneal::`.
                // `ignored_anneal_paths` rejects those that are not in a
                // position the parser reads, such as macro arguments.
                let joint = matches!(tts.get(i + 1),
                    Some(TokenTree::Punct(p)) if p.as_char() == ':' && p.spacing() == Spacing::Joint);
                let no_trailing_colon = !(punct(Some(i + 4), ':') && punct(Some(i + 5), ':'));
                let named = no_trailing_colon
                    && matches!(tts.get(i + 3), Some(TokenTree::Ident(n))
                        if SPEC_ATTRS
                            .iter()
                            .chain(RETIRED_ATTRS.iter())
                            .chain(["external_spec"].iter())
                            .any(|k| n == k));
                let hint = matches!(tts.get(i + 3), Some(TokenTree::Ident(_)))
                    && punct(Some(i + 4), '!')
                    && group(i + 5).is_some();
                let path = *id == "anneal" && joint && punct(Some(i + 2), ':') && (named || hint);
                if !path && !(allow_first && i == 0) {
                    out.push(id.span());
                }
            } else if is(id, "cfg") && punct(Some(i + 1), '!') {
                if group(i + 2).is_some_and(mentions_anneal) {
                    misused = Some(i + 2);
                }
            } else if in_attr && is(id, "cfg") {
                if group(i + 1).is_some_and(mentions_anneal) {
                    misused = Some(i + 1);
                }
            } else if in_attr && is(id, "cfg_attr") {
                let Some(args) = group(i + 1) else { continue };
                let mut parts = split_commas(args).into_iter();
                let pred: Vec<TokenTree> = parts.next().unwrap_or_default().into_iter().collect();
                if !mentions_anneal(pred.iter().cloned().collect()) {
                    continue;
                }
                let exact = matches!(pred.as_slice(), [TokenTree::Ident(a)] if a == "anneal");
                let attrs: Vec<Vec<TokenTree>> = parts
                    .map(|p| p.into_iter().collect())
                    .filter(|p: &Vec<_>| !p.is_empty())
                    .collect();
                if exact && matches!(attrs.as_slice(), [a] if is_spec_attr(a)) {
                    accepted[i + 1] = true;
                } else {
                    misused = Some(i + 1);
                }
            }
            if let Some(args) = misused {
                out.push(id.span());
                covered[args] = true;
            }
        }
    }
    let mut out = Vec::new();
    walk(stream, false, false, false, &mut out);
    out
}

/// Checks only the syntax of an `anneal::spec(...)` argument list.
pub fn check_clause_syntax(stream: TokenStream, span: Span) -> Result<(), Diagnostic> {
    parse_clauses(stream, span).map(|_| ())
}

/// Checks only the syntax of an `anneal::invariant(...)` attribute, accepting
/// `#[anneal::invariant(Expr)]` and named `#[anneal::invariant(name: Expr)]`.
pub fn check_invariant_syntax(stream: TokenStream, span: Span) -> Result<(), Diagnostic> {
    let tts: Vec<TokenTree> = stream.clone().into_iter().collect();
    // Distinguish `name: Expr` (single `:`) from paths like `u8::MAX` (`::`).
    if tts.len() >= 2
        && matches!(&tts[0], TokenTree::Ident(id) if norm_ident_str(&id.to_string()) != "_")
        && matches!(&tts[1], TokenTree::Punct(p) if p.as_char() == ':')
        && !matches!(tts.get(2), Some(TokenTree::Punct(p)) if p.as_char() == ':')
    {
        if tts.len() == 2 {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                tts[1].span(),
                "expected an invariant predicate after `:`",
            ));
        }
        let rest: TokenStream = tts[2..].iter().cloned().collect();
        return parse_hint_expr(rest, span).map(|_| ());
    }
    parse_hint_expr(stream, span).map(|_| ())
}

fn is_standalone_eq(tts: &[TokenTree], idx: usize) -> bool {
    matches!(tts.get(idx), Some(TokenTree::Punct(p)) if p.as_char() == '=')
        && !matches!(tts.get(idx + 1), Some(TokenTree::Punct(q)) if matches!(q.as_char(), '=' | '>'))
}

/// Splits `anneal::model(...)` clauses at top-level commas without splitting
/// inside a leading `|...|` closure parameter list after `=` or inside
/// balanced `<...>` generic argument lists (on `ty`/`fields` clauses or after
/// `::` turbofish).
fn split_model_clauses(stream: TokenStream) -> Result<Vec<TokenStream>, Diagnostic> {
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let mut parts: Vec<Vec<TokenTree>> = vec![Vec::new()];
    let mut in_closure_params = false;
    let mut open_pipe_span: Option<Span> = None;
    let mut angle_depth: usize = 0;
    let mut open_angle_span: Option<Span> = None;
    let mut i = 0;

    while i < tts.len() {
        let cur = parts.last_mut().unwrap();
        let tt = &tts[i];

        if in_closure_params {
            cur.push(tt.clone());
            if matches!(tt, TokenTree::Punct(p) if p.as_char() == '|') {
                in_closure_params = false;
                open_pipe_span = None;
            }
            i += 1;
            continue;
        }

        // Check for a leading `|...|` closure parameter list immediately after
        // `=`.
        if angle_depth == 0
            && cur.len() == 2
            && is_standalone_eq(cur, 1)
            && matches!(tt, TokenTree::Punct(p) if p.as_char() == '|')
        {
            if let TokenTree::Punct(p) = tt {
                // `||` is a zero-parameter closure; consume both bars without
                // entering parameter-list mode.
                if p.spacing() == Spacing::Joint
                    && matches!(tts.get(i + 1), Some(TokenTree::Punct(q)) if q.as_char() == '|')
                {
                    cur.push(tt.clone());
                    cur.push(tts[i + 1].clone());
                    i += 2;
                    continue;
                }
            }
            cur.push(tt.clone());
            in_closure_params = true;
            open_pipe_span = Some(tt.span());
            i += 1;
            continue;
        }

        // Track generic `<...>` argument lists in type clauses (`ty`, `fields`)
        // or turbofish (`::<...>`), plus nested `<...>` once inside one.
        let clause_is_type = matches!(cur.first(), Some(TokenTree::Ident(id)) if {
            let raw = id.to_string();
            matches!(norm_ident_str(&raw), "ty" | "fields")
        }) && cur.len() >= 2
            && is_standalone_eq(cur, 1);

        let preceded_by_colons = cur.len() >= 2
            && matches!(
                (&cur[cur.len() - 2], &cur[cur.len() - 1]),
                (TokenTree::Punct(a), TokenTree::Punct(b))
                    if a.as_char() == ':' && a.spacing() == Spacing::Joint && b.as_char() == ':'
            );

        if let TokenTree::Punct(p) = tt {
            if p.as_char() == '<' && (angle_depth > 0 || clause_is_type || preceded_by_colons) {
                if angle_depth == 0 {
                    open_angle_span = Some(p.span());
                }
                angle_depth += 1;
                cur.push(tt.clone());
                i += 1;
                continue;
            }
            if p.as_char() == '>' && angle_depth > 0 {
                let is_arrow = matches!(
                    cur.last(),
                    Some(TokenTree::Punct(prev))
                        if prev.spacing() == Spacing::Joint
                            && matches!(prev.as_char(), '-' | '=')
                );
                if !is_arrow {
                    angle_depth -= 1;
                    if angle_depth == 0 {
                        open_angle_span = None;
                    }
                }
                cur.push(tt.clone());
                i += 1;
                continue;
            }
            if p.as_char() == ',' && angle_depth == 0 {
                parts.push(Vec::new());
                i += 1;
                continue;
            }
        }

        cur.push(tt.clone());
        i += 1;
    }

    if let Some(s) = open_angle_span {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            s,
            "unclosed `<...>` generic argument list in `anneal::model(...)`",
        ));
    }
    if let Some(s) = open_pipe_span {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            s,
            "unclosed `|...|` parameter list in `anneal::model(...)`",
        ));
    }

    if parts.last().is_some_and(Vec::is_empty) {
        parts.pop();
    }
    Ok(parts.into_iter().map(|v| v.into_iter().collect()).collect())
}

/// Checks only the syntax of an `anneal::model(...)` attribute, accepting
/// `card = <ident>`, `footprint = |<params>| <expr>`, `vacuous_ok = "..."`,
/// and custom model-view clauses (`ty`, `fields`, `decode`, `decode_opt`).
pub fn check_model_syntax(stream: TokenStream, span: Span) -> Result<(), Diagnostic> {
    let mut vacuous_ok_seen = false;
    let mut footprint_seen = false;
    let mut card_seen = false;
    let mut ty_seen = false;
    let mut fields_seen = false;
    let mut decode_seen = false;
    let mut decode_opt_seen = false;
    for part in split_model_clauses(stream)? {
        let tts: Vec<TokenTree> = part.clone().into_iter().collect();
        let Some(TokenTree::Ident(key_id)) = tts.first() else {
            let s = tts.first().map_or(span, TokenTree::span);
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                s,
                "expected a clause name inside `anneal::model(...)`",
            ));
        };
        let key_raw = key_id.to_string();
        let key = norm_ident_str(&key_raw);
        let key_span = key_id.span();
        match key {
            "vacuous_ok" => {
                if std::mem::replace(&mut vacuous_ok_seen, true) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        key_span,
                        "at most one `vacuous_ok` clause is allowed",
                    ));
                }
                let toks = tokenize(part);
                match &toks[1..] {
                    [eq, Tok::Lit(lit, lspan)] if eq.is_op("=") => {
                        match syn::Lit::new(lit.clone()) {
                            syn::Lit::Str(s)
                                if !s.value().trim().is_empty()
                                    && !s.value().chars().any(is_hidden_char) => {}
                            _ => {
                                return Err(Diagnostic::new(
                                    "E_ANNEAL_VACUOUS_OK_REASON",
                                    *lspan,
                                    "`vacuous_ok` requires a non-empty string literal \
                                     `vacuous_ok = \"...\"` without control or invisible \
                                     characters",
                                ));
                            }
                        }
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_VACUOUS_OK_REASON",
                            key_span,
                            "`vacuous_ok` requires a non-empty string literal \
                             `vacuous_ok = \"...\"` without control or invisible characters",
                        ));
                    }
                }
            }
            "footprint" => {
                if std::mem::replace(&mut footprint_seen, true) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        key_span,
                        "at most one `footprint` clause is allowed",
                    ));
                }
                if !is_standalone_eq(&tts, 1) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        key_span,
                        "`footprint` takes `= |self| <expr>`",
                    ));
                }
                let rest = &tts[2..];
                if !matches!(rest.first(), Some(TokenTree::Punct(p)) if p.as_char() == '|') {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        rest.first().map_or(key_span, TokenTree::span),
                        "`footprint` requires a closure `|self| <expr>`",
                    ));
                }
                let Some(close_bar) = rest[1..]
                    .iter()
                    .position(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == '|'))
                    .map(|p| p + 1)
                else {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        rest[0].span(),
                        "unclosed `|...|` parameter list in `footprint`",
                    ));
                };
                // Validate closure parameters: zero or more comma-separated
                // identifiers.
                let params = &rest[1..close_bar];
                let mut expect_ident = true;
                for pt in params {
                    match pt {
                        TokenTree::Ident(_) if expect_ident => expect_ident = false,
                        TokenTree::Punct(p) if p.as_char() == ',' && !expect_ident => {
                            expect_ident = true;
                        }
                        _ => {
                            return Err(Diagnostic::new(
                                "E_ANNEAL_SPEC_SYNTAX",
                                pt.span(),
                                "invalid parameter in `footprint` closure",
                            ));
                        }
                    }
                }
                if !params.is_empty() && expect_ident {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        params.last().unwrap().span(),
                        "trailing comma in `footprint` closure parameter list",
                    ));
                }
                let body_tts = &rest[close_bar + 1..];
                if body_tts.is_empty() {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        rest[close_bar].span(),
                        "expected an expression after `|` in `footprint`",
                    ));
                }
                let body: TokenStream = body_tts.iter().cloned().collect();
                parse_hint_expr(body, span)?;
            }
            "card" => {
                if std::mem::replace(&mut card_seen, true) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        key_span,
                        "at most one `card` clause is allowed",
                    ));
                }
                if tts.len() != 3
                    || !is_standalone_eq(&tts, 1)
                    || !matches!(&tts[2], TokenTree::Ident(_))
                {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        key_span,
                        "`card` takes `= <ident>` (such as `card = singleton`)",
                    ));
                }
            }
            "ty" | "fields" | "decode" | "decode_opt" => {
                let seen = match key {
                    "ty" => &mut ty_seen,
                    "fields" => &mut fields_seen,
                    "decode" => &mut decode_seen,
                    "decode_opt" => &mut decode_opt_seen,
                    _ => unreachable!(),
                };
                if std::mem::replace(seen, true) {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_DUPLICATE_CLAUSE",
                        key_span,
                        format!("at most one `{key}` clause is allowed"),
                    ));
                }
                let valid_eq = tts.len() >= 3 && is_standalone_eq(&tts, 1);
                let valid_call = tts.len() == 2
                    && matches!(
                        &tts[1],
                        TokenTree::Group(g)
                            if g.delimiter() == Delimiter::Parenthesis && !g.stream().is_empty()
                    );
                if !valid_eq && !valid_call {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        key_span,
                        format!("malformed `{key}` clause in `anneal::model(...)`"),
                    ));
                }
            }
            _ => {
                return Err(Diagnostic::new(
                    "E_ANNEAL_UNKNOWN_CLAUSE",
                    key_span,
                    format!("unknown `anneal::model` clause `{key}`"),
                ));
            }
        }
    }
    Ok(())
}

/// Checks only the syntax of an `external_spec! { ... }` body.
pub fn check_external_syntax(stream: TokenStream) -> Result<(), Diagnostic> {
    let mut c = Collected::default();
    parse_external(stream, &mut c)?;
    for f in c.fns {
        if let Some(d) = f.deferred_errors.into_iter().next() {
            return Err(d);
        }
    }
    for h in c.helpers {
        if let Some(d) = h.deferred_errors.into_iter().next() {
            return Err(d);
        }
    }
    Ok(())
}

/// Configuration for resolving in-body hint markers (`--hint-marker-path`,
/// `--hint-marker-verb`).
#[derive(Clone, Debug, Default)]
pub struct HintCheckConfig {
    /// Configured canonical marker paths (such as
    /// `zerocopy::anneal_hints::loop_invariant`), each stored as path segments.
    pub marker_paths: Vec<Vec<String>>,
    /// Explicit `(canonical_path, HintVerb)` pairs from `--hint-marker-verb`.
    pub marker_verbs: Vec<(String, HintVerb)>,
}

impl HintCheckConfig {
    /// Normalizes a `path` string (`::` separated, stripping any `r#` prefix).
    pub fn split_marker_path(path: &str) -> Vec<String> {
        path.split("::")
            .filter(|s| !s.is_empty())
            .map(|s| s.strip_prefix("r#").unwrap_or(s).to_owned())
            .collect()
    }

    /// Resolves a `mir_span_map.json` `macro_path` to a [`HintVerb`].
    pub fn resolve_verb(&self, macro_path: &str) -> Option<HintVerb> {
        let segs = Self::split_marker_path(macro_path.trim());
        self.resolve_segs(&segs).map(|(v, _)| v)
    }

    fn strip_rel_prefix(segs: &[String]) -> Option<&[String]> {
        if !matches!(segs.first().map(String::as_str), Some("self" | "super")) {
            return None;
        }
        let mut r = segs;
        while let Some(first) = r.first() {
            if first == "self" || first == "super" {
                r = &r[1..];
            } else {
                break;
            }
        }
        Some(r)
    }

    fn marker_matches(cfg_segs: &[String], segs: &[String]) -> bool {
        if cfg_segs == segs {
            return true;
        }
        if cfg_segs.len() == 2 {
            if segs.len() == 2
                && (segs[0] == "crate" || cfg_segs[0] == "crate")
                && cfg_segs[1] == segs[1]
            {
                return true;
            }
            if Self::strip_rel_prefix(segs) == Some(&cfg_segs[1..]) {
                return true;
            }
            return false;
        }
        if cfg_segs.len() >= 3 && segs.len() >= 2 {
            if (segs[0] == "crate" || cfg_segs[0] == "crate")
                && cfg_segs.len() == segs.len()
                && cfg_segs[1..] == segs[1..]
            {
                return true;
            }
            let rel = if let Some(r) = Self::strip_rel_prefix(segs) {
                r
            } else if segs.len() < cfg_segs.len() {
                segs
            } else {
                return false;
            };
            if rel.len() >= 2 && cfg_segs.ends_with(rel) {
                return true;
            }
        }
        false
    }

    fn resolve_segs(&self, segs: &[String]) -> Option<(HintVerb, bool)> {
        if segs.is_empty() {
            return None;
        }
        let leaf = segs.last()?.as_str();
        for (p, v) in &self.marker_verbs {
            let p_segs = Self::split_marker_path(p.trim());
            if Self::marker_matches(&p_segs, segs) {
                return Some((*v, false));
            }
        }
        if segs.len() == 2 && segs[0] == "anneal" {
            if let Some(v) = HintVerb::parse_str(leaf) {
                return Some((v, true));
            }
        }
        if segs.len() >= 2 && self.marker_paths.iter().any(|m| Self::marker_matches(m, segs)) {
            if let Some(v) = HintVerb::parse_str(leaf) {
                return Some((v, false));
            }
        }
        None
    }

    fn matches_configured_leaf(&self, prefix: &[String], leaf: &str) -> bool {
        let mut full = prefix.to_vec();
        full.push(leaf.to_owned());
        self.resolve_segs(&full).is_some()
    }

    fn shim_module_names(&self) -> Vec<String> {
        let mut out = Vec::new();
        let mut push_mod = |m: &[String]| {
            if m.len() >= 3 {
                let mod_name = &m[m.len() - 2];
                if !matches!(mod_name.as_str(), "anneal" | "crate" | "self" | "super")
                    && !out.contains(mod_name)
                {
                    out.push(mod_name.clone());
                }
            }
        };
        for m in &self.marker_paths {
            push_mod(m);
        }
        for (p, _) in &self.marker_verbs {
            let m = Self::split_marker_path(p);
            push_mod(&m);
        }
        out
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HintCandidateKind {
    Facade,
    Shim,
    VerbNamed,
    Wrapper,
}

struct HintCandidate {
    lo: u32,
    hi: u32,
    span: Span,
    kind: HintCandidateKind,
    tail: bool,
    in_macro_rules: bool,
}

fn norm_ident_str(s: &str) -> &str {
    s.strip_prefix("r#").unwrap_or(s)
}

fn tt_is_punct(t: Option<&TokenTree>, c: char) -> bool {
    matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c)
}

fn collect_hint_candidates(
    tts: &[TokenTree],
    in_brace: bool,
    in_macro_rules: bool,
    cfg: &HintCheckConfig,
    wrappers: &BTreeSet<String>,
    map: &SourceMap<'_>,
    out: &mut Vec<HintCandidate>,
) {
    let mut i = 0;
    while i < tts.len() {
        let tt = &tts[i];
        if let TokenTree::Group(g) = tt {
            let mr_body = i >= 3
                && matches!(&tts[i - 3], TokenTree::Ident(m) if m == "macro_rules")
                && tt_is_punct(tts.get(i - 2), '!');
            let inner: Vec<TokenTree> = g.stream().into_iter().collect();
            collect_hint_candidates(
                &inner,
                g.delimiter() == Delimiter::Brace,
                in_macro_rules || mr_body,
                cfg,
                wrappers,
                map,
                out,
            );
            i += 1;
            continue;
        }
        let TokenTree::Ident(name) = tt else {
            i += 1;
            continue;
        };
        if !(tt_is_punct(tts.get(i + 1), '!')
            && matches!(tts.get(i + 2), Some(TokenTree::Group(_))))
        {
            i += 1;
            continue;
        }
        if name == "macro_rules" {
            i += 1;
            continue;
        }
        let mut segs = vec![norm_ident_str(&name.to_string()).to_owned()];
        let mut j = i;
        while j >= 3
            && tt_is_punct(tts.get(j - 1), ':')
            && tt_is_punct(tts.get(j - 2), ':')
            && matches!(&tts[j - 3], TokenTree::Ident(_))
        {
            if let TokenTree::Ident(s) = &tts[j - 3] {
                segs.insert(0, norm_ident_str(&s.to_string()).to_owned());
            }
            j -= 3;
        }
        if j >= 2 && tt_is_punct(tts.get(j - 1), ':') && tt_is_punct(tts.get(j - 2), ':') {
            j -= 2;
        }
        let last = segs.last().map(String::as_str).unwrap_or("");
        let resolved = cfg.resolve_segs(&segs);
        let is_verb = HINT_VERBS.contains(&last);
        let facade = resolved.is_some_and(|(_, f)| f);
        let shim = resolved.is_some_and(|(_, f)| !f);
        let resolved_verb = resolved.map(|(v, _)| v).or_else(|| HintVerb::parse_str(last));
        let kind = if facade {
            HintCandidateKind::Facade
        } else if shim {
            HintCandidateKind::Shim
        } else if is_verb {
            HintCandidateKind::VerbNamed
        } else if segs.len() == 1 && wrappers.contains(last) {
            HintCandidateKind::Wrapper
        } else {
            i += 1;
            continue;
        };
        let TokenTree::Group(g) = &tts[i + 2] else { unreachable!() };
        let lo = map.span(tts[j].span()).start_byte as u32;
        let hi = map.span(g.span()).end_byte as u32;
        let match_arm_tail = j >= 2
            && tt_is_punct(tts.get(j - 2), '=')
            && tt_is_punct(tts.get(j - 1), '>')
            && !tt_is_punct(tts.get(i + 3), ';');
        out.push(HintCandidate {
            lo,
            hi,
            span: tts[j].span(),
            kind,
            tail: (in_brace && i + 2 == tts.len() - 1) || match_arm_tail,
            in_macro_rules,
        });
        if resolved_verb == Some(HintVerb::ProofAssert) && kind != HintCandidateKind::Wrapper {
            // Sub-hints inside `proof_assert!(P, by { ... })` belong to this
            // outer `proof_assert!` anchor and do not get separate MIR triples.
            i += 3;
        } else {
            i += 1;
        }
    }
}

fn collect_local_hint_wrappers(
    tts: &[TokenTree],
    cfg: &HintCheckConfig,
    map: &SourceMap<'_>,
) -> BTreeSet<String> {
    fn defs(tts: &[TokenTree], out: &mut Vec<(String, Vec<TokenTree>)>) {
        for (i, tt) in tts.iter().enumerate() {
            if let TokenTree::Group(g) = tt {
                if i >= 3
                    && matches!(&tts[i - 3], TokenTree::Ident(m) if m == "macro_rules")
                    && tt_is_punct(tts.get(i - 2), '!')
                {
                    if let TokenTree::Ident(nm) = &tts[i - 1] {
                        out.push((
                            norm_ident_str(&nm.to_string()).to_owned(),
                            g.stream().into_iter().collect(),
                        ));
                    }
                }
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                defs(&inner, out);
            }
        }
    }
    let mut ds = Vec::new();
    defs(tts, &mut ds);
    let mut wrappers = BTreeSet::new();
    loop {
        let before = wrappers.len();
        for (nm, body) in &ds {
            let mut invs = Vec::new();
            collect_hint_candidates(body, false, true, cfg, &wrappers, map, &mut invs);
            if !invs.is_empty() {
                wrappers.insert(nm.clone());
            }
        }
        if wrappers.len() == before {
            break;
        }
    }
    wrappers
}

fn check_hint_imports(stream: TokenStream, cfg: &HintCheckConfig, out: &mut Vec<Diagnostic>) {
    fn check_tree(
        prefix: &mut Vec<String>,
        tree: &syn::UseTree,
        cfg: &HintCheckConfig,
        modules: &[String],
    ) -> bool {
        match tree {
            syn::UseTree::Path(p) => {
                prefix.push(norm_ident_str(&p.ident.to_string()).to_owned());
                let hit = check_tree(prefix, &p.tree, cfg, modules);
                prefix.pop();
                hit
            }
            syn::UseTree::Group(g) => g.items.iter().any(|t| check_tree(prefix, t, cfg, modules)),
            syn::UseTree::Glob(_) => {
                prefix.last().is_some_and(|m| m == "anneal" || modules.contains(m))
            }
            syn::UseTree::Name(n) => {
                let leaf_raw = n.ident.to_string();
                let leaf = norm_ident_str(&leaf_raw);
                if modules.iter().any(|m| m == leaf) {
                    return true;
                }
                let Some(parent) = prefix.last() else {
                    return false;
                };
                if parent == "anneal" && (HINT_VERBS.contains(&leaf) || leaf == "self") {
                    return true;
                }
                if modules.contains(parent) && (HINT_VERBS.contains(&leaf) || leaf == "self") {
                    return true;
                }
                cfg.matches_configured_leaf(prefix, leaf)
            }
            syn::UseTree::Rename(r) => {
                let orig_raw = r.ident.to_string();
                let orig = norm_ident_str(&orig_raw);
                if orig == "anneal" || modules.iter().any(|m| m == orig) {
                    return true;
                }
                let Some(parent) = prefix.last() else {
                    return false;
                };
                if parent == "anneal" && (HINT_VERBS.contains(&orig) || orig == "self") {
                    return true;
                }
                if modules.contains(parent) && (HINT_VERBS.contains(&orig) || orig == "self") {
                    return true;
                }
                cfg.matches_configured_leaf(prefix, orig)
            }
        }
    }
    fn scan_stream(
        stream: TokenStream,
        cfg: &HintCheckConfig,
        modules: &[String],
        out: &mut Vec<Diagnostic>,
    ) {
        use syn::spanned::Spanned;
        let tts: Vec<TokenTree> = stream.into_iter().collect();
        let mut i = 0;
        while i < tts.len() {
            if let TokenTree::Group(g) = &tts[i] {
                scan_stream(g.stream(), cfg, modules, out);
                i += 1;
                continue;
            }
            let TokenTree::Ident(id) = &tts[i] else {
                i += 1;
                continue;
            };
            if id == "use" {
                let prev_path_or_dot = i > 0
                    && matches!(
                        &tts[i - 1],
                        TokenTree::Punct(p) if p.as_char() == ':' || p.as_char() == '.'
                    );
                let is_rpit =
                    matches!(tts.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '<');
                if !prev_path_or_dot && !is_rpit {
                    if let Some(semi_rel) = tts[i..]
                        .iter()
                        .position(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ';'))
                    {
                        let stmt_stream: TokenStream =
                            tts[i..=i + semi_rel].iter().cloned().collect();
                        if let Ok(u) = syn::parse2::<syn::ItemUse>(stmt_stream) {
                            let mut prefix = Vec::new();
                            if check_tree(&mut prefix, &u.tree, cfg, modules) {
                                out.push(
                                    Diagnostic::new(
                                        "E_ANNEAL_UNSUPPORTED_IMPORT",
                                        u.use_token.span(),
                                        "importing or renaming Anneal hint macros or shim \
                                         modules is not supported",
                                    )
                                    .help(
                                        "invoke hints with their full path (`anneal::<verb>!` or \
                                         `crate::<shim>::<verb>!`)",
                                    ),
                                );
                            }
                            i += semi_rel + 1;
                            continue;
                        }
                    }
                }
            }
            i += 1;
        }
    }
    let modules = cfg.shim_module_names();
    scan_stream(stream, cfg, &modules, out);
}

/// Hardened verification pass checking:
/// 1. Crate-wide hint import / rename bans (`E_ANNEAL_UNSUPPORTED_IMPORT`), and
/// 2. Body-scoped unhandled hints (`E_ANNEAL_IGNORED_HINT`) and tail-position
///    hints (`E_ANNEAL_HINT_TAIL_POSITION`) within `captured_bodies`.
pub fn check_hints_in_source(
    stream: TokenStream,
    text: &str,
    captured_bodies: &[(u32, u32)],
    handled_call_sites: &[(u32, u32)],
    handled_inv_spans: &[(u32, u32)],
    cfg: &HintCheckConfig,
    check_body_coverage: bool,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    check_hint_imports(stream.clone(), cfg, &mut out);
    if !check_body_coverage {
        return out;
    }
    let map = SourceMap::new(text);
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let wrappers = collect_local_hint_wrappers(&tts, cfg, &map);
    let mut candidates = Vec::new();
    collect_hint_candidates(&tts, false, false, cfg, &wrappers, &map, &mut candidates);
    for inv in candidates {
        let inside = captured_bodies.iter().any(|&(b_lo, b_hi)| b_lo <= inv.lo && inv.hi <= b_hi);
        if !inside || inv.in_macro_rules {
            continue;
        }
        if inv.tail
            && matches!(
                inv.kind,
                HintCandidateKind::Facade | HintCandidateKind::Shim | HintCandidateKind::VerbNamed
            )
        {
            out.push(
                Diagnostic::new(
                    "E_ANNEAL_HINT_TAIL_POSITION",
                    inv.span,
                    "proof hint cannot stand in tail expression position without a trailing \
                     semicolon",
                )
                .help("append `;` after the hint invocation (or follow a brace hint with a statement)"),
            );
        }
        let is_handled = match inv.kind {
            HintCandidateKind::Wrapper => {
                handled_call_sites.iter().any(|&(h_lo, _h_hi)| inv.lo <= h_lo && h_lo < inv.hi)
            }
            HintCandidateKind::Facade | HintCandidateKind::Shim | HintCandidateKind::VerbNamed => {
                handled_call_sites
                    .iter()
                    .chain(handled_inv_spans.iter())
                    .any(|&(h_lo, _h_hi)| inv.lo <= h_lo && h_lo < inv.hi)
            }
        };
        if !is_handled {
            out.push(
                Diagnostic::new(
                    "E_ANNEAL_IGNORED_HINT",
                    inv.span,
                    "proof hint inside captured body was not bound to an active MIR anchor",
                )
                .help("ensure the hint is in reachable statement position and uses a recognized `anneal::` or configured `--hint-marker-path` macro"),
            );
        }
    }
    out
}

/// Strict allowlist validator for raw `lean: "..."` strings pasted into
/// `((<raw>) _l__anneal _cm__anneal _m__anneal)` in `Hints.lean`.
///
/// Rejects all quote/escape/metaprogramming characters (`"`, `'`, `«`, `»`,
/// `` ` ``, `!`, `$`, `#`, `@`, `\`, `;`, `?`), comments (`--`, `/-`, `-/`),
/// unbalanced delimiters (`()`, `[]`, `{}`, `⟨⟩`), `by` tactic blocks, `run_*`
/// commands, top-level Lean command/syntax keywords, and `sorry`/`admit`.
/// Because no quoting or escape character is admitted, delimiter balance and
/// keyword scanning cannot be desynchronized by char literals (`'"'`),
/// guillemet identifiers (`«"»`), or interpolated strings (`s!"{...}"`).
pub(crate) fn validate_raw_lean_expr(val: &str) -> Result<(), &'static str> {
    if val.trim().is_empty() {
        return Err("`lean: \"...\"` requires a non-empty single-line Lean expression");
    }
    const FORBIDDEN_KEYWORDS: &[&str] = &[
        "axiom",
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "opaque",
        "inductive",
        "structure",
        "class",
        "instance",
        "namespace",
        "section",
        "end",
        "import",
        "open",
        "set_option",
        "macro",
        "macro_rules",
        "elab",
        "elab_rules",
        "syntax",
        "declare_syntax_cat",
        "notation",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "initialize",
        "builtin_initialize",
        "local",
        "scoped",
        "unsafe",
        "partial",
        "private",
        "protected",
        "export",
        "variable",
        "universe",
        "noncomputable",
        "mutual",
        "deriving",
        "example",
        "init_quot",
        "attribute",
        "by",
        "where",
        "tactic",
        "command",
        "term_parser",
        "sorry",
        "sorryAx",
        "admit",
        "native_decide",
        "lcProof",
        "ofReduceBool",
        "ofReduceNat",
    ];
    let is_allowed_char = |c: char| -> bool {
        c.is_ascii_alphanumeric()
            || matches!(
                c,
                '_' | ' '
                    | '('
                    | ')'
                    | '['
                    | ']'
                    | '{'
                    | '}'
                    | '⟨'
                    | '⟩'
                    | '='
                    | '<'
                    | '>'
                    | '+'
                    | '-'
                    | '*'
                    | '/'
                    | '%'
                    | '.'
                    | ','
                    | ':'
                    | '|'
                    | '&'
                    | '^'
                    | '~'
                    | '→'
                    | '↔'
                    | '∧'
                    | '∨'
                    | '¬'
                    | '∀'
                    | '∃'
                    | '≤'
                    | '≥'
                    | '≠'
                    | 'ℕ'
                    | 'ℤ'
            )
    };
    if val.contains("--") || val.contains("/-") || val.contains("-/") {
        return Err("`lean: \"...\"` may not contain Lean comments (`--`, `/-`, `-/`)");
    }
    let mut stack: Vec<char> = Vec::new();
    let chars: Vec<char> = val.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if !is_allowed_char(c) {
            return Err(
                "`lean: \"...\"` contains a disallowed character (quotes, escapes, `#`, `@`, \
                 `!`, `$`, `;`, guillemets, and control/invisible characters are forbidden)",
            );
        }
        match c {
            '(' | '[' | '{' | '⟨' => stack.push(c),
            ')' if stack.pop() != Some('(') => {
                return Err("`lean: \"...\"` has unbalanced `)` delimiter");
            }
            ']' if stack.pop() != Some('[') => {
                return Err("`lean: \"...\"` has unbalanced `]` delimiter");
            }
            '}' if stack.pop() != Some('{') => {
                return Err("`lean: \"...\"` has unbalanced `}` delimiter");
            }
            '⟩' if stack.pop() != Some('⟨') => {
                return Err("`lean: \"...\"` has unbalanced `⟩` delimiter");
            }
            _ => {}
        }
        if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            if word.starts_with("run_") || FORBIDDEN_KEYWORDS.contains(&word.as_str()) {
                return Err(
                    "`lean: \"...\"` may not contain `by`, `run_*`, top-level Lean command \
                     keywords, or `sorry`/`admit`",
                );
            }
            continue;
        }
        i += 1;
    }
    if !stack.is_empty() {
        return Err("`lean: \"...\"` has unclosed delimiters");
    }
    Ok(())
}

fn parse_lean_kv(toks: &[Tok]) -> Result<Option<String>, Diagnostic> {
    match toks {
        [Tok::Ident(k, kspan), op, Tok::Lit(lit, lspan)]
            if norm_ident_str(k) == "lean" && op.is_op("=") =>
        {
            let _ = (kspan, lspan);
            Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                op.span(),
                "use `lean: \"...\"` (colon, not `=`)",
            ))
        }
        [Tok::Ident(k, _), op, Tok::Lit(lit, lspan)]
            if norm_ident_str(k) == "lean" && op.is_op(":") =>
        {
            match syn::Lit::new(lit.clone()) {
                syn::Lit::Str(s) => {
                    let val = s.value();
                    if let Err(msg) = validate_raw_lean_expr(&val) {
                        return Err(Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", *lspan, msg));
                    }
                    Ok(Some(val))
                }
                _ => Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    *lspan,
                    "`lean:` expects a string literal",
                )),
            }
        }
        _ => Ok(None),
    }
}

/// Parses `decreases: R` where `R ::= Expr | (Expr, Expr, ...)` (parenthesized
/// tuple ranks only; empty `()`, 1-tuples `(a,)`, and trailing-comma tuples
/// `(a, b,)` fail closed with `E_ANNEAL_SPEC_SYNTAX`).
fn parse_decreases_rank(stream: TokenStream, span: Span) -> Result<Vec<Expr>, Diagnostic> {
    let tts: Vec<TokenTree> = stream.clone().into_iter().collect();
    if tts.is_empty() {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            "`decreases:` expects a rank expression or parenthesized tuple of rank expressions",
        ));
    }
    if let [TokenTree::Group(g)] = tts.as_slice() {
        if g.delimiter() == Delimiter::Parenthesis {
            let inner = g.stream();
            if inner.is_empty() {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    g.span(),
                    "`decreases:` tuple cannot be empty",
                ));
            }
            let parts = split_commas_strict(inner);
            if parts.len() == 1 {
                return Ok(vec![parse_hint_expr(stream, span)?]);
            }
            if parts.iter().any(TokenStream::is_empty) {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    g.span(),
                    "malformed `decreases:` tuple: remove trailing or empty comma slots \
                     (use `decreases: a` for a single rank and `decreases: (a, b)` for tuples)",
                ));
            }
            let mut out = Vec::with_capacity(parts.len());
            for p in parts {
                out.push(parse_hint_expr(p, g.span())?);
            }
            return Ok(out);
        }
    }
    Ok(vec![parse_hint_expr(stream, span)?])
}

fn parse_decreases_kv(part: &TokenStream, span: Span) -> Result<Option<Vec<Expr>>, Diagnostic> {
    let tts: Vec<TokenTree> = part.clone().into_iter().collect();
    match tts.as_slice() {
        [TokenTree::Ident(k), TokenTree::Punct(p), ..]
            if norm_ident_str(&k.to_string()) == "decreases" && is_standalone_eq(&tts, 1) =>
        {
            Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                p.span(),
                "use `decreases: <expr>` (colon, not `=`)",
            ))
        }
        [TokenTree::Ident(k), TokenTree::Punct(p), rest @ ..]
            if norm_ident_str(&k.to_string()) == "decreases"
                && p.as_char() == ':'
                && !matches!(rest.first(), Some(TokenTree::Punct(q)) if q.as_char() == ':') =>
        {
            let rest_stream: TokenStream = rest.iter().cloned().collect();
            parse_decreases_rank(rest_stream, p.span().join(span).unwrap_or(p.span())).map(Some)
        }
        _ => Ok(None),
    }
}

/// Parses the inner argument stream of one hint invocation for `verb`.
pub fn parse_hint_body(
    verb: HintVerb,
    args: TokenStream,
    span: Span,
) -> Result<HintBody, Diagnostic> {
    parse_hint_body_inner(verb, args, span, &HintCheckConfig::default(), true)
}

fn parse_hint_body_with_cfg(
    verb: HintVerb,
    args: TokenStream,
    span: Span,
    cfg: &HintCheckConfig,
) -> Result<HintBody, Diagnostic> {
    parse_hint_body_inner(verb, args, span, cfg, true)
}

fn parse_hint_body_inner(
    verb: HintVerb,
    args: TokenStream,
    span: Span,
    cfg: &HintCheckConfig,
    allow_by: bool,
) -> Result<HintBody, Diagnostic> {
    match verb {
        HintVerb::LoopInvariant => {
            let parts = split_commas(args);
            if parts.is_empty() {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    span,
                    "`loop_invariant!` expects a predicate, `lean: \"...\"`, or `decreases: R`",
                ));
            }
            let mut pred: Option<Expr> = None;
            let mut lean: Option<String> = None;
            let mut decreases: Option<Vec<Expr>> = None;
            for part in parts {
                let toks = tokenize(part.clone());
                if let Some(l) = parse_lean_kv(&toks)? {
                    if lean.is_some() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_DUPLICATE_CLAUSE",
                            span,
                            "duplicate `lean:` argument in `loop_invariant!`",
                        ));
                    }
                    if pred.is_some() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_LOOP_INV_BOTH_RUST_AND_LEAN",
                            span,
                            "`loop_invariant!` cannot combine a Rust predicate with `lean: \"...\"`",
                        )
                        .help("provide either a Rust predicate or `lean: \"...\"` (optionally paired with `decreases: R`)"));
                    }
                    lean = Some(l);
                } else if let Some(ranks) = parse_decreases_kv(&part, span)? {
                    if decreases.is_some() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_DUPLICATE_DECREASES",
                            span,
                            "duplicate `decreases:` clause in `loop_invariant!`",
                        ));
                    }
                    decreases = Some(ranks);
                } else {
                    if lean.is_some() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_LOOP_INV_BOTH_RUST_AND_LEAN",
                            span,
                            "`loop_invariant!` cannot combine a Rust predicate with `lean: \"...\"`",
                        )
                        .help("provide either a Rust predicate or `lean: \"...\"` (optionally paired with `decreases: R`)"));
                    }
                    if pred.is_some() || decreases.is_some() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            span,
                            "unexpected extra argument to `loop_invariant!`; use `decreases: \
                             (e1, e2)` for tuple ranks",
                        ));
                    }
                    pred = Some(parse_hint_expr(part, span)?);
                }
            }
            Ok(HintBody::LoopInvariant { pred, lean, decreases })
        }
        HintVerb::ProofAssert => {
            let parts = split_commas(args);
            let Some((pred_stream, rest)) = parts.split_first() else {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    span,
                    "`proof_assert!` expects `(pred)`, `(pred, by { ... })`, or `(pred, \
                     lean: \"...\")`",
                ));
            };
            let pred = parse_hint_expr(pred_stream.clone(), span)?;
            let mut lean: Option<String> = None;
            let mut sub_hints: Vec<ParsedHint> = Vec::new();
            let mut has_by = false;
            for arg in rest {
                let toks = tokenize(arg.clone());
                if let Some(l) = parse_lean_kv(&toks)? {
                    if has_by {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_CONFLICTING_PROOF_METHOD",
                            span,
                            "`proof_assert!` cannot combine `by { ... }` with `lean: \"...\"`",
                        ));
                    }
                    if lean.is_some() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_DUPLICATE_CLAUSE",
                            span,
                            "duplicate `lean:` argument in `proof_assert!`",
                        ));
                    }
                    lean = Some(l);
                } else if let [Tok::Ident(k, kspan), Tok::Group(Delimiter::Brace, inner, _)] =
                    toks.as_slice()
                {
                    if norm_ident_str(k) != "by" {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_SPEC_SYNTAX",
                            *kspan,
                            "second argument to `proof_assert!` must be `by { ... }` or \
                             `lean: \"...\"`",
                        ));
                    }
                    if !allow_by {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_NESTED_PROOF_BY",
                            *kspan,
                            "nested `by { ... }` blocks inside `proof_assert!` are not supported",
                        )
                        .help("flatten sub-goals inside the outer `by { ... }` block or use `proof_assert!(Q, lean: \"...\")`"));
                    }
                    if lean.is_some() {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_CONFLICTING_PROOF_METHOD",
                            *kspan,
                            "`proof_assert!` cannot combine `by { ... }` with `lean: \"...\"`",
                        ));
                    }
                    if has_by {
                        return Err(Diagnostic::new(
                            "E_ANNEAL_DUPLICATE_CLAUSE",
                            *kspan,
                            "duplicate `by { ... }` block in `proof_assert!`",
                        ));
                    }
                    has_by = true;
                    sub_hints = parse_hints_in_tokens(inner.clone(), cfg)?;
                } else {
                    return Err(Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        span,
                        "second argument to `proof_assert!` must be `by { ... }` or \
                         `lean: \"...\"`",
                    ));
                }
            }
            Ok(HintBody::ProofAssert { pred, lean, sub_hints })
        }
        HintVerb::Snapshot => {
            let tts: Vec<TokenTree> = args.into_iter().collect();
            let [TokenTree::Ident(name_id), TokenTree::Punct(eq), rest @ ..] = tts.as_slice()
            else {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    span,
                    "`snapshot!` expects `name = expr`",
                ));
            };
            if eq.as_char() != '=' || rest.is_empty() {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    span,
                    "`snapshot!` expects `name = expr`",
                ));
            }
            let name = name_id.to_string();
            validate_snapshot_binder_name(&name, name_id.span())?;
            let rest_stream: TokenStream = rest.iter().cloned().collect();
            let expr = parse_hint_expr(rest_stream, span)?;
            Ok(HintBody::Snapshot { name, name_span: name_id.span(), expr })
        }
    }
}

fn validate_snapshot_binder_name(name: &str, span: Span) -> Result<(), Diagnostic> {
    if name.starts_with("r#") {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            format!("invalid `snapshot!` binder name `{name}`: raw identifiers are not supported"),
        )
        .help("use a plain ASCII identifier matching `[A-Za-z_][A-Za-z0-9_]*`"));
    }
    let valid_ascii = !name.is_empty()
        && name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !valid_ascii {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            span,
            format!("invalid `snapshot!` binder name `{name}`: must be an ASCII identifier"),
        )
        .help("use an ASCII identifier matching `[A-Za-z_][A-Za-z0-9_]*`"));
    }
    let reserved_kw = matches!(
        name,
        "_" | "true"
            | "false"
            | "if"
            | "else"
            | "match"
            | "let"
            | "in"
            | "fun"
            | "forall"
            | "exists"
            | "old"
            | "math"
            | "by"
            | "where"
            | "do"
            | "return"
            | "self"
            | "Self"
            | "result"
            | "as"
            | "mut"
            | "ref"
            | "fn"
            | "pub"
            | "use"
            | "mod"
            | "struct"
            | "enum"
            | "trait"
            | "impl"
            | "type"
            | "const"
            | "static"
            | "loop"
            | "while"
            | "for"
            | "break"
            | "continue"
    );
    if reserved_kw || crate::check::reserved_param_name(name) || name.starts_with("no_overflow_") {
        return Err(Diagnostic::new(
            "E_ANNEAL_RESERVED_PARAM_NAME",
            span,
            format!(
                "`{name}` cannot name a `snapshot!` binder: it is a keyword, intrinsic, or \
                 reserved by the generated Lean"
            ),
        )
        .help("choose a different identifier for the snapshot binder"));
    }
    Ok(())
}

fn parse_hints_in_tokens(
    stream: TokenStream,
    cfg: &HintCheckConfig,
) -> Result<Vec<ParsedHint>, Diagnostic> {
    let mut out = Vec::new();
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    let mut i = 0;
    while i < tts.len() {
        if tt_is_punct(Some(&tts[i]), ';') {
            i += 1;
            continue;
        }
        if let TokenTree::Group(g) = &tts[i] {
            return Err(Diagnostic::new(
                "E_ANNEAL_INVALID_PROOF_BY_STMT",
                g.span(),
                "unexpected block or group inside `proof_assert!(..., by { ... })`; expected \
                 `proof_assert!(...);` or `snapshot!(...);`",
            ));
        }
        let start = i;
        if tt_is_punct(Some(&tts[i]), ':') && tt_is_punct(tts.get(i + 1), ':') {
            i += 2;
        }
        let mut segs = Vec::new();
        loop {
            let Some(TokenTree::Ident(id)) = tts.get(i) else {
                let err_span = tts.get(i).map_or_else(|| tts[start].span(), |t| t.span());
                return Err(Diagnostic::new(
                    "E_ANNEAL_INVALID_PROOF_BY_STMT",
                    err_span,
                    "only `proof_assert!(...);` and `snapshot!(...);` statements are allowed \
                     inside `by { ... }`",
                ));
            };
            segs.push(norm_ident_str(&id.to_string()).to_owned());
            i += 1;
            if tt_is_punct(tts.get(i), ':') && tt_is_punct(tts.get(i + 1), ':') {
                i += 2;
            } else {
                break;
            }
        }
        if !(tt_is_punct(tts.get(i), '!') && matches!(tts.get(i + 1), Some(TokenTree::Group(_)))) {
            let err_span = tts.get(i).map_or_else(|| tts[start].span(), |t| t.span());
            return Err(Diagnostic::new(
                "E_ANNEAL_INVALID_PROOF_BY_STMT",
                err_span,
                "only `proof_assert!(...);` and `snapshot!(...);` statements are allowed inside \
                 `by { ... }`",
            ));
        }
        let Some(TokenTree::Group(g)) = tts.get(i + 1) else { unreachable!() };
        let last = segs.last().map(String::as_str).unwrap_or("");
        if last == "assume" {
            return Err(Diagnostic::new(
                "E_ANNEAL_FORBIDDEN_ASSUME_HINT",
                tts[start].span(),
                "`anneal::assume!` is forbidden",
            ));
        }
        if RETIRED_HINT_VERBS.contains(&last) {
            return Err(Diagnostic::new(
                "E_ANNEAL_RETIRED_HINT_MACRO",
                tts[start].span(),
                format!("`{last}!` has been retired"),
            )
            .help(retired_hint_help(last)));
        }
        let resolved_verb = cfg
            .resolve_segs(&segs)
            .map(|(v, _)| v)
            .or_else(|| (segs.len() == 1).then(|| HintVerb::parse_str(last)).flatten());
        let Some(verb) = resolved_verb else {
            let code = if segs.first().map(String::as_str) == Some("anneal") {
                "E_ANNEAL_UNKNOWN_HINT_MACRO"
            } else {
                "E_ANNEAL_INVALID_PROOF_BY_STMT"
            };
            return Err(Diagnostic::new(
                code,
                tts[start].span(),
                format!(
                    "unsupported macro `{}` inside `proof_assert!(..., by {{ ... }})`",
                    segs.join("::")
                ),
            ));
        };
        if verb == HintVerb::LoopInvariant {
            return Err(Diagnostic::new(
                "E_ANNEAL_INVARIANT_OUTSIDE_LOOP",
                tts[start].span(),
                "`loop_invariant!` is not allowed inside `proof_assert!(..., by { ... })`",
            ));
        }
        let body = parse_hint_body_inner(verb, g.stream(), g.span(), cfg, false)?;
        let sp = tts[start].span().join(g.span()).unwrap_or(tts[start].span());
        out.push(ParsedHint { verb, body, span: sp });
        i += 2;
        if matches!(tts.get(i), Some(TokenTree::Punct(p)) if p.as_char() == ';') {
            i += 1;
        } else {
            return Err(Diagnostic::new(
                "E_ANNEAL_HINT_TAIL_POSITION",
                sp,
                "sub-hints inside `proof_assert!(..., by { ... })` must be terminated by `;`",
            )
            .help("add a trailing `;` after the hint macro invocation"));
        }
    }
    Ok(out)
}

/// Parses a standalone source slice corresponding to one captured hint
/// invocation (`call_site.lo..call_site.hi` in a [`Source`], or an expanded
/// macro hint token stream).
pub fn parse_hint_invocation_slice(
    slice: &str,
    expected_verb: HintVerb,
) -> Result<ParsedHint, Diagnostic> {
    parse_hint_invocation_slice_with_cfg(slice, expected_verb, &HintCheckConfig::default())
}

/// Variant of [`parse_hint_invocation_slice`] carrying `--hint-marker-path` and
/// `--hint-marker-verb` configuration.
pub fn parse_hint_invocation_slice_with_cfg(
    slice: &str,
    expected_verb: HintVerb,
    cfg: &HintCheckConfig,
) -> Result<ParsedHint, Diagnostic> {
    let stream: TokenStream = slice.parse().map_err(|e: proc_macro2::LexError| {
        Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            Span::call_site(),
            format!("cannot lex hint invocation: {e}"),
        )
    })?;
    let tts: Vec<TokenTree> = stream.into_iter().collect();
    // Expect `<path>::<verb> ! <Group>` (trailing `;` optional).
    let trimmed = match tts.last() {
        Some(TokenTree::Punct(p)) if p.as_char() == ';' => &tts[..tts.len() - 1],
        _ => &tts[..],
    };
    let bang_pos = trimmed
        .iter()
        .position(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == '!'))
        .ok_or_else(|| {
            Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                Span::call_site(),
                "expected macro invocation `<path>!(...)` at hint site",
            )
        })?;
    let head = &trimmed[..bang_pos];
    let mut k = 0;
    if head.len() >= 2 && tt_is_punct(Some(&head[0]), ':') && tt_is_punct(Some(&head[1]), ':') {
        k = 2;
    }
    if head.len() <= k || (head.len() - k) % 3 != 1 {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            trimmed.first().map_or_else(Span::call_site, |t| t.span()),
            "expected valid macro path before `!` in hint invocation",
        ));
    }
    let mut head_segs = Vec::new();
    let mut idx = k;
    while idx < head.len() {
        let TokenTree::Ident(id) = &head[idx] else {
            return Err(Diagnostic::new(
                "E_ANNEAL_SPEC_SYNTAX",
                head[idx].span(),
                "expected identifier in hint macro path",
            ));
        };
        head_segs.push(norm_ident_str(&id.to_string()).to_owned());
        if idx + 1 < head.len() {
            if !(tt_is_punct(Some(&head[idx + 1]), ':') && tt_is_punct(Some(&head[idx + 2]), ':')) {
                return Err(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    head[idx + 1].span(),
                    "expected `::` separator in hint macro path",
                ));
            }
            idx += 3;
        } else {
            break;
        }
    }
    let last = head_segs.last().map(String::as_str).unwrap_or("");
    if last == "assume" {
        return Err(Diagnostic::new(
            "E_ANNEAL_FORBIDDEN_ASSUME_HINT",
            head[k].span(),
            "`anneal::assume!` is forbidden",
        ));
    }
    if RETIRED_HINT_VERBS.contains(&last) {
        return Err(Diagnostic::new(
            "E_ANNEAL_RETIRED_HINT_MACRO",
            head[k].span(),
            format!("`{last}!` has been retired"),
        )
        .help(retired_hint_help(last)));
    }
    let actual_verb = cfg
        .resolve_segs(&head_segs)
        .map(|(v, _)| v)
        .or_else(|| (head_segs.len() == 1).then(|| HintVerb::parse_str(last)).flatten())
        .ok_or_else(|| {
            Diagnostic::new(
                "E_ANNEAL_UNKNOWN_HINT_MACRO",
                head[k].span(),
                format!("unknown hint macro `{}`", head_segs.join("::")),
            )
        })?;
    if actual_verb != expected_verb {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            head[k].span(),
            format!(
                "hint macro `{}` resolved to `{}`, expected `{}`",
                head_segs.join("::"),
                actual_verb.as_str(),
                expected_verb.as_str()
            ),
        ));
    }
    let Some(TokenTree::Group(g)) = trimmed.get(bang_pos + 1) else {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            Span::call_site(),
            "expected macro delimiter group after `!`",
        ));
    };
    if bang_pos + 2 != trimmed.len() {
        return Err(Diagnostic::new(
            "E_ANNEAL_SPEC_SYNTAX",
            trimmed[bang_pos + 2].span(),
            "unexpected tokens after hint macro invocation",
        ));
    }
    let body = parse_hint_body_with_cfg(expected_verb, g.stream(), g.span(), cfg)?;
    Ok(ParsedHint { verb: expected_verb, body, span: g.span() })
}

#[cfg(test)]
mod unstable_feature_tests {
    use super::*;

    #[test]
    fn unstable_slug_is_reserved() {
        assert!(!is_claim_ident("Unstable"));
        assert!(!is_claim_ident("unstable"));
        assert!(is_claim_ident("MyCrate"));
    }

    #[test]
    fn retired_anneal_feature_attr_fails_closed() {
        let src = r#"
            #[cfg_attr(anneal, anneal::feature(mir_alloc))]
            #[cfg_attr(anneal, anneal::spec(ensures(|r| r == 0)))]
            pub fn zero() -> u32 { 0 }
        "#;
        let file: syn::File = syn::parse_str(src).unwrap();
        let mut out = Collected::default();
        let err = collect_items(&file.items, &[], &mut out).unwrap_err();
        assert_eq!(err.code, "E_ANNEAL_RETIRED_ATTRIBUTE");
        assert!(err.message.contains("feature"), "{}", err.message);
    }
}
