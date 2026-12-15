// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deterministic `/// # Safety` Markdown generation and strict byte-identical
//! checking for inline functions with safety precondition clauses
//! (`safety_requires`, or `requires` on `unsafe fn`).
//!
//! Rather than reimplementing a full CommonMark/HTML5 parser, this checker uses
//! a deliberately small, fail-closed model:
//! - The canonical `/// # Safety` block must appear as an exact, contiguous run
//!   of outer `///` line doc comments matching `render_safety_doc_comment`
//!   byte-for-byte, terminated only by end-of-docs or a subsequent plain
//!   `/// # <Title>` ATX level-1 heading.
//! - Any opaque/non-literal `#[doc = ...]` or `#[cfg_attr(..., doc = ...)]`,
//!   any unclosed code fence or raw HTML tag/comment before the canonical
//!   block, or any other Safety-titled heading (across ATX H1-H6, Setext
//!   H1-H2, containers, block doc comments, `#[doc = "..."]`, or raw HTML
//!   `<h1>`-`<h6>`) fails closed.
//! - `external_spec!` declarations are skipped because rustdoc never renders
//!   doc comments written inside `external_spec!`.

use proc_macro2::Span;

use crate::{
    ast::{Arm, Clause, DocItem, Expr, ExprKind, Pat, PatKind, SpecFn, StructTable, UnOp},
    diag::{Diagnostic, SourceMap},
    LowerError, Source,
};

/// Enforcement level for `/// # Safety` doc-comment byte-identity checks on
/// inline functions with safety precondition clauses.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SafetyDocsPolicy {
    /// Fail closed (default): missing or drifted `/// # Safety` doc comments
    /// fail lowering with an error.
    #[default]
    Error,
    /// Emit warnings without failing lowering.
    Warn,
    /// Skip `/// # Safety` doc-comment enforcement (explicit opt-out).
    Allow,
}

impl SafetyDocsPolicy {
    /// Parses a CLI policy string (`"error"`, `"warn"`, or `"allow"`).
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "error" => Some(Self::Error),
            "warn" => Some(Self::Warn),
            "allow" => Some(Self::Allow),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warn => "warn",
            Self::Allow => "allow",
        }
    }
}

/// Formats a parsed specification expression deterministically into canonical
/// single-line Rust syntax.
pub fn format_expr(expr: &Expr) -> String {
    let empty = StructTable::empty();
    format_expr_with(expr, &empty)
}

pub(crate) fn format_expr_with(expr: &Expr, structs: &StructTable) -> String {
    match &expr.kind {
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Int(n, suffix) => match suffix {
            Some(ty) => format!("{n}{}", ty.rust_name()),
            None => n.to_string(),
        },
        ExprKind::IntConst(ty, c) => format!("{}::{}", ty.rust_name(), c.rust_name()),
        ExprKind::Unit => "()".to_string(),
        ExprKind::Ident(name) => name.clone(),
        ExprKind::Unary(op, inner) => {
            let prefix = match op {
                UnOp::Not => "!",
                UnOp::Neg => "-",
            };
            format!("{prefix}{}", format_expr_with(inner, structs))
        }
        ExprKind::Binary(op, lhs, rhs) => {
            format!(
                "{} {} {}",
                format_expr_with(lhs, structs),
                op.rust(),
                format_expr_with(rhs, structs)
            )
        }
        ExprKind::Cast(inner, ty) => {
            format!("{} as {}", format_expr_with(inner, structs), ty.rust_name())
        }
        ExprKind::Call(name, args) => {
            let rendered: Vec<String> = args.iter().map(|a| format_expr_with(a, structs)).collect();
            format!("{name}({})", rendered.join(", "))
        }
        ExprKind::Method(name, recv, args) => {
            let rendered: Vec<String> = args.iter().map(|a| format_expr_with(a, structs)).collect();
            format!("{}.{name}({})", format_expr_with(recv, structs), rendered.join(", "))
        }
        ExprKind::Math(inner) => format!("math({})", format_expr_with(inner, structs)),
        ExprKind::Old(inner) => format!("old({})", format_expr_with(inner, structs)),
        ExprKind::Field(base, field) => format!("{}.{field}", format_expr_with(base, structs)),
        ExprKind::Deref(inner) => format!("*{}", format_expr_with(inner, structs)),
        ExprKind::Index(base, idx) => {
            format!("{}[{}]", format_expr_with(base, structs), format_expr_with(idx, structs))
        }
        ExprKind::Model(inner) => format!("{}@", format_expr_with(inner, structs)),
        ExprKind::Paren(inner) => format!("({})", format_expr_with(inner, structs)),
        ExprKind::If(cond, then_e, else_e) => {
            if matches!(else_e.kind, ExprKind::If(..)) {
                format!(
                    "if {} {} else {}",
                    format_expr_with(cond, structs),
                    format_block_branch_with(then_e, structs),
                    format_expr_with(else_e, structs)
                )
            } else {
                format!(
                    "if {} {} else {}",
                    format_expr_with(cond, structs),
                    format_block_branch_with(then_e, structs),
                    format_block_branch_with(else_e, structs)
                )
            }
        }
        ExprKind::Let(..) => {
            let mut stmts = Vec::new();
            let mut cur = expr;
            while let ExprKind::Let(binding, body) = &cur.kind {
                let ty_part = binding
                    .ty
                    .map_or_else(String::new, |t| format!(": {}", t.describe_with(structs)));
                stmts.push(format!(
                    "let {}{ty_part} = {};",
                    binding.name,
                    format_expr_with(&binding.init, structs)
                ));
                cur = body;
            }
            format!("{{ {} {} }}", stmts.join(" "), format_expr_with(cur, structs))
        }
        ExprKind::Match(scrutinee, arms) => {
            let rendered: Vec<String> = arms.iter().map(|a| format_arm_with(a, structs)).collect();
            format!("match {} {{ {} }}", format_expr_with(scrutinee, structs), rendered.join(", "))
        }
        ExprKind::Matches(scrutinee, arms) => {
            if let Some(arm) = arms.first() {
                let pat = format_arm_pattern(arm);
                let guard = arm
                    .guard
                    .as_ref()
                    .map_or_else(String::new, |g| format!(" if {}", format_expr_with(g, structs)));
                format!("matches!({}, {pat}{guard})", format_expr_with(scrutinee, structs))
            } else {
                format!("matches!({}, _)", format_expr_with(scrutinee, structs))
            }
        }
    }
}

fn format_block_branch_with(expr: &Expr, structs: &StructTable) -> String {
    if matches!(expr.kind, ExprKind::Let(..)) {
        format_expr_with(expr, structs)
    } else {
        format!("{{ {} }}", format_expr_with(expr, structs))
    }
}

fn format_pat(pat: &Pat) -> String {
    match &pat.kind {
        PatKind::Wild => "_".to_string(),
        PatKind::Bind(name) => name.clone(),
        PatKind::Bool(b) => b.to_string(),
        PatKind::Int { neg, mag, suffix } => {
            let sign = if *neg { "-" } else { "" };
            match suffix {
                Some(ty) => format!("{sign}{mag}{}", ty.rust_name()),
                None => format!("{sign}{mag}"),
            }
        }
        PatKind::IntConst(ty, c) => format!("{}::{}", ty.rust_name(), c.rust_name()),
        PatKind::Range(lo, hi) => format!("{}..={}", format_pat(lo), format_pat(hi)),
    }
}

fn format_arm_pattern(arm: &Arm) -> String {
    let pats: Vec<String> = arm.pats.iter().map(format_pat).collect();
    let joined = pats.join(" | ");
    match &arm.at {
        Some((name, _)) if arm.pats.len() > 1 => format!("{name} @ ({joined})"),
        Some((name, _)) => format!("{name} @ {joined}"),
        None => joined,
    }
}

fn format_arm_with(arm: &Arm, structs: &StructTable) -> String {
    let pat = format_arm_pattern(arm);
    let guard = arm
        .guard
        .as_ref()
        .map_or_else(String::new, |g| format!(" if {}", format_expr_with(g, structs)));
    format!("{pat}{guard} => {}", format_expr_with(&arm.body, structs))
}

/// Extracts and canonically formats every caller safety obligation clause on
/// `f` in deterministic order: all `safety_requires(...)` clauses followed, on
/// `unsafe fn`, by all `requires(...)` clauses (matching `check::lower_fn`'s
/// `safetyPre` construction).
pub fn safety_requires_clauses(f: &SpecFn) -> Vec<String> {
    let empty = StructTable::empty();
    safety_requires_clauses_with(f, &empty)
}

pub(crate) fn safety_requires_clauses_with(f: &SpecFn, structs: &StructTable) -> Vec<String> {
    let mut clauses: Vec<String> = f
        .clauses
        .iter()
        .filter_map(|c| match &c.clause {
            Clause::SafetyRequires(e) => Some(format_expr_with(e, structs)),
            _ => None,
        })
        .collect();
    if f.is_unsafe {
        clauses.extend(f.clauses.iter().filter_map(|c| match &c.clause {
            Clause::Requires(e) => Some(format_expr_with(e, structs)),
            _ => None,
        }));
    }
    clauses
}

/// Formats `clause` as a Markdown inline code span, using a backtick fence
/// strictly longer than any backtick run inside `clause`.
fn inline_code(clause: &str) -> String {
    let mut best = 0usize;
    let mut cur = 0usize;
    for b in clause.bytes() {
        if b == b'`' {
            cur += 1;
            best = best.max(cur);
        } else {
            cur = 0;
        }
    }
    let fence = "`".repeat(best + 1);
    if clause.starts_with('`') || clause.ends_with('`') {
        format!("{fence} {clause} {fence}")
    } else {
        format!("{fence}{clause}{fence}")
    }
}

/// Generates the canonical `/// # Safety` Markdown doc-comment block for a
/// function's structured safety precondition clauses.
///
/// Returns `None` when `clauses` is empty.
pub fn render_safety_doc_comment(clauses: &[String]) -> Option<String> {
    if clauses.is_empty() {
        return None;
    }
    let mut lines = vec![
        "/// # Safety".to_string(),
        "///".to_string(),
        "/// The caller must guarantee:".to_string(),
        "///".to_string(),
    ];
    for clause in clauses {
        lines.push(format!("/// - {}", inline_code(clause)));
    }
    Some(lines.join("\n"))
}

/// Outcome of checking one function's `/// # Safety` doc comment against the
/// canonical generated block.
pub enum CheckOutcome {
    Pass,
    Warn(LowerError),
    Error(LowerError),
}

/// Checks every inline function in `fns` against `policy` and returns
/// `(warnings, errors)`.
pub fn check_all(
    fns: &[SpecFn],
    sources: &[Source],
    policy: SafetyDocsPolicy,
) -> (Vec<LowerError>, Vec<LowerError>) {
    let empty = StructTable::empty();
    check_iter_with(fns.iter(), sources, policy, &empty)
}

pub(crate) fn check_all_with(
    fns: &[SpecFn],
    sources: &[Source],
    policy: SafetyDocsPolicy,
    structs: &StructTable,
) -> (Vec<LowerError>, Vec<LowerError>) {
    check_iter_with(fns.iter(), sources, policy, structs)
}

/// Checks every inline function yielded by `fns` against `policy` and returns
/// `(warnings, errors)`.
pub(crate) fn check_iter_with<'a>(
    fns: impl IntoIterator<Item = &'a SpecFn>,
    sources: &[Source],
    policy: SafetyDocsPolicy,
    structs: &StructTable,
) -> (Vec<LowerError>, Vec<LowerError>) {
    if policy == SafetyDocsPolicy::Allow {
        return (Vec::new(), Vec::new());
    }
    let mut warnings = Vec::new();
    let mut errors = Vec::new();
    for f in fns {
        match check_fn_with(f, &sources[f.file], policy, structs) {
            CheckOutcome::Pass => {}
            CheckOutcome::Warn(w) => warnings.push(w),
            CheckOutcome::Error(e) => errors.push(e),
        }
    }
    (warnings, errors)
}

/// Checks a single function's `/// # Safety` doc comment against the canonical
/// block generated from its safety precondition clauses.
///
/// `external_spec!` declarations are skipped because rustdoc never renders doc
/// comments written inside `external_spec!`.
pub fn check_fn(f: &SpecFn, src: &Source, policy: SafetyDocsPolicy) -> CheckOutcome {
    let empty = StructTable::empty();
    check_fn_with(f, src, policy, &empty)
}

fn check_fn_with(
    f: &SpecFn,
    src: &Source,
    policy: SafetyDocsPolicy,
    structs: &StructTable,
) -> CheckOutcome {
    if policy == SafetyDocsPolicy::Allow || f.external || !f.is_unsafe {
        return CheckOutcome::Pass;
    }
    let clauses = safety_requires_clauses_with(f, structs);
    let Some(expected) = render_safety_doc_comment(&clauses) else {
        return CheckOutcome::Pass;
    };
    let (missing_code, mismatch_code) = match policy {
        SafetyDocsPolicy::Error => ("E_ANNEAL_SAFETY_DOC_MISSING", "E_ANNEAL_SAFETY_DOC_MISMATCH"),
        SafetyDocsPolicy::Warn => ("W_ANNEAL_SAFETY_DOC_MISSING", "W_ANNEAL_SAFETY_DOC_MISMATCH"),
        SafetyDocsPolicy::Allow => return CheckOutcome::Pass,
    };

    let finish = |diag: Diagnostic| {
        let err = LowerError { file: f.file, diag };
        match policy {
            SafetyDocsPolicy::Error => CheckOutcome::Error(err),
            SafetyDocsPolicy::Warn => CheckOutcome::Warn(err),
            SafetyDocsPolicy::Allow => CheckOutcome::Pass,
        }
    };

    if let Some(opaque_span) = f.doc_items.iter().find_map(|item| match item {
        DocItem::OpaqueDoc { span } => Some(*span),
        _ => None,
    }) {
        let help = format!(
            "replace non-literal `#[doc = ...]` or `#[cfg_attr(..., doc = ...)]` with an \
             explicit literal `/// # Safety` doc comment (or pass `--safety-docs=warn` / \
             `--safety-docs=allow`):\nexpected:\n{}",
            indent_block(&expected, "  ")
        );
        return finish(
            Diagnostic::new(
                mismatch_code,
                opaque_span,
                format!(
                    "`{}` has a non-literal or conditional doc attribute whose expanded text \
                     cannot be verified byte-identically against generated safety documentation",
                    f.path
                ),
            )
            .help(help),
        );
    }

    match inspect_doc_items(&f.doc_items, src, &expected) {
        DocCheck::Ok => CheckOutcome::Pass,
        DocCheck::Missing => finish(
            Diagnostic::new(
                missing_code,
                f.sig_span,
                format!(
                    "`{}` has safety precondition clause(s) but is missing a `/// # Safety` doc \
                     comment",
                    f.path
                ),
            )
            .help(format!(
                "add the exact canonical `/// # Safety` doc comment (or pass \
                 `--safety-docs=warn` / `--safety-docs=allow`):\nexpected:\n{}",
                indent_block(&expected, "  ")
            )),
        ),
        DocCheck::Mismatch { span, reason, actual } => {
            let mut help = format!(
                "update `/// # Safety` to match the generated block byte-for-byte (or pass \
                 `--safety-docs=warn` / `--safety-docs=allow`):\nexpected:\n{}",
                indent_block(&expected, "  ")
            );
            if let Some(act) = actual {
                help.push_str(&format!("\nactual:\n{}", indent_block(&act, "  ")));
            }
            finish(
                Diagnostic::new(
                    mismatch_code,
                    span,
                    format!("`{}` `/// # Safety` doc comment {reason}", f.path),
                )
                .help(help),
            )
        }
    }
}

enum DocCheck {
    Ok,
    Missing,
    Mismatch { span: Span, reason: String, actual: Option<String> },
}

#[derive(Clone, Copy)]
enum DocKind {
    TripleSlash,
    BlockComment,
    DocAttr,
}

struct DocLine {
    /// Logical Markdown content of this doc line (after stripping `///`, or
    /// one line from `/** ... */` / `#[doc = "..."]`).
    content: String,
    /// `content` after stripping rustdoc's common leading space indentation
    /// across all non-blank doc lines on the item.
    md_content: String,
    /// Verbatim source text for `///` lines (excluding trailing `\r`/`\n`), or
    /// formatted representation for block/attr docs.
    raw: String,
    kind: DocKind,
    span: Span,
    /// True when a non-doc attribute (e.g. `#[inline]`) appeared immediately
    /// before this doc item.
    preceded_by_non_doc_attr: bool,
}

fn slice_source_span(src: &str, map: &SourceMap, span: Span) -> Option<String> {
    let s = map.span(span);
    if s.start_byte < s.end_byte && s.end_byte <= src.len() {
        src.get(s.start_byte..s.end_byte).map(str::to_string)
    } else {
        None
    }
}

fn split_lines(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let b = s.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < b.len() {
        if b[i] == b'\r' {
            out.push(&s[start..i]);
            i += if b.get(i + 1) == Some(&b'\n') { 2 } else { 1 };
            start = i;
        } else if b[i] == b'\n' {
            out.push(&s[start..i]);
            i += 1;
            start = i;
        } else {
            i += 1;
        }
    }
    out.push(&s[start..]);
    out
}

fn strip_block_star(line: &str) -> &str {
    let trimmed = line.trim_start_matches([' ', '\t']);
    if let Some(after) = trimmed.strip_prefix('*') {
        after.strip_prefix([' ', '\t']).unwrap_or(after)
    } else {
        line
    }
}

fn flatten_doc_items(doc_items: &[DocItem], src: &Source) -> Vec<DocLine> {
    let map = SourceMap::new(&src.text);
    let mut out = Vec::new();
    let mut pending_non_doc_attr = false;
    for item in doc_items {
        match item {
            DocItem::NonDoc => {
                pending_non_doc_attr = true;
            }
            DocItem::OpaqueDoc { .. } => {}
            DocItem::Doc { value, span } => {
                let raw_attr = slice_source_span(&src.text, &map, *span)
                    .unwrap_or_else(|| format!("#[doc = {value:?}]"));
                let raw_trimmed = raw_attr.trim_end_matches(['\r', '\n']);
                let is_triple_slash =
                    raw_trimmed.starts_with("///") && !raw_trimmed.starts_with("////");
                if is_triple_slash {
                    out.push(DocLine {
                        content: value.clone(),
                        md_content: String::new(),
                        raw: raw_trimmed.to_string(),
                        kind: DocKind::TripleSlash,
                        span: *span,
                        preceded_by_non_doc_attr: pending_non_doc_attr,
                    });
                } else {
                    let is_block = raw_trimmed.starts_with("/**") || raw_trimmed.starts_with("/*!");
                    let kind = if is_block { DocKind::BlockComment } else { DocKind::DocAttr };
                    for (idx, line) in split_lines(value).into_iter().enumerate() {
                        let content =
                            if is_block { strip_block_star(line).to_string() } else { line.into() };
                        out.push(DocLine {
                            content,
                            md_content: String::new(),
                            raw: raw_trimmed.to_string(),
                            kind,
                            span: *span,
                            preceded_by_non_doc_attr: idx == 0 && pending_non_doc_attr,
                        });
                    }
                }
                pending_non_doc_attr = false;
            }
        }
    }
    // Strip rustdoc's common leading space indentation across all non-blank
    // lines into `md_content` so 4-space-raw / 3-space-effective CommonMark
    // blocks are analyzed with the exact indentation rustdoc sees.
    let common_indent = out
        .iter()
        .filter(|l| !l.content.trim().is_empty())
        .map(|l| l.content.bytes().take_while(|&b| b == b' ').count())
        .min()
        .unwrap_or(0);
    for line in &mut out {
        let stripped = if line.content.bytes().take(common_indent).all(|b| b == b' ')
            && line.content.len() >= common_indent
        {
            &line.content[common_indent..]
        } else {
            line.content.as_str()
        };
        line.md_content = stripped.to_string();
    }
    out
}

fn parse_fence_open(line: &str) -> Option<(u8, usize)> {
    let trimmed = line.trim_start_matches(' ');
    let indent = line.len() - trimmed.len();
    if indent > 3 {
        return None;
    }
    let ch = *trimmed.as_bytes().first()?;
    if ch != b'`' && ch != b'~' {
        return None;
    }
    let len = trimmed.bytes().take_while(|&b| b == ch).count();
    if len < 3 {
        return None;
    }
    let info = &trimmed[len..];
    if ch == b'`' && info.bytes().any(|b| b == b'`') {
        return None;
    }
    Some((ch, len))
}

fn has_ambiguous_indented_fence(line: &str) -> bool {
    let trimmed = line.trim_start_matches([' ', '\t']);
    let ws = &line[..line.len() - trimmed.len()];
    let ambiguous_indent = ws.contains('\t') || ws.len() >= 2;
    if !ambiguous_indent {
        return false;
    }
    let Some(&ch) = trimmed.as_bytes().first() else {
        return false;
    };
    if ch != b'`' && ch != b'~' {
        return false;
    }
    let len = trimmed.bytes().take_while(|&b| b == ch).count();
    len >= 3 && (ch != b'`' || !trimmed[len..].bytes().any(|b| b == b'`'))
}

fn is_fence_close(line: &str, ch: u8, min_len: usize) -> bool {
    let trimmed = line.trim_start_matches(' ');
    let indent = line.len() - trimmed.len();
    if indent > 3 {
        return false;
    }
    let len = trimmed.bytes().take_while(|&b| b == ch).count();
    len >= min_len && trimmed[len..].trim_matches([' ', '\t', '\r']).is_empty()
}

/// Returns `true` if `line` contains an unescaped backtick run that is not
/// closed by an equal-length backtick run on the same line.
fn has_unclosed_backtick_run(line: &str) -> bool {
    let b = line.as_bytes();
    let mut i = 0usize;
    while i < b.len() {
        if b[i] == b'\\' && i + 1 < b.len() {
            i += 2;
            continue;
        }
        if b[i] == b'`' {
            let ticks = b[i..].iter().take_while(|&&c| c == b'`').count();
            i += ticks;
            let mut closed = false;
            while i < b.len() {
                if b[i] == b'`' {
                    let close_ticks = b[i..].iter().take_while(|&&c| c == b'`').count();
                    i += close_ticks;
                    if close_ticks == ticks {
                        closed = true;
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            if !closed {
                return true;
            }
            continue;
        }
        i += 1;
    }
    false
}

/// Returns `true` if `line` (outside inline backtick code spans and simple
/// `<scheme://...>` / `<user@host>` autolinks) contains a raw HTML tag,
/// comment, or declaration (`<tag`, `</tag`, `<!--`, `<!`, `<?`).
fn contains_raw_html_outside_code_spans(line: &str) -> bool {
    contains_raw_html_impl(line, true)
}

/// Returns `true` if `line` contains a raw HTML tag, comment, or declaration
/// anywhere (excluding strict URI/email autolinks), even inside apparent
/// backtick spans. Used fail-closed whenever an earlier or current line in the
/// same non-blank run has an unbalanced backtick run so CommonMark block
/// boundaries (indented code blocks, link reference definitions, HTML blocks,
/// headings, lists, etc.) can never invert backtick parity.
fn contains_raw_html_anywhere(line: &str) -> bool {
    contains_raw_html_impl(line, false)
}

fn contains_raw_html_impl(line: &str, mut skip_code_spans: bool) -> bool {
    let b = line.as_bytes();
    let mut i = 0usize;
    while i < b.len() {
        if skip_code_spans && b[i] == b'`' {
            let ticks = b[i..].iter().take_while(|&&c| c == b'`').count();
            let after_open = i + ticks;
            i = after_open;
            let mut closed = false;
            while i < b.len() {
                if b[i] == b'`' {
                    let close_ticks = b[i..].iter().take_while(|&&c| c == b'`').count();
                    i += close_ticks;
                    if close_ticks == ticks {
                        closed = true;
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            if !closed {
                // Unclosed backtick run: stop trusting subsequent code spans
                // on this line and resume scanning right after the opening
                // ticks so any raw HTML later on the line fails closed.
                skip_code_spans = false;
                i = after_open;
            }
            continue;
        }
        if b[i] == b'\\' && i + 1 < b.len() {
            i += 2;
            continue;
        }
        if b[i] == b'<' {
            // Allow only strict CommonMark 6.5 URI (`<scheme://...>`) and
            // email (`<local@domain>`) autolinks so raw HTML comments or tags
            // containing `://` or `@` (e.g. `<!--https://example.com>`,
            // `<!--a@b.c>`, `<script/x=a://b>`) never bypass raw-HTML checks.
            if let Some(gt_rel) = line[i + 1..].find('>') {
                let inner = &line[i + 1..i + 1 + gt_rel];
                let no_bad_chars =
                    !inner.bytes().any(|c| c <= 0x20 || matches!(c, b'<' | b'>' | b'"' | b'\''));
                let looks_like_uri = no_bad_chars
                    && inner.split_once("://").is_some_and(|(scheme, rest)| {
                        let sb = scheme.as_bytes();
                        (2..=32).contains(&sb.len())
                            && sb[0].is_ascii_alphabetic()
                            && sb[1..].iter().all(|&c| {
                                c.is_ascii_alphanumeric() || matches!(c, b'+' | b'.' | b'-')
                            })
                            && !rest.is_empty()
                    });
                let looks_like_email = no_bad_chars
                    && inner.split_once('@').is_some_and(|(local, domain)| {
                        !local.is_empty()
                            && !domain.contains('@')
                            && domain.contains('.')
                            && local.as_bytes()[0].is_ascii_alphanumeric()
                            && local.bytes().all(|c| {
                                c.is_ascii_alphanumeric() || matches!(c, b'.' | b'_' | b'+' | b'-')
                            })
                            && domain.split('.').all(|lbl| {
                                let lb = lbl.as_bytes();
                                !lb.is_empty()
                                    && lb[0].is_ascii_alphanumeric()
                                    && lb[lb.len() - 1].is_ascii_alphanumeric()
                                    && lb.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'-')
                            })
                    });
                if looks_like_uri || looks_like_email {
                    i += gt_rel + 2;
                    continue;
                }
            }
            if matches!(b.get(i + 1), Some(b'!' | b'?' | b'/'))
                || b.get(i + 1).is_some_and(u8::is_ascii_alphabetic)
            {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Strips inline HTML tags, basic HTML entities, inline Markdown formatting
/// delimiters (`*`, `_`, `` ` ``, `~`, `\`), control/zero-width characters,
/// and trailing heading punctuation (`:`, `.`, `!`, `?`, `;`, `-`) to check
/// whether a candidate heading title refers to `"safety"` (case-insensitive).
fn is_safety_title(raw: &str) -> bool {
    // Strip `<...>` tags.
    let mut no_tags = String::with_capacity(raw.len());
    let mut in_tag = false;
    for ch in raw.chars() {
        if ch == '<' {
            in_tag = true;
        } else if ch == '>' && in_tag {
            in_tag = false;
        } else if !in_tag {
            no_tags.push(ch);
        }
    }
    // Decode numeric entities (`&#NN;` / `&#xHH;`) so `&#83;afety` is caught,
    // and strip HTML5 named entities (`&shy;`, `&ZeroWidthSpace;`, `&zwnj;`,
    // `&zwj;`, `&lrm;`, `&rlm;`, `&NoBreak;`, etc.) so invisible named
    // entities cannot obfuscate a duplicate `# Safety` heading.
    let mut decoded = String::with_capacity(no_tags.len());
    let nb = no_tags.as_bytes();
    let mut i = 0usize;
    while i < nb.len() {
        if nb[i] == b'&' && nb.get(i + 1) == Some(&b'#') {
            let (radix, start) =
                if matches!(nb.get(i + 2), Some(b'x' | b'X')) { (16, i + 3) } else { (10, i + 2) };
            let mut end = start;
            while end < nb.len()
                && ((radix == 16 && nb[end].is_ascii_hexdigit())
                    || (radix == 10 && nb[end].is_ascii_digit()))
            {
                end += 1;
            }
            if end > start {
                if let Some(ch) = u32::from_str_radix(&no_tags[start..end], radix)
                    .ok()
                    .filter(|&cp| cp != 0)
                    .and_then(char::from_u32)
                {
                    decoded.push(ch);
                    i = end + usize::from(nb.get(end) == Some(&b';'));
                    continue;
                }
            }
        } else if nb[i] == b'&' && nb.get(i + 1).is_some_and(u8::is_ascii_alphabetic) {
            let mut end = i + 2;
            while end < nb.len() && nb[end].is_ascii_alphanumeric() {
                end += 1;
            }
            if nb.get(end) == Some(&b';') {
                i = end + 1;
                continue;
            }
        }
        let ch = no_tags[i..].chars().next().unwrap();
        decoded.push(ch);
        i += ch.len_utf8();
    }
    let cleaned: String = decoded
        .chars()
        .filter(|&c| {
            !matches!(c, '*' | '_' | '`' | '~' | '\\')
                && !c.is_control()
                && !matches!(
                    c,
                    '\u{00AD}'
                        | '\u{200B}'..='\u{200F}'
                        | '\u{202A}'..='\u{202E}'
                        | '\u{2060}'..='\u{206F}'
                        | '\u{FEFF}'
                )
        })
        .collect();
    let stripped = cleaned.trim().trim_end_matches(|c: char| {
        matches!(c, ':' | '.' | '!' | '?' | ';' | '-' | '\u{2013}' | '\u{2014}')
            || c.is_whitespace()
    });
    stripped.eq_ignore_ascii_case("safety")
}

/// Parses an ATX heading (`#`..`######`) from `line`, returning
/// `(level, title)`.
fn parse_atx_heading(line: &str) -> Option<(usize, &str)> {
    let trimmed_start = line.trim_start_matches([' ', '\t']);
    let level = trimmed_start.bytes().take_while(|&b| b == b'#').count();
    if !(1..=6).contains(&level) {
        return None;
    }
    let after = &trimmed_start[level..];
    if !after.is_empty() && !after.starts_with([' ', '\t']) {
        return None;
    }
    let trimmed = after.trim_matches([' ', '\t', '\r']);
    let without_closing = trimmed.trim_end_matches('#');
    let title = if without_closing.len() < trimmed.len()
        && (without_closing.is_empty() || without_closing.ends_with([' ', '\t']))
    {
        without_closing.trim_end_matches([' ', '\t'])
    } else {
        trimmed
    };
    Some((level, title))
}

/// Strips a single CommonMark container prefix (`>`, list marker
/// `-`/`*`/`+`/`1.`, or footnote definition `[^id]:`).
fn strip_one_container(s: &str) -> &str {
    let s = s.trim_start_matches([' ', '\t']);
    if let Some(rest) = s.strip_prefix('>') {
        return rest;
    }
    if let Some(rest) = s.strip_prefix("[^") {
        if let Some(close) = rest.find("]:") {
            return &rest[close + 2..];
        }
    }
    let b = s.as_bytes();
    if matches!(b.first(), Some(b'-' | b'*' | b'+'))
        && matches!(b.get(1), Some(b' ' | b'\t') | None)
    {
        return &s[1..];
    }
    let digits = b.iter().take_while(|c| c.is_ascii_digit()).count();
    if (1..=9).contains(&digits)
        && matches!(b.get(digits), Some(b'.' | b')'))
        && matches!(b.get(digits + 1), Some(b' ' | b'\t') | None)
    {
        return &s[digits + 1..];
    }
    s
}

/// Strips CommonMark container prefixes (`>`, list markers `-`/`*`/`+`/`1.`,
/// footnote definitions `[^id]:`) repeatedly to expose nested headings.
fn strip_containers(mut s: &str) -> &str {
    loop {
        let next = strip_one_container(s);
        if next.len() == s.len() {
            return next;
        }
        s = next;
    }
}

fn is_setext_underline(mut s: &str) -> bool {
    loop {
        let t = s.trim_matches([' ', '\t', '\r']);
        if !t.is_empty() && (t.bytes().all(|b| b == b'=') || t.bytes().all(|b| b == b'-')) {
            return true;
        }
        let next = strip_one_container(s);
        if next.len() == s.len() {
            return false;
        }
        s = next;
    }
}

/// Structural fail-closed allowlist for any heading title other than the
/// canonical `/// # Safety` heading.
///
/// Returns `true` ONLY when `raw` is a non-empty plain-text heading title
/// (optionally containing balanced single-line CommonMark backtick code spans
/// of printable ASCII) with zero CommonMark/GFM/rustdoc inline syntax
/// metacharacters (`[`, `]`, `<`, `>`, `&`, `\`, `*`, `_`, `~`, `^`, `{`, `}`,
/// `|`, `#`), zero control/format/zero-width/bidi/combining characters, and a
/// resulting rendered plain text that does not name `"safety"`
/// (case-insensitive, ignoring surrounding heading punctuation).
///
/// Rejecting non-plain headings structurally closes CommonMark heading
/// obfuscation vectors (links `[Safety](#)`, reference/shortcut links
/// `[Safety]`, footnotes `Safety[^1]`, images, raw HTML tags/entities,
/// emphasis/escapes, attributes `{#safety}`, and invisible Unicode characters).
fn heading_title_is_plain_non_safety(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut plain = String::with_capacity(n);

    while i < n {
        if bytes[i] == b'`' {
            let mut ticks = 0usize;
            while i + ticks < n && bytes[i + ticks] == b'`' {
                ticks += 1;
            }
            let content_start = i + ticks;
            let mut j = content_start;
            let mut close_start = None;
            while j < n {
                if bytes[j] == b'`' {
                    let mut run = 0usize;
                    while j + run < n && bytes[j + run] == b'`' {
                        run += 1;
                    }
                    if run == ticks {
                        close_start = Some(j);
                        break;
                    }
                    j += run;
                } else {
                    j += 1;
                }
            }
            let Some(cs) = close_start else {
                // Unbalanced backtick run in a heading: fail closed.
                return false;
            };
            let span = &raw[content_start..cs];
            // Inside a balanced code span, require strictly printable ASCII
            // (no control, tab, or Unicode zero-width/bidi/format characters).
            if !span.bytes().all(|b| (0x20..=0x7E).contains(&b)) {
                return false;
            }
            // CommonMark §6.1 strips one leading and one trailing ASCII space
            // when both are present and the span is not all spaces.
            let rendered = if span.len() >= 2
                && span.starts_with(' ')
                && span.ends_with(' ')
                && !span.bytes().all(|b| b == b' ')
            {
                &span[1..span.len() - 1]
            } else {
                span
            };
            plain.push_str(rendered);
            i = cs + ticks;
            continue;
        }
        let ch = raw[i..].chars().next().unwrap();
        let allowed_plain = ch.is_alphanumeric()
            || matches!(
                ch,
                ' ' | '('
                    | ')'
                    | ','
                    | '.'
                    | ':'
                    | ';'
                    | '!'
                    | '?'
                    | '-'
                    | '/'
                    | '\''
                    | '"'
                    | '\u{2013}'
                    | '\u{2014}'
            );
        if !allowed_plain {
            return false;
        }
        plain.push(ch);
        i += ch.len_utf8();
    }

    let trimmed = plain.trim();
    if trimmed.is_empty() {
        return false;
    }
    let stripped = trimmed.trim_matches(|c: char| !c.is_alphanumeric());
    !stripped.eq_ignore_ascii_case("safety") && !is_safety_title(raw)
}

/// Returns `true` if `line` (or `line` followed by a Setext underline on
/// `next_line`) is a Safety heading OR a non-plain/raw-HTML heading (ATX,
/// Setext, container-nested, or `<h1..6>`) that fails closed against
/// CommonMark heading obfuscation.
fn line_is_disallowed_heading(line: &str, next_line: Option<&str>) -> bool {
    let inner = strip_containers(line);
    if let Some((_, title)) = parse_atx_heading(inner) {
        if !heading_title_is_plain_non_safety(title) {
            return true;
        }
    } else if next_line.is_some_and(is_setext_underline)
        && !inner.trim().is_empty()
        && !heading_title_is_plain_non_safety(inner)
    {
        return true;
    }
    // Reject any raw HTML `<h1>`..`<h6>` heading tag fail-closed.
    let lower = line.to_ascii_lowercase();
    for lvl in '1'..='6' {
        let open = format!("<h{lvl}");
        let mut search_from = 0usize;
        while let Some(rel) = lower[search_from..].find(&open) {
            let pos = search_from + rel;
            let after_tag = &line[pos + 3..];
            let next_ok = after_tag
                .as_bytes()
                .first()
                .is_none_or(|&b| matches!(b, b'>' | b' ' | b'\t' | b'/' | b'\r'));
            if next_ok {
                return true;
            }
            search_from = pos + 3;
        }
    }
    false
}

/// Returns `true` iff `line` is a plain top-level `/// # <Title>` ATX H1
/// heading (excluding any Safety-titled variant or non-plain Markdown/HTML
/// syntax) that cleanly closes an active `/// # Safety` section.
fn is_closing_atx_h1(line: &DocLine) -> bool {
    if !matches!(line.kind, DocKind::TripleSlash) {
        return false;
    }
    let trimmed_raw = line.raw.strip_prefix("///").unwrap_or("");
    let body = trimmed_raw.strip_prefix(' ').unwrap_or(trimmed_raw);
    if !body.starts_with('#') {
        return false;
    }
    let Some((1, title)) = parse_atx_heading(body) else {
        return false;
    };
    !title.is_empty() && heading_title_is_plain_non_safety(title)
}

/// Conservatively checks one non-fenced doc line for raw HTML that could be
/// live in rustdoc. Rejects any line with raw HTML outside single-line balanced
/// backtick code spans, and whenever an unclosed backtick run appears in the
/// current non-blank run (on this line or any earlier line since the last blank
/// line / code fence), rejects any raw HTML token anywhere on the line.
fn line_has_unsafe_raw_html(line: &DocLine, unbalanced_backtick_in_run: &mut bool) -> bool {
    if line.content.trim().is_empty() {
        *unbalanced_backtick_in_run = false;
        return false;
    }
    if contains_raw_html_outside_code_spans(&line.content)
        || contains_raw_html_outside_code_spans(&line.md_content)
    {
        return true;
    }
    if *unbalanced_backtick_in_run
        && (contains_raw_html_anywhere(&line.content)
            || contains_raw_html_anywhere(&line.md_content))
    {
        return true;
    }
    if has_unclosed_backtick_run(&line.content) || has_unclosed_backtick_run(&line.md_content) {
        *unbalanced_backtick_in_run = true;
    }
    false
}

fn inspect_doc_items(doc_items: &[DocItem], src: &Source, expected: &str) -> DocCheck {
    let lines = flatten_doc_items(doc_items, src);
    let expected_lines: Vec<&str> = expected.lines().collect();

    // Locate the first Safety heading (outside clean closed code fences) and
    // track any pre-Safety fence or raw HTML that could swallow/hide it.
    let mut fence: Option<(u8, usize)> = None;
    let mut fenced_safety: Option<(Span, String)> = None;
    let mut pre_safety_html_span: Option<Span> = None;
    let mut pre_unbalanced_backtick = false;
    let mut pre_setext_lines: Vec<(Span, String, String)> = Vec::new();
    let mut pre_safety_indented_fence_span: Option<Span> = None;
    let mut pre_safety_non_triple_fence_span: Option<Span> = None;
    let mut start_idx: Option<usize> = None;
    let mut non_canonical_first: Option<(Span, String)> = None;

    for (i, line) in lines.iter().enumerate() {
        let next_content = lines.get(i + 1).map(|l| l.content.as_str());
        let next_md = lines.get(i + 1).map(|l| l.md_content.as_str());
        if pre_safety_indented_fence_span.is_none()
            && (has_ambiguous_indented_fence(&line.content)
                || has_ambiguous_indented_fence(&line.md_content))
        {
            pre_safety_indented_fence_span = Some(line.span);
        }
        if let Some((ch, min_len)) = fence {
            if is_fence_close(&line.content, ch, min_len)
                || is_fence_close(&line.md_content, ch, min_len)
            {
                if !matches!(line.kind, DocKind::TripleSlash)
                    && pre_safety_non_triple_fence_span.is_none()
                {
                    pre_safety_non_triple_fence_span = Some(line.span);
                }
                fence = None;
                fenced_safety = None;
                pre_unbalanced_backtick = false;
                pre_setext_lines.clear();
            } else if fenced_safety.is_none() && line.raw == "/// # Safety" {
                fenced_safety = Some((line.span, line.raw.clone()));
            }
            continue;
        }
        if let Some(f) =
            parse_fence_open(&line.content).or_else(|| parse_fence_open(&line.md_content))
        {
            pre_unbalanced_backtick = false;
            pre_setext_lines.clear();
            if !matches!(line.kind, DocKind::TripleSlash)
                && pre_safety_non_triple_fence_span.is_none()
            {
                pre_safety_non_triple_fence_span = Some(line.span);
            }
            fence = Some(f);
            fenced_safety = None;
            continue;
        }
        if line.raw == "/// # Safety" && matches!(line.kind, DocKind::TripleSlash) {
            start_idx = Some(i);
            break;
        }
        if !pre_setext_lines.is_empty()
            && (is_setext_underline(&line.content) || is_setext_underline(&line.md_content))
        {
            let joined: String =
                pre_setext_lines.iter().map(|(_, _, t)| t.as_str()).collect::<Vec<_>>().join(" ");
            let (first_span, first_raw, _) = pre_setext_lines[0].clone();
            pre_setext_lines.clear();
            if !heading_title_is_plain_non_safety(&joined) {
                non_canonical_first = Some((first_span, first_raw));
                break;
            }
        }
        if line_is_disallowed_heading(&line.content, next_content)
            || line_is_disallowed_heading(&line.md_content, next_md)
        {
            non_canonical_first = Some((line.span, line.raw.clone()));
            break;
        }
        if line_has_unsafe_raw_html(line, &mut pre_unbalanced_backtick)
            && pre_safety_html_span.is_none()
        {
            pre_safety_html_span = Some(line.span);
        }
        let inner = strip_containers(&line.md_content);
        if line.content.trim().is_empty() || parse_atx_heading(inner).is_some() {
            pre_setext_lines.clear();
        } else {
            pre_setext_lines.push((line.span, line.raw.clone(), inner.to_string()));
        }
    }

    if let Some((span, raw)) = non_canonical_first {
        return DocCheck::Mismatch {
            span,
            reason: "must use a canonical `/// # Safety` heading".to_string(),
            actual: Some(raw),
        };
    }
    let Some(start) = start_idx else {
        if fence.is_some() {
            if let Some((span, raw)) = fenced_safety {
                return DocCheck::Mismatch {
                    span,
                    reason: "appears inside an open code fence".to_string(),
                    actual: Some(raw),
                };
            }
        }
        return DocCheck::Missing;
    };
    if let Some(span) = pre_safety_indented_fence_span {
        return DocCheck::Mismatch {
            span,
            reason: "is preceded by a tab- or 2+-space-indented code fence that rustdoc common-\
                     indent stripping or list scoping could desynchronize before `# Safety`"
                .to_string(),
            actual: None,
        };
    }
    if let Some(span) = pre_safety_non_triple_fence_span {
        return DocCheck::Mismatch {
            span,
            reason: "is preceded by a code fence inside a non-`///` doc attribute, which cannot \
                     be verified safely against fence parity"
                .to_string(),
            actual: None,
        };
    }
    if let Some(span) = pre_safety_html_span {
        return DocCheck::Mismatch {
            span,
            reason: "is preceded by raw HTML that could obscure or swallow the `# Safety` section"
                .to_string(),
            actual: None,
        };
    }

    // Collect the active `# Safety` section until either EOF or a clean
    // closing `/// # <Title>` heading.
    let mut end = lines.len();
    for (j, line) in lines.iter().enumerate().skip(start + 1) {
        if is_closing_atx_h1(line) {
            end = j;
            break;
        }
        // Any non-doc attribute splitting the `# Safety` section fails closed.
        if line.preceded_by_non_doc_attr {
            return DocCheck::Mismatch {
                span: line.span,
                reason: "is split by a non-doc attribute".to_string(),
                actual: Some(
                    lines[start..=j].iter().map(|l| l.raw.as_str()).collect::<Vec<_>>().join("\n"),
                ),
            };
        }
        if !matches!(line.kind, DocKind::TripleSlash) {
            return DocCheck::Mismatch {
                span: line.span,
                reason: "contains a non-`///` doc attribute inside the `# Safety` section"
                    .to_string(),
                actual: Some(
                    lines[start..=j].iter().map(|l| l.raw.as_str()).collect::<Vec<_>>().join("\n"),
                ),
            };
        }
    }

    // Strip trailing blank `///` lines only when closed by a following
    // `/// # <Title>` heading (preserving exact line-for-line match when
    // `# Safety` is the final section or has trailing blank lines).
    let mut trimmed_end = end;
    if end < lines.len() {
        while trimmed_end > start + 1 && lines[trimmed_end - 1].raw == "///" {
            trimmed_end -= 1;
        }
    }

    let actual_lines: Vec<&str> =
        lines[start..trimmed_end].iter().map(|l| l.raw.as_str()).collect();
    if actual_lines != expected_lines {
        return DocCheck::Mismatch {
            span: lines[start].span,
            reason: "does not match the generated safety preconditions byte-for-byte".to_string(),
            actual: Some(actual_lines.join("\n")),
        };
    }

    // Check everything after the closed `# Safety` section for any duplicate
    // or non-canonical Safety heading (outside clean closed code fences),
    // failing closed on ambiguous indented fences, non-`///` fences, unclosed
    // fences, or raw HTML that could desynchronize rustdoc's fence parity.
    let mut post_fence: Option<(u8, usize, Span)> = None;
    let mut post_unbalanced_backtick = false;
    let mut post_setext_lines: Vec<(Span, String, String)> = Vec::new();
    for j in end..lines.len() {
        let line = &lines[j];
        let next_content = lines.get(j + 1).map(|l| l.content.as_str());
        let next_md = lines.get(j + 1).map(|l| l.md_content.as_str());
        if has_ambiguous_indented_fence(&line.content)
            || has_ambiguous_indented_fence(&line.md_content)
        {
            return DocCheck::Mismatch {
                span: line.span,
                reason: "is followed by a tab- or 2+-space-indented code fence that rustdoc \
                         common-indent stripping or list scoping could desynchronize after `# Safety`"
                    .to_string(),
                actual: None,
            };
        }
        if let Some((ch, min_len, _)) = post_fence {
            if is_fence_close(&line.content, ch, min_len)
                || is_fence_close(&line.md_content, ch, min_len)
            {
                if !matches!(line.kind, DocKind::TripleSlash) {
                    return DocCheck::Mismatch {
                        span: line.span,
                        reason: "is followed by a code fence inside a non-`///` doc attribute, \
                                 which cannot be verified safely against fence parity"
                            .to_string(),
                        actual: None,
                    };
                }
                post_fence = None;
                post_unbalanced_backtick = false;
                post_setext_lines.clear();
            }
            continue;
        }
        if let Some((ch, len)) =
            parse_fence_open(&line.content).or_else(|| parse_fence_open(&line.md_content))
        {
            post_unbalanced_backtick = false;
            post_setext_lines.clear();
            if !matches!(line.kind, DocKind::TripleSlash) {
                return DocCheck::Mismatch {
                    span: line.span,
                    reason: "is followed by a code fence inside a non-`///` doc attribute, which \
                             cannot be verified safely against fence parity"
                        .to_string(),
                    actual: None,
                };
            }
            post_fence = Some((ch, len, line.span));
            continue;
        }
        if !post_setext_lines.is_empty()
            && (is_setext_underline(&line.content) || is_setext_underline(&line.md_content))
        {
            let joined: String =
                post_setext_lines.iter().map(|(_, _, t)| t.as_str()).collect::<Vec<_>>().join(" ");
            let (first_span, first_raw, _) = post_setext_lines[0].clone();
            post_setext_lines.clear();
            if !heading_title_is_plain_non_safety(&joined) {
                return DocCheck::Mismatch {
                    span: first_span,
                    reason: "has a duplicate, non-canonical, or non-plain heading".to_string(),
                    actual: Some(first_raw),
                };
            }
        }
        if line_is_disallowed_heading(&line.content, next_content)
            || line_is_disallowed_heading(&line.md_content, next_md)
        {
            return DocCheck::Mismatch {
                span: line.span,
                reason: "has a duplicate, non-canonical, or non-plain heading".to_string(),
                actual: Some(line.raw.clone()),
            };
        }
        if line_has_unsafe_raw_html(line, &mut post_unbalanced_backtick) {
            return DocCheck::Mismatch {
                span: line.span,
                reason:
                    "is followed by raw HTML that could obscure or hide a duplicate `# Safety` \
                         section"
                        .to_string(),
                actual: None,
            };
        }
        let inner = strip_containers(&line.md_content);
        if line.content.trim().is_empty() || parse_atx_heading(inner).is_some() {
            post_setext_lines.clear();
        } else {
            post_setext_lines.push((line.span, line.raw.clone(), inner.to_string()));
        }
    }
    if let Some((_, _, span)) = post_fence {
        return DocCheck::Mismatch {
            span,
            reason: "is followed by an unclosed code fence that could hide a duplicate `# Safety` \
                     section"
                .to_string(),
            actual: None,
        };
    }

    DocCheck::Ok
}

fn indent_block(block: &str, prefix: &str) -> String {
    block.lines().map(|l| format!("{prefix}{l}")).collect::<Vec<_>>().join("\n")
}
