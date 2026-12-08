// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-TCB lowering of in-body proof hints (`loop_invariant!`,
//! `proof_assert!`, `snapshot!`) to `Hints.lean`.
//!
//! Nothing emitted here enters `Spec.lean` (`TargetRole::Specification`) or
//! the trusted computing base: `Hints.lean` (`TargetRole::Proof`) sits
//! alongside `Proof.lean`, and every uninitialized, moved, or faulting slot
//! read lowers through [`hintWithSome`] (`none => False`) so invalid reads can
//! never make an assertion or invariant vacuously `True`.

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::Span;
use serde_json::Value;

use crate::{
    ast::{BinOp, Expr, ExprKind, HintBody, HintVerb, IntConst, ParsedHint, SpecFn, Ty, UnOp},
    check::HelperSig,
    diag::Diagnostic,
    hint_sites::{
        check_exact_keys, parse_json_no_duplicate_keys, parse_span_obj, require_non_empty_str,
        require_u32, BodyCfg, CaptureLocalTy, HintSite, HintSiteTable, InScopeLocal,
        InScopeLocalStatus, LocalInitState,
    },
    parse::{parse_hint_invocation_slice_with_cfg, validate_raw_lean_expr, HintCheckConfig},
    Source,
};

type GroupKey = (String, (String, u32, u32), (String, u32, u32));
type EntryKey = (String, (String, u32, u32), (String, u32, u32), u32);

/// Parsed `--expanded-specs` JSON table keyed by
/// `(body, call_site, hint_invocation_span, macro_ordinal)`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExpandedHintsTable {
    entries: BTreeMap<EntryKey, String>,
    group_counts: BTreeMap<GroupKey, usize>,
}

impl ExpandedHintsTable {
    pub fn parse(raw: &str) -> Result<Self, String> {
        let root = parse_json_no_duplicate_keys(raw)
            .map_err(|e| format!("invalid expanded specs JSON: {e}"))?;
        let obj = root.as_object().ok_or("expanded specs root must be a JSON object")?;
        check_exact_keys(obj, &["schema_version", "entries"], "root").map_err(|e| e.to_string())?;
        let ver = require_u32(obj, "schema_version", "root").map_err(|e| e.to_string())?;
        if ver != 1 {
            return Err(format!("unsupported expanded specs schema_version {ver} (expected 1)"));
        }
        let arr = obj
            .get("entries")
            .and_then(Value::as_array)
            .ok_or("expanded specs `entries` must be an array")?;
        let mut entries = BTreeMap::new();
        let mut group_counts: BTreeMap<GroupKey, usize> = BTreeMap::new();
        for (idx, item) in arr.iter().enumerate() {
            let ctx = format!("expanded_specs.entries[{idx}]");
            let e = item.as_object().ok_or_else(|| format!("{ctx} must be an object"))?;
            check_exact_keys(
                e,
                &["body", "call_site", "hint_invocation_span", "macro_ordinal", "expanded_tokens"],
                &ctx,
            )
            .map_err(|err| err.to_string())?;
            let body = require_non_empty_str(e, "body", &ctx).map_err(|err| err.to_string())?;
            let cs = parse_span_obj(e, "call_site", &ctx).map_err(|err| err.to_string())?;
            let his =
                parse_span_obj(e, "hint_invocation_span", &ctx).map_err(|err| err.to_string())?;
            let macro_ordinal =
                require_u32(e, "macro_ordinal", &ctx).map_err(|err| err.to_string())?;
            let expanded_tokens =
                require_non_empty_str(e, "expanded_tokens", &ctx).map_err(|err| err.to_string())?;
            let gkey =
                (body.clone(), (cs.file.clone(), cs.lo, cs.hi), (his.file.clone(), his.lo, his.hi));
            let ekey = (body, (cs.file, cs.lo, cs.hi), (his.file, his.lo, his.hi), macro_ordinal);
            if entries.insert(ekey, expanded_tokens).is_some() {
                return Err(format!("{ctx}: duplicate macro hint ordinal key"));
            }
            *group_counts.entry(gkey).or_insert(0) += 1;
        }
        Ok(Self { entries, group_counts })
    }
}

fn norm_rel_path(s: &str) -> String {
    s.trim_start_matches("./").replace('\\', "/")
}

/// Checks whether a source file label `src_label` and a `rustc` span file path
/// `span_file` name the same file.
pub fn paths_match(src_label: &str, span_file: &str) -> bool {
    let a = norm_rel_path(src_label);
    let b = norm_rel_path(span_file);
    if a == b {
        return true;
    }
    b.ends_with(&format!("/{a}")) || a.ends_with(&format!("/{b}"))
}

pub fn find_source_for_file(sources: &[Source], span_file: &str) -> Option<usize> {
    let target = norm_rel_path(span_file);
    let exact: Vec<usize> = sources
        .iter()
        .enumerate()
        .filter(|(_, s)| norm_rel_path(&s.label) == target)
        .map(|(i, _)| i)
        .collect();
    if exact.len() == 1 {
        return Some(exact[0]);
    }
    if exact.len() > 1 {
        return None;
    }
    let mut ranked: Vec<(usize, usize)> = sources
        .iter()
        .enumerate()
        .filter(|(_, s)| paths_match(&s.label, span_file))
        .map(|(i, s)| (norm_rel_path(&s.label).len().min(target.len()), i))
        .collect();
    let max_len = ranked.iter().map(|(len, _)| *len).max()?;
    ranked.retain(|(len, _)| *len == max_len);
    if ranked.len() == 1 {
        Some(ranked[0].1)
    } else {
        None
    }
}

/// Cooper-Harvey-Kennedy dominator tree and natural-loop SCC analysis on
/// `BodyCfg`.
struct BodyDom {
    n: usize,
    reachable: Vec<bool>,
    rpo_num: Vec<usize>,
    idom: Vec<Option<usize>>,
    /// For each block `b`, the natural-loop headers `h` whose loop contains
    /// `b`.
    loop_headers: Vec<Vec<usize>>,
}

impl BodyDom {
    fn compute(cfg: &BodyCfg) -> Self {
        let n = cfg.block_succs.len();
        if n == 0 {
            return Self {
                n: 0,
                reachable: vec![],
                rpo_num: vec![],
                idom: vec![],
                loop_headers: vec![],
            };
        }
        // Reverse postorder from block 0.
        let mut visited = vec![false; n];
        let mut postorder = Vec::new();
        fn dfs(u: usize, succs: &[Vec<usize>], vis: &mut [bool], po: &mut Vec<usize>) {
            vis[u] = true;
            for &v in &succs[u] {
                if v < succs.len() && !vis[v] {
                    dfs(v, succs, vis, po);
                }
            }
            po.push(u);
        }
        dfs(0, &cfg.block_succs, &mut visited, &mut postorder);
        let mut rpo = postorder;
        rpo.reverse();
        let mut rpo_num = vec![usize::MAX; n];
        for (idx, &b) in rpo.iter().enumerate() {
            rpo_num[b] = idx;
        }

        let mut preds = vec![Vec::new(); n];
        for (u, su) in cfg.block_succs.iter().enumerate() {
            if !visited[u] {
                continue;
            }
            for &v in su {
                if v < n && visited[v] {
                    preds[v].push(u);
                }
            }
        }

        let mut idom: Vec<Option<usize>> = vec![None; n];
        idom[0] = Some(0);
        let intersect = |mut b1: usize, mut b2: usize, idom: &[Option<usize>]| -> usize {
            while b1 != b2 {
                while rpo_num[b1] > rpo_num[b2] {
                    b1 = idom[b1].expect("reachable predecessor must have idom");
                }
                while rpo_num[b2] > rpo_num[b1] {
                    b2 = idom[b2].expect("reachable predecessor must have idom");
                }
            }
            b1
        };

        let mut changed = true;
        while changed {
            changed = false;
            for &b in rpo.iter().skip(1) {
                let mut processed = preds[b].iter().copied().filter(|&p| idom[p].is_some());
                let Some(mut new_idom) = processed.next() else { continue };
                for p in processed {
                    new_idom = intersect(p, new_idom, &idom);
                }
                if idom[b] != Some(new_idom) {
                    idom[b] = Some(new_idom);
                    changed = true;
                }
            }
        }

        let dominates = |a: usize, mut b: usize| -> bool {
            if !visited[a] || !visited[b] {
                return false;
            }
            loop {
                if b == a {
                    return true;
                }
                if b == 0 {
                    return false;
                }
                match idom[b] {
                    Some(p) if p != b => b = p,
                    _ => return false,
                }
            }
        };

        // Compute natural loops by header `h` for every backedge `u -> h` where
        // `h` dominates `u`.
        let mut by_header: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for (u, su) in cfg.block_succs.iter().enumerate() {
            if !visited[u] {
                continue;
            }
            for &h in su {
                if h < n && dominates(h, u) {
                    let members = by_header.entry(h).or_default();
                    members.insert(h);
                    let mut stack = Vec::new();
                    if members.insert(u) {
                        stack.push(u);
                    }
                    while let Some(cur) = stack.pop() {
                        for &p in &preds[cur] {
                            if members.insert(p) {
                                stack.push(p);
                            }
                        }
                    }
                }
            }
        }

        let mut loop_headers = vec![Vec::new(); n];
        for (h, members) in &by_header {
            for &m in members {
                loop_headers[m].push(*h);
            }
        }

        Self { n, reachable: visited, rpo_num, idom, loop_headers }
    }

    fn rpo_key(&self, block: usize, stmt: usize, order: usize) -> (usize, usize, usize, usize) {
        let rpo = self.rpo_num.get(block).copied().unwrap_or(usize::MAX);
        (rpo, block, stmt, order)
    }

    fn dominates(&self, a: usize, mut b: usize) -> bool {
        if a >= self.n || b >= self.n || !self.reachable[a] || !self.reachable[b] {
            return false;
        }
        loop {
            if b == a {
                return true;
            }
            if b == 0 {
                return false;
            }
            match self.idom[b] {
                Some(p) if p != b => b = p,
                _ => return false,
            }
        }
    }

    fn anchor_dominates(&self, (b0, s0): (usize, usize), (b1, s1): (usize, usize)) -> bool {
        if b0 == b1 {
            s0 <= s1
        } else {
            self.dominates(b0, b1)
        }
    }

    fn is_in_loop(&self, b: usize) -> bool {
        b < self.n && !self.loop_headers[b].is_empty()
    }

    fn innermost_loop_header(&self, b: usize) -> Option<usize> {
        let hs = self.loop_headers.get(b)?;
        hs.iter().copied().find(|&cand| hs.iter().all(|&other| self.dominates(other, cand)))
    }
}

/// Extracted local/field/arg read needed at a hint cutpoint, wrapped by
/// [`hintWithSome`] (`none => False`) at the outer level of the lowered Prop.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum HintPlaceRead {
    LocalInt { local_id: u32 },
    LocalBool { local_id: u32 },
    LocalTupleFieldInt { local_id: u32, fields: Vec<u32> },
    LocalTupleFieldBool { local_id: u32, fields: Vec<u32> },
    LocalDerefInt { local_id: u32 },
    LocalDerefBool { local_id: u32 },
    OldArgInt { param_local: u32, fields: Vec<u32> },
    OldArgBool { param_local: u32, fields: Vec<u32> },
    OldArgDerefInt { param_local: u32, local_id: u32, fields: Vec<u32> },
    OldArgDerefBool { param_local: u32, local_id: u32, fields: Vec<u32> },
    SliceLen { local_id: u32 },
    DerefSliceLen { local_id: u32 },
    OldArgSliceLen { param_local: u32, fields: Vec<u32> },
    OldArgDerefSliceLen { param_local: u32, local_id: u32, fields: Vec<u32> },
}

impl HintPlaceRead {
    fn binder_name(&self) -> String {
        match self {
            Self::LocalInt { local_id } => format!("_hl_int_{local_id}"),
            Self::LocalBool { local_id } => format!("_hl_bool_{local_id}"),
            Self::LocalTupleFieldInt { local_id, fields } => format!(
                "_hl_tf_int_{local_id}_{}",
                fields.iter().map(u32::to_string).collect::<Vec<_>>().join("_")
            ),
            Self::LocalTupleFieldBool { local_id, fields } => format!(
                "_hl_tf_bool_{local_id}_{}",
                fields.iter().map(u32::to_string).collect::<Vec<_>>().join("_")
            ),
            Self::LocalDerefInt { local_id } => format!("_hl_deref_int_{local_id}"),
            Self::LocalDerefBool { local_id } => format!("_hl_deref_bool_{local_id}"),
            Self::OldArgInt { param_local, fields } => format!(
                "_hl_old_int_{param_local}_{}",
                fields.iter().map(u32::to_string).collect::<Vec<_>>().join("_")
            ),
            Self::OldArgBool { param_local, fields } => format!(
                "_hl_old_bool_{param_local}_{}",
                fields.iter().map(u32::to_string).collect::<Vec<_>>().join("_")
            ),
            Self::OldArgDerefInt { param_local, local_id, fields } => format!(
                "_hl_old_deref_int_{param_local}_{local_id}_{}",
                fields.iter().map(u32::to_string).collect::<Vec<_>>().join("_")
            ),
            Self::OldArgDerefBool { param_local, local_id, fields } => format!(
                "_hl_old_deref_bool_{param_local}_{local_id}_{}",
                fields.iter().map(u32::to_string).collect::<Vec<_>>().join("_")
            ),
            Self::SliceLen { local_id } => format!("_hl_len_{local_id}"),
            Self::DerefSliceLen { local_id } => format!("_hl_dlen_{local_id}"),
            Self::OldArgSliceLen { param_local, fields } => format!(
                "_hl_old_len_{param_local}_{}",
                fields.iter().map(u32::to_string).collect::<Vec<_>>().join("_")
            ),
            Self::OldArgDerefSliceLen { param_local, local_id, fields } => format!(
                "_hl_old_dlen_{param_local}_{local_id}_{}",
                fields.iter().map(u32::to_string).collect::<Vec<_>>().join("_")
            ),
        }
    }

    fn lean_option_expr(&self) -> String {
        fn tuple_chain(mut expr: String, fields: &[u32]) -> String {
            for &f in fields {
                expr = format!(
                    "Option.bind ({expr}) (fun _tv__anneal => hintTupleFieldVal _tv__anneal {f})"
                );
            }
            expr
        }
        let arg_expr = |param_local: u32, fields: &[u32]| {
            let idx = param_local.saturating_sub(1);
            let base = format!("Trusted.MirSemantics.getElem? _q__anneal.args {idx}");
            tuple_chain(base, fields)
        };
        let frame_l = "{ _frame__anneal with locals := _l__anneal }";
        match self {
            Self::LocalInt { local_id } => format!(
                "Option.bind (hintLocalVal _body__anneal {frame_l} _m__anneal {local_id}) hintValInt?"
            ),
            Self::LocalBool { local_id } => format!(
                "Option.bind (hintLocalVal _body__anneal {frame_l} _m__anneal {local_id}) hintValBool?"
            ),
            Self::LocalTupleFieldInt { local_id, fields } => {
                let flist = fields.iter().map(u32::to_string).collect::<Vec<_>>().join(", ");
                format!(
                    "Option.bind (hintLocalTupleFieldVal _body__anneal {frame_l} _m__anneal \
                     {local_id} [{flist}]) hintValInt?"
                )
            }
            Self::LocalTupleFieldBool { local_id, fields } => {
                let flist = fields.iter().map(u32::to_string).collect::<Vec<_>>().join(", ");
                format!(
                    "Option.bind (hintLocalTupleFieldVal _body__anneal {frame_l} _m__anneal \
                     {local_id} [{flist}]) hintValBool?"
                )
            }
            Self::LocalDerefInt { local_id } => format!(
                "Option.bind (hintLocalDerefVal _body__anneal {frame_l} _m__anneal {local_id}) hintValInt?"
            ),
            Self::LocalDerefBool { local_id } => format!(
                "Option.bind (hintLocalDerefVal _body__anneal {frame_l} _m__anneal {local_id}) hintValBool?"
            ),
            Self::OldArgInt { param_local, fields } => {
                let base = arg_expr(*param_local, fields);
                format!("Option.bind ({base}) hintValInt?")
            }
            Self::OldArgBool { param_local, fields } => {
                let base = arg_expr(*param_local, fields);
                format!("Option.bind ({base}) hintValBool?")
            }
            Self::OldArgDerefInt { param_local, local_id, fields } => {
                let base = arg_expr(*param_local, fields);
                format!(
                    "Option.bind (Option.bind ({base}) (fun _pv__anneal => \
                     hintDerefArgVal _body__anneal _q__anneal {local_id} _pv__anneal)) \
                     hintValInt?"
                )
            }
            Self::OldArgDerefBool { param_local, local_id, fields } => {
                let base = arg_expr(*param_local, fields);
                format!(
                    "Option.bind (Option.bind ({base}) (fun _pv__anneal => \
                     hintDerefArgVal _body__anneal _q__anneal {local_id} _pv__anneal)) \
                     hintValBool?"
                )
            }
            Self::SliceLen { local_id } => format!(
                "Option.bind (hintLocalVal _body__anneal {frame_l} _m__anneal {local_id}) hintSliceLen?"
            ),
            Self::DerefSliceLen { local_id } => format!(
                "Option.bind (hintLocalDerefVal _body__anneal {frame_l} _m__anneal {local_id}) hintSliceLen?"
            ),
            Self::OldArgSliceLen { param_local, fields } => {
                let base = arg_expr(*param_local, fields);
                format!("Option.bind ({base}) hintSliceLen?")
            }
            Self::OldArgDerefSliceLen { param_local, local_id, fields } => {
                let base = arg_expr(*param_local, fields);
                format!(
                    "Option.bind (Option.bind ({base}) (fun _pv__anneal => \
                     hintDerefArgVal _body__anneal _q__anneal {local_id} _pv__anneal)) \
                     hintSliceLen?"
                )
            }
        }
    }
}

#[derive(Clone, Debug)]
struct SnapshotDecl {
    name: String,
    block: usize,
    stmt: usize,
    order: usize,
    deps: Vec<String>,
    lean_option_expr: String,
    is_bool: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExpectKind {
    Bool,
    Int,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MirLocalTyKind {
    Unknown,
    Known(ExpectKind),
    Incompatible,
}

#[derive(Clone, Debug)]
enum ResolvedTerm {
    Prop(String),
    BoolTerm(String),
    IntTerm(String),
}

fn find_snapshot<'a>(snaps: &'a [SnapshotDecl], name: &str) -> Option<&'a SnapshotDecl> {
    snaps.iter().find(|s| s.name == name)
}

fn transitive_snap_deps(snaps: &[SnapshotDecl], direct: &BTreeSet<String>) -> Vec<String> {
    let mut needed: BTreeSet<String> = direct.clone();
    loop {
        let mut added = false;
        for s in snaps {
            if needed.contains(&s.name) {
                for d in &s.deps {
                    if needed.insert(d.clone()) {
                        added = true;
                    }
                }
            }
        }
        if !added {
            break;
        }
    }
    snaps.iter().filter(|s| needed.contains(&s.name)).map(|s| s.name.clone()).collect()
}

fn format_snap_params(snaps: &[SnapshotDecl], deps: &[String]) -> (String, String) {
    if deps.is_empty() {
        return (String::new(), String::new());
    }
    let mut decls = Vec::with_capacity(deps.len());
    let mut args = Vec::with_capacity(deps.len());
    for d in deps {
        let is_bool = find_snapshot(snaps, d).is_some_and(|s| s.is_bool);
        let ty = if is_bool { "Prop" } else { "Int" };
        decls.push(format!("(_snap_{d} : {ty})"));
        args.push(format!("_snap_{d}"));
    }
    (format!("{} ", decls.join(" ")), format!("{} ", args.join(" ")))
}

struct HintLowerCtx<'a> {
    site: &'a HintSite,
    order: usize,
    dom: Option<&'a BodyDom>,
    body_cfg: Option<&'a BodyCfg>,
    snapshots: &'a [SnapshotDecl],
    helpers: &'a BTreeMap<String, HelperSig>,
    reads: BTreeSet<HintPlaceRead>,
    snap_deps: BTreeSet<String>,
    local_binders: BTreeMap<String, (String, ExpectKind)>,
    next_let_id: usize,
    in_old: bool,
    errors: Vec<Diagnostic>,
}

impl<'a> HintLowerCtx<'a> {
    fn mir_local_ty_kind(&self, loc: &InScopeLocal, fields: &[u32], deref: bool) -> MirLocalTyKind {
        let InScopeLocalStatus::Ok { ty_index, .. } = &loc.status else {
            return MirLocalTyKind::Unknown;
        };
        let Some(cfg) = self.body_cfg else {
            return MirLocalTyKind::Unknown;
        };
        let Some(base_ty) = cfg.local_tys.get(*ty_index as usize) else {
            return MirLocalTyKind::Unknown;
        };
        let projected = if fields.is_empty() {
            base_ty
        } else {
            let Some(p) = base_ty.project_fields(fields) else {
                return MirLocalTyKind::Incompatible;
            };
            p
        };
        let final_ty = if deref {
            let Some(pt) = projected.pointee() else {
                return MirLocalTyKind::Incompatible;
            };
            pt
        } else {
            projected
        };
        match final_ty {
            CaptureLocalTy::Bool => MirLocalTyKind::Known(ExpectKind::Bool),
            CaptureLocalTy::Int => MirLocalTyKind::Known(ExpectKind::Int),
            _ => MirLocalTyKind::Incompatible,
        }
    }

    fn infer_is_bool(&self, expr: &Expr) -> bool {
        self.infer_is_bool_env(expr, &BTreeMap::new())
    }

    fn infer_let_kind(
        &self,
        lb: &crate::ast::LetBinding,
        extra: &BTreeMap<String, ExpectKind>,
    ) -> ExpectKind {
        match lb.ty {
            Some(Ty::Bool) => ExpectKind::Bool,
            Some(Ty::Int(_) | Ty::Math) => ExpectKind::Int,
            Some(_) => ExpectKind::Int,
            None => {
                if self.infer_is_bool_env(&lb.init, extra) {
                    ExpectKind::Bool
                } else {
                    ExpectKind::Int
                }
            }
        }
    }

    fn infer_is_bool_env(&self, expr: &Expr, extra: &BTreeMap<String, ExpectKind>) -> bool {
        match &expr.kind {
            ExprKind::Bool(_)
            | ExprKind::Unary(UnOp::Not, _)
            | ExprKind::Binary(
                BinOp::And
                | BinOp::Or
                | BinOp::Implies
                | BinOp::Iff
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge,
                _,
                _,
            ) => true,
            ExprKind::Paren(inner)
            | ExprKind::Math(inner)
            | ExprKind::Old(inner)
            | ExprKind::Model(inner) => self.infer_is_bool_env(inner, extra),
            ExprKind::Let(lb, body) => {
                let kind = self.infer_let_kind(lb, extra);
                let mut next = extra.clone();
                next.insert(lb.name.clone(), kind);
                self.infer_is_bool_env(body, &next)
            }
            ExprKind::If(_, then_b, _) => self.infer_is_bool_env(then_b, extra),
            ExprKind::Call(name, _) => self.helpers.get(name).is_some_and(|s| s.ret == Ty::Bool),
            ExprKind::Ident(name) => {
                if let Some(k) = extra.get(name) {
                    return *k == ExpectKind::Bool;
                }
                if let Some((_, k)) = self.local_binders.get(name) {
                    return *k == ExpectKind::Bool;
                }
                if let Some(loc) = self.site.in_scope_locals.iter().find(|l| l.name == *name) {
                    return matches!(
                        self.mir_local_ty_kind(loc, &[], false),
                        MirLocalTyKind::Known(ExpectKind::Bool)
                    );
                }
                find_snapshot(self.snapshots, name).is_some_and(|s| s.is_bool)
            }
            ExprKind::Field(_, _) => {
                if let Some((base, fields, _)) = extract_field_chain(expr) {
                    if !extra.contains_key(&base) && !self.local_binders.contains_key(&base) {
                        if let Some(loc) = self.site.in_scope_locals.iter().find(|l| l.name == base)
                        {
                            return matches!(
                                self.mir_local_ty_kind(loc, &fields, false),
                                MirLocalTyKind::Known(ExpectKind::Bool)
                            );
                        }
                    }
                }
                false
            }
            ExprKind::Deref(inner) => {
                if let ExprKind::Ident(name) = &inner.kind {
                    if !extra.contains_key(name) && !self.local_binders.contains_key(name) {
                        if let Some(loc) =
                            self.site.in_scope_locals.iter().find(|l| l.name == *name)
                        {
                            return matches!(
                                self.mir_local_ty_kind(loc, &[], true),
                                MirLocalTyKind::Known(ExpectKind::Bool)
                            );
                        }
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn lookup_in_scope(&mut self, name: &str, span: Span) -> Option<&'a InScopeLocal> {
        if let Some(loc) = self.site.in_scope_locals.iter().find(|l| l.name == name) {
            match &loc.status {
                InScopeLocalStatus::Ok { .. } => return Some(loc),
                InScopeLocalStatus::PoisonedMacroBinding => {
                    self.errors.push(
                        Diagnostic::new(
                            "E_ANNEAL_HINT_AMBIGUOUS_MACRO_BINDING",
                            span,
                            format!(
                                "local `{name}` comes from a macro expansion (`from_expansion`) \
                                 whose hygiene cannot be resolved unambiguously in Wave 1"
                            ),
                        )
                        .help("bind the value into a plain `let` outside the macro or rename it"),
                    );
                    return None;
                }
                InScopeLocalStatus::UnsupportedProjection => {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_HINT_UNSUPPORTED_DEBUG_PROJECTION",
                        span,
                        format!("local `{name}` has an unsupported MIR debug projection"),
                    ));
                    return None;
                }
                InScopeLocalStatus::ConstDebuginfo => {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_HINT_CONST_DEBUGINFO",
                        span,
                        format!("`{name}` is constant debuginfo rather than a runtime MIR local"),
                    ));
                    return None;
                }
            }
        }
        None
    }

    fn resolve_local_or_snap(
        &mut self,
        name: &str,
        proj: &[u32],
        proj_str: &str,
        kind: ExpectKind,
        span: Span,
    ) -> Option<ResolvedTerm> {
        if let Some((binder, b_kind)) = self.local_binders.get(name) {
            if self.in_old {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_SYNTAX",
                    span,
                    format!("cannot apply `old(...)` to local spec binder `{name}`"),
                ));
                return None;
            }
            if !proj.is_empty() {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    span,
                    format!("cannot project fields `{proj_str}` from local spec binder `{name}`"),
                ));
                return None;
            }
            if *b_kind != kind {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    span,
                    format!(
                        "local spec binder `{name}` has the wrong type (expected {})",
                        if kind == ExpectKind::Bool { "`bool`" } else { "integer" }
                    ),
                ));
                return None;
            }
            return Some(match kind {
                ExpectKind::Bool => ResolvedTerm::Prop(binder.clone()),
                ExpectKind::Int => ResolvedTerm::IntTerm(binder.clone()),
            });
        }

        if let Some(loc) = self.lookup_in_scope(name, span) {
            let InScopeLocalStatus::Ok {
                local_id,
                is_arg,
                arg_projection,
                init_state,
                uninit_projections,
                ..
            } = &loc.status
            else {
                return None;
            };
            match self.mir_local_ty_kind(loc, proj, false) {
                MirLocalTyKind::Known(known_kind) if known_kind != kind => {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_TYPE_MISMATCH",
                        span,
                        format!(
                            "local `{name}{proj_str}` has the wrong type (expected {})",
                            if kind == ExpectKind::Bool { "`bool`" } else { "integer" }
                        ),
                    ));
                    return None;
                }
                MirLocalTyKind::Incompatible => {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_TYPE_MISMATCH",
                        span,
                        format!(
                            "local `{name}{proj_str}` is not a scalar {} place",
                            if kind == ExpectKind::Bool { "`bool`" } else { "integer" }
                        ),
                    ));
                    return None;
                }
                _ => {}
            }
            if self.in_old {
                if !is_arg {
                    self.errors.push(
                        Diagnostic::new(
                            "E_ANNEAL_OLD_NON_PARAM_LOCAL",
                            span,
                            format!("`old({name})` refers to non-parameter local `{name}`"),
                        )
                        .help(format!(
                            "use `anneal::snapshot!({name}0 = {name});` before the loop to capture \
                             an intermediate local value"
                        )),
                    );
                    return None;
                }
                let (param_local, mut fields) = match arg_projection {
                    Some(ap) => (ap.param_local, ap.fields.clone()),
                    None => (*local_id, Vec::new()),
                };
                fields.extend_from_slice(proj);
                let read = match kind {
                    ExpectKind::Int => HintPlaceRead::OldArgInt { param_local, fields },
                    ExpectKind::Bool => HintPlaceRead::OldArgBool { param_local, fields },
                };
                let b = read.binder_name();
                self.reads.insert(read);
                return Some(match kind {
                    ExpectKind::Bool => ResolvedTerm::BoolTerm(b),
                    ExpectKind::Int => ResolvedTerm::IntTerm(b),
                });
            }

            // Place-keyed initializedness check.
            if proj.is_empty() {
                if matches!(
                    init_state,
                    LocalInitState::MaybeUninit | LocalInitState::PartiallyUninit
                ) {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_HINT_MAYBE_UNINIT",
                        span,
                        format!("local `{name}` may be uninitialized or moved at this hint anchor"),
                    ));
                    return None;
                }
                let read = match kind {
                    ExpectKind::Int => HintPlaceRead::LocalInt { local_id: *local_id },
                    ExpectKind::Bool => HintPlaceRead::LocalBool { local_id: *local_id },
                };
                let b = read.binder_name();
                self.reads.insert(read);
                return Some(match kind {
                    ExpectKind::Bool => ResolvedTerm::BoolTerm(b),
                    ExpectKind::Int => ResolvedTerm::IntTerm(b),
                });
            } else {
                let uninit = match init_state {
                    LocalInitState::MaybeUninit => true,
                    LocalInitState::PartiallyUninit => {
                        uninit_projections.is_empty()
                            || uninit_projections.iter().any(|u| {
                                !crate::hint_sites::is_canonical_field_projection(u)
                                    || u == proj_str
                                    || proj_str.starts_with(&format!("{u}."))
                                    || u.starts_with(&format!("{proj_str}."))
                            })
                    }
                    LocalInitState::Initialized | LocalInitState::Untracked => false,
                };
                if uninit {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_HINT_MAYBE_UNINIT",
                        span,
                        format!(
                            "place `{name}{proj_str}` may be uninitialized or moved at this hint \
                             anchor"
                        ),
                    ));
                    return None;
                }
                let read = match kind {
                    ExpectKind::Int => HintPlaceRead::LocalTupleFieldInt {
                        local_id: *local_id,
                        fields: proj.to_vec(),
                    },
                    ExpectKind::Bool => HintPlaceRead::LocalTupleFieldBool {
                        local_id: *local_id,
                        fields: proj.to_vec(),
                    },
                };
                let b = read.binder_name();
                self.reads.insert(read);
                return Some(match kind {
                    ExpectKind::Bool => ResolvedTerm::BoolTerm(b),
                    ExpectKind::Int => ResolvedTerm::IntTerm(b),
                });
            }
        }

        // Check declared snapshots in this body.
        if let Some(snap) = find_snapshot(self.snapshots, name) {
            if self.in_old {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_OLD_NON_PARAM_LOCAL",
                    span,
                    format!("`old({name})` refers to snapshot `{name}`, not an entry parameter"),
                ));
                return None;
            }
            if !proj.is_empty() {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    span,
                    format!("cannot project fields `{proj_str}` from snapshot `{name}`"),
                ));
                return None;
            }
            let snap_kind = if snap.is_bool { ExpectKind::Bool } else { ExpectKind::Int };
            if snap_kind != kind {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    span,
                    format!(
                        "snapshot `{name}` has the wrong type (expected {})",
                        if kind == ExpectKind::Bool { "`bool`" } else { "integer" }
                    ),
                ));
                return None;
            }
            let dominates = match self.dom {
                Some(d) => {
                    if snap.block == self.site.block && snap.stmt == self.site.stmt {
                        snap.order < self.order
                    } else {
                        d.anchor_dominates(
                            (snap.block, snap.stmt),
                            (self.site.block, self.site.stmt),
                        )
                    }
                }
                None => snap.order < self.order,
            };
            if !dominates {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SNAPSHOT_NOT_DOMINATING",
                    span,
                    format!(
                        "snapshot `{name}` does not dominate this hint anchor (bb{}[{}])",
                        self.site.block, self.site.stmt
                    ),
                ));
                return None;
            }
            self.snap_deps.insert(name.to_owned());
            return Some(if snap.is_bool {
                ResolvedTerm::Prop(format!("_snap_{name}"))
            } else {
                ResolvedTerm::IntTerm(format!("_snap_{name}"))
            });
        }

        // Check whether `name` exists with a non-ok status already reported
        // above to avoid adding a duplicate `E_ANNEAL_HINT_UNKNOWN_LOCAL`.
        if !self.site.in_scope_locals.iter().any(|l| l.name == name) {
            self.errors.push(Diagnostic::new(
                "E_ANNEAL_HINT_UNKNOWN_LOCAL",
                span,
                format!("unknown local or snapshot `{name}` at this hint anchor"),
            ));
        }
        None
    }

    fn prop_from_resolved(&self, res: Option<ResolvedTerm>) -> String {
        match res {
            Some(ResolvedTerm::Prop(t)) => t,
            Some(ResolvedTerm::BoolTerm(t)) => format!("({t} = true)"),
            _ => "False".into(),
        }
    }

    fn lower_prop(&mut self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::Bool(true) => "True".into(),
            ExprKind::Bool(false) => "False".into(),
            ExprKind::Ident(name) => {
                let res = self.resolve_local_or_snap(name, &[], "", ExpectKind::Bool, expr.span);
                self.prop_from_resolved(res)
            }
            ExprKind::Field(_, _) => {
                if let Some((base, fields, proj_str)) = extract_field_chain(expr) {
                    let res = self.resolve_local_or_snap(
                        &base,
                        &fields,
                        &proj_str,
                        ExpectKind::Bool,
                        expr.span,
                    );
                    self.prop_from_resolved(res)
                } else {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                        expr.span,
                        "unsupported field access in proof hint",
                    ));
                    "False".into()
                }
            }
            ExprKind::Deref(inner) => {
                if let Some(term) = self.lower_deref(inner, ExpectKind::Bool, expr.span) {
                    format!("({term} = true)")
                } else {
                    "False".into()
                }
            }
            ExprKind::Old(inner) => {
                if self.in_old {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_NESTED_OLD",
                        expr.span,
                        "`old(...)` cannot be nested",
                    ));
                    return "False".into();
                }
                let prev = self.in_old;
                self.in_old = true;
                let res = self.lower_prop(inner);
                self.in_old = prev;
                res
            }
            ExprKind::Unary(UnOp::Not, inner) => {
                let p = self.lower_prop(inner);
                format!("(¬ ({p}))")
            }
            ExprKind::Binary(op, lhs, rhs) => match op {
                BinOp::And => format!("({} ∧ {})", self.lower_prop(lhs), self.lower_prop(rhs)),
                BinOp::Or => format!("({} ∨ {})", self.lower_prop(lhs), self.lower_prop(rhs)),
                BinOp::Implies => {
                    format!("({} → {})", self.lower_prop(lhs), self.lower_prop(rhs))
                }
                BinOp::Iff => format!("({} ↔ {})", self.lower_prop(lhs), self.lower_prop(rhs)),
                BinOp::Eq | BinOp::Ne => {
                    let lean_op = if *op == BinOp::Eq { "=" } else { "≠" };
                    if self.infer_is_bool(lhs) || self.infer_is_bool(rhs) {
                        let a = self.lower_prop(lhs);
                        let b = self.lower_prop(rhs);
                        if *op == BinOp::Eq {
                            format!("(({a}) ↔ ({b}))")
                        } else {
                            format!("(¬ (({a}) ↔ ({b})))")
                        }
                    } else {
                        let a = self.lower_int(lhs);
                        let b = self.lower_int(rhs);
                        format!("(({a}) {lean_op} ({b}))")
                    }
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let lean_op = match op {
                        BinOp::Lt => "<",
                        BinOp::Le => "≤",
                        BinOp::Gt => ">",
                        BinOp::Ge => "≥",
                        _ => unreachable!(),
                    };
                    let a = self.lower_int(lhs);
                    let b = self.lower_int(rhs);
                    format!("(({a}) {lean_op} ({b}))")
                }
                _ => {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_TYPE_MISMATCH",
                        expr.span,
                        "expected a boolean predicate in proof hint",
                    ));
                    "False".into()
                }
            },
            ExprKind::Paren(inner) | ExprKind::Math(inner) | ExprKind::Model(inner) => {
                self.lower_prop(inner)
            }
            ExprKind::Let(lb, body) => self.lower_let(lb, body, ExpectKind::Bool),
            ExprKind::If(cond, then_branch, else_branch) => {
                let c = self.lower_prop(cond);
                let t = self.lower_prop(then_branch);
                let e = self.lower_prop(else_branch);
                format!("((({c}) → ({t})) ∧ (¬ ({c}) → ({e})))")
            }
            ExprKind::Call(name, args) if self.helpers.contains_key(name) => self
                .lower_helper_call(name, args, ExpectKind::Bool, expr.span)
                .unwrap_or_else(|| "False".into()),
            ExprKind::Call(name, _)
                if name == "no_overflow_add"
                    || name == "no_overflow_sub"
                    || name == "no_overflow_mul"
                    || name == "no_overflow_neg"
                    || name == "no_overflow_div"
                    || name == "no_overflow_rem"
                    || name == "no_overflow_shl"
                    || name == "no_overflow_shr" =>
            {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                    expr.span,
                    format!("`{name}` is not supported in in-body proof hints"),
                ));
                "False".into()
            }
            ExprKind::Method(name, _, _) if name.starts_with("no_overflow_") => {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                    expr.span,
                    format!("`.{name}()` is not supported in in-body proof hints"),
                ));
                "False".into()
            }
            ExprKind::Index(..) => {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                    expr.span,
                    "indexing expressions (`e[i]`) are not supported in in-body proof hints",
                ));
                "False".into()
            }
            _ => {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    expr.span,
                    "expected a boolean predicate in proof hint",
                ));
                "False".into()
            }
        }
    }

    fn lower_helper_call(
        &mut self,
        name: &str,
        args: &[Expr],
        expected_ret: ExpectKind,
        span: Span,
    ) -> Option<String> {
        let sig = &self.helpers[name];
        if args.len() != sig.params.len() {
            self.errors.push(Diagnostic::new(
                "E_ANNEAL_SPEC_ARITY",
                span,
                format!(
                    "helper `{name}` expects {} argument(s), got {}",
                    sig.params.len(),
                    args.len()
                ),
            ));
            return None;
        }
        let ret_ok = match expected_ret {
            ExpectKind::Bool => sig.ret == Ty::Bool,
            ExpectKind::Int => matches!(sig.ret, Ty::Int(_) | Ty::Math),
        };
        if !ret_ok {
            self.errors.push(Diagnostic::new(
                "E_ANNEAL_SPEC_TYPE_MISMATCH",
                span,
                format!(
                    "helper `{name}` returns `{}`, which does not match hint context",
                    sig.ret.describe()
                ),
            ));
            return None;
        }
        let mut lowered_args = Vec::with_capacity(args.len());
        for (arg, &param_ty) in args.iter().zip(&sig.params) {
            match param_ty {
                Ty::Bool => lowered_args.push(format!("({})", self.lower_prop(arg))),
                Ty::Int(_) | Ty::Math => lowered_args.push(format!("({})", self.lower_int(arg))),
                _ => {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_TYPE_MISMATCH",
                        arg.span,
                        format!(
                            "helper `{name}` parameter type `{}` is unsupported in proof hints",
                            param_ty.describe()
                        ),
                    ));
                    return None;
                }
            }
        }
        if lowered_args.is_empty() {
            Some(sig.lean_name.clone())
        } else {
            Some(format!("({} {})", sig.lean_name, lowered_args.join(" ")))
        }
    }

    fn lower_let(
        &mut self,
        lb: &crate::ast::LetBinding,
        body: &Expr,
        body_kind: ExpectKind,
    ) -> String {
        let init_is_b = self.infer_is_bool(&lb.init);
        let (is_b, init_t) = match lb.ty {
            Some(Ty::Bool) => (true, self.lower_prop(&lb.init)),
            Some(Ty::Int(_) | Ty::Math) => {
                let before = self.errors.len();
                let t = self.lower_int(&lb.init);
                if init_is_b && self.errors.len() == before {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_TYPE_MISMATCH",
                        lb.init.span,
                        "let-binding initializer does not match integer type annotation",
                    ));
                }
                (false, t)
            }
            Some(other) => {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    lb.name_span,
                    format!("unsupported type `{}` in proof-hint `let` binding", other.describe()),
                ));
                (false, "(0 : Int)".into())
            }
            None => {
                let t =
                    if init_is_b { self.lower_prop(&lb.init) } else { self.lower_int(&lb.init) };
                (init_is_b, t)
            }
        };
        let lid = self.next_let_id;
        self.next_let_id += 1;
        let sanitized: String = lb
            .name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
            .collect();
        let bname = format!("_hlet_{lid}_{sanitized}");
        let kind = if is_b { ExpectKind::Bool } else { ExpectKind::Int };
        let prev = self.local_binders.insert(lb.name.clone(), (bname.clone(), kind));
        let body_t = match body_kind {
            ExpectKind::Bool => self.lower_prop(body),
            ExpectKind::Int => self.lower_int(body),
        };
        match prev {
            Some(old) => {
                self.local_binders.insert(lb.name.clone(), old);
            }
            None => {
                self.local_binders.remove(&lb.name);
            }
        }
        let l_ty = if is_b { "Prop" } else { "Int" };
        format!("(let {bname} : {l_ty} := {init_t}; {body_t})")
    }

    fn lower_int(&mut self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::Paren(inner) | ExprKind::Math(inner) | ExprKind::Model(inner) => {
                self.lower_int(inner)
            }
            ExprKind::Let(lb, body) => self.lower_let(lb, body, ExpectKind::Int),
            ExprKind::Unary(UnOp::Neg, inner) => {
                if let ExprKind::Int(mag, suffix) = &inner.kind {
                    if let Some(t) = suffix {
                        let (lo, _) = t.range();
                        if !t.signed && *mag != 0 {
                            self.errors.push(Diagnostic::new(
                                "E_ANNEAL_SPEC_LITERAL_RANGE",
                                expr.span,
                                format!(
                                    "cannot apply unary `-` to unsigned `{}` literal",
                                    t.rust_name()
                                ),
                            ));
                        } else if *mag > lo.unsigned_abs() {
                            self.errors.push(Diagnostic::new(
                                "E_ANNEAL_SPEC_LITERAL_RANGE",
                                expr.span,
                                format!("integer literal out of range for `{}`", t.rust_name()),
                            ));
                        }
                    }
                    if *mag == 0 {
                        "(0 : Int)".into()
                    } else {
                        format!("(Int.neg {mag})")
                    }
                } else {
                    format!("(-({}))", self.lower_int(inner))
                }
            }
            ExprKind::Int(mag, suffix) => {
                if let Some(t) = suffix {
                    let (_, hi) = t.range();
                    if *mag > hi {
                        self.errors.push(Diagnostic::new(
                            "E_ANNEAL_SPEC_LITERAL_RANGE",
                            expr.span,
                            format!("integer literal out of range for `{}`", t.rust_name()),
                        ));
                    }
                }
                format!("({mag} : Int)")
            }
            ExprKind::IntConst(t, c) => {
                let (lo, hi) = t.range();
                match c {
                    IntConst::Min => {
                        if lo < 0 {
                            format!("(Int.neg {})", lo.unsigned_abs())
                        } else {
                            "(0 : Int)".into()
                        }
                    }
                    IntConst::Max => format!("({hi} : Int)"),
                    IntConst::Bits => format!("({} : Int)", t.bits),
                }
            }
            ExprKind::Ident(name) => {
                match self.resolve_local_or_snap(name, &[], "", ExpectKind::Int, expr.span) {
                    Some(ResolvedTerm::IntTerm(t)) => t,
                    _ => "(0 : Int)".into(),
                }
            }
            ExprKind::Field(_, _) => {
                if let Some((base, fields, proj_str)) = extract_field_chain(expr) {
                    match self.resolve_local_or_snap(
                        &base,
                        &fields,
                        &proj_str,
                        ExpectKind::Int,
                        expr.span,
                    ) {
                        Some(ResolvedTerm::IntTerm(t)) => t,
                        _ => "(0 : Int)".into(),
                    }
                } else {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                        expr.span,
                        "unsupported field access in proof hint",
                    ));
                    "(0 : Int)".into()
                }
            }
            ExprKind::Deref(inner) => self
                .lower_deref(inner, ExpectKind::Int, expr.span)
                .unwrap_or_else(|| "(0 : Int)".into()),
            ExprKind::Old(inner) => {
                if self.in_old {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_NESTED_OLD",
                        expr.span,
                        "`old(...)` cannot be nested",
                    ));
                    return "(0 : Int)".into();
                }
                let prev = self.in_old;
                self.in_old = true;
                let res = self.lower_int(inner);
                self.in_old = prev;
                res
            }
            ExprKind::Cast(inner, it) => {
                let inner_t = self.lower_int(inner);
                let modulus = if it.bits == 128 {
                    "340282366920938463463374607431768211456".to_owned()
                } else {
                    (1u128 << it.bits).to_string()
                };
                if it.signed {
                    let half = 1u128 << (it.bits - 1);
                    format!(
                        "(Trusted.MirSemantics.intEmod (({inner_t}) + {half}) {modulus} - {half})"
                    )
                } else {
                    format!("(Trusted.MirSemantics.intEmod ({inner_t}) {modulus})")
                }
            }
            ExprKind::Method(m, recv, args) if m == "abs_diff" && args.len() == 1 => {
                let a = self.lower_int(recv);
                let b = self.lower_int(&args[0]);
                format!("(Int.ofNat (Int.natAbs (({a}) - ({b}))))")
            }
            ExprKind::Method(m, recv, args) if m == "len" && args.is_empty() => {
                let ExprKind::Ident(name) = &recv.kind else {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                        expr.span,
                        "`.len()` is only supported directly on slice locals in Wave 1 hints",
                    ));
                    return "(0 : Int)".into();
                };
                if self.local_binders.contains_key(name) {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_SPEC_TYPE_MISMATCH",
                        recv.span,
                        format!("cannot call `.len()` on scalar binding `{name}`"),
                    ));
                    return "(0 : Int)".into();
                }
                let Some(loc) = self.lookup_in_scope(name, recv.span) else {
                    if !self.site.in_scope_locals.iter().any(|l| l.name == *name) {
                        let (code, msg) = if find_snapshot(self.snapshots, name).is_some() {
                            (
                                "E_ANNEAL_SPEC_TYPE_MISMATCH",
                                format!("cannot call `.len()` on scalar snapshot `{name}`"),
                            )
                        } else {
                            (
                                "E_ANNEAL_HINT_UNKNOWN_LOCAL",
                                format!("unknown local `{name}` in `.len()` call"),
                            )
                        };
                        self.errors.push(Diagnostic::new(code, recv.span, msg));
                    }
                    return "(0 : Int)".into();
                };
                let InScopeLocalStatus::Ok {
                    local_id,
                    ty_index,
                    is_arg,
                    arg_projection,
                    init_state,
                    ..
                } = &loc.status
                else {
                    return "(0 : Int)".into();
                };
                let mut needs_deref = false;
                if let Some(cfg) = self.body_cfg {
                    if let Some(ty) = cfg.local_tys.get(*ty_index as usize) {
                        match ty {
                            CaptureLocalTy::SizedSeq => needs_deref = false,
                            CaptureLocalTy::Ptr(inner)
                                if matches!(inner.as_ref(), CaptureLocalTy::UnsizedSlice) =>
                            {
                                needs_deref = false;
                            }
                            CaptureLocalTy::Ptr(inner)
                                if matches!(inner.as_ref(), CaptureLocalTy::SizedSeq) =>
                            {
                                needs_deref = true;
                            }
                            _ => {
                                self.errors.push(Diagnostic::new(
                                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                                    recv.span,
                                    format!(
                                        "`.len()` receiver `{name}` is not a slice, str, Vec, or \
                                         array local"
                                    ),
                                ));
                                return "(0 : Int)".into();
                            }
                        }
                    }
                }
                if self.in_old {
                    if !is_arg {
                        self.errors.push(Diagnostic::new(
                            "E_ANNEAL_OLD_NON_PARAM_LOCAL",
                            recv.span,
                            format!("`old({name})` refers to non-parameter local `{name}`"),
                        ));
                        return "(0 : Int)".into();
                    }
                    let (param_local, fields) = match arg_projection {
                        Some(ap) => (ap.param_local, ap.fields.clone()),
                        None => (*local_id, Vec::new()),
                    };
                    let r = if needs_deref {
                        HintPlaceRead::OldArgDerefSliceLen {
                            param_local,
                            local_id: *local_id,
                            fields,
                        }
                    } else {
                        HintPlaceRead::OldArgSliceLen { param_local, fields }
                    };
                    let b = r.binder_name();
                    self.reads.insert(r);
                    return b;
                }
                if matches!(
                    init_state,
                    LocalInitState::MaybeUninit | LocalInitState::PartiallyUninit
                ) {
                    self.errors.push(Diagnostic::new(
                        "E_ANNEAL_HINT_MAYBE_UNINIT",
                        recv.span,
                        format!("local `{name}` may be uninitialized at this hint anchor"),
                    ));
                    return "(0 : Int)".into();
                }
                let r = if needs_deref {
                    HintPlaceRead::DerefSliceLen { local_id: *local_id }
                } else {
                    HintPlaceRead::SliceLen { local_id: *local_id }
                };
                let b = r.binder_name();
                self.reads.insert(r);
                b
            }
            ExprKind::Binary(op, lhs, rhs) => {
                let a = self.lower_int(lhs);
                let b = self.lower_int(rhs);
                match op {
                    BinOp::Add => format!("(({a}) + ({b}))"),
                    BinOp::Sub => format!("(({a}) - ({b}))"),
                    BinOp::Mul => format!("(({a}) * ({b}))"),
                    BinOp::Div => format!("(Trusted.MirSemantics.intTdiv ({a}) ({b}))"),
                    BinOp::Rem => format!("(Trusted.MirSemantics.intTmod ({a}) ({b}))"),
                    _ => {
                        self.errors.push(Diagnostic::new(
                            "E_ANNEAL_SPEC_TYPE_MISMATCH",
                            expr.span,
                            "expected an integer expression in proof hint",
                        ));
                        "(0 : Int)".into()
                    }
                }
            }
            ExprKind::Call(name, args) if name == "math" && args.len() == 1 => {
                self.lower_int(&args[0])
            }
            ExprKind::Call(name, args) if self.helpers.contains_key(name) => self
                .lower_helper_call(name, args, ExpectKind::Int, expr.span)
                .unwrap_or_else(|| "(0 : Int)".into()),
            ExprKind::Call(name, _) if name == "abs_diff" => {
                self.errors.push(
                    Diagnostic::new(
                        "E_ANNEAL_USE_METHOD_SYNTAX",
                        expr.span,
                        "free-function `abs_diff(...)` has been removed; use method syntax \
                         `a.abs_diff(b)`",
                    )
                    .help("rewrite as `a.abs_diff(b)`"),
                );
                "(0 : Int)".into()
            }
            ExprKind::Call(name, _) | ExprKind::Method(name, _, _)
                if crate::check::METHOD_ARITH_INTRINSICS.contains(&name.as_str())
                    && name != "abs_diff" =>
            {
                self.errors.push(
                    Diagnostic::new(
                        "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                        expr.span,
                        format!("`{name}` is not supported in in-body proof hints"),
                    )
                    .help("use unbounded `math(...)` arithmetic or `a.abs_diff(b)` in hints"),
                );
                "(0 : Int)".into()
            }
            ExprKind::Index(..) => {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                    expr.span,
                    "indexing expressions (`e[i]`) are not supported in in-body proof hints",
                ));
                "(0 : Int)".into()
            }
            _ => {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    expr.span,
                    "expected an integer expression in proof hint",
                ));
                "(0 : Int)".into()
            }
        }
    }

    fn lower_deref(&mut self, inner: &Expr, kind: ExpectKind, span: Span) -> Option<String> {
        let ExprKind::Ident(name) = &inner.kind else {
            self.errors.push(Diagnostic::new(
                "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
                span,
                "dereference in proof hints supports `*ident` / `old(*param)`",
            ));
            return None;
        };
        if self.local_binders.contains_key(name) {
            self.errors.push(Diagnostic::new(
                "E_ANNEAL_SPEC_TYPE_MISMATCH",
                inner.span,
                format!("cannot dereference scalar binding `{name}`"),
            ));
            return None;
        }
        let Some(loc) = self.lookup_in_scope(name, inner.span) else {
            if !self.site.in_scope_locals.iter().any(|l| l.name == *name) {
                let (code, msg) = if find_snapshot(self.snapshots, name).is_some() {
                    (
                        "E_ANNEAL_SPEC_TYPE_MISMATCH",
                        format!("cannot dereference scalar snapshot `{name}`"),
                    )
                } else {
                    (
                        "E_ANNEAL_HINT_UNKNOWN_LOCAL",
                        format!("unknown local `{name}` in `*` dereference"),
                    )
                };
                self.errors.push(Diagnostic::new(code, inner.span, msg));
            }
            return None;
        };
        match self.mir_local_ty_kind(loc, &[], true) {
            MirLocalTyKind::Known(known_kind) if known_kind != kind => {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    span,
                    format!(
                        "`*{name}` has the wrong pointee type (expected {})",
                        if kind == ExpectKind::Bool { "`bool`" } else { "integer" }
                    ),
                ));
                return None;
            }
            MirLocalTyKind::Incompatible => {
                self.errors.push(Diagnostic::new(
                    "E_ANNEAL_SPEC_TYPE_MISMATCH",
                    span,
                    format!(
                        "`*{name}` is not a pointer to a scalar {} value",
                        if kind == ExpectKind::Bool { "`bool`" } else { "integer" }
                    ),
                ));
                return None;
            }
            _ => {}
        }
        let InScopeLocalStatus::Ok { local_id, is_arg, arg_projection, init_state, .. } =
            &loc.status
        else {
            return None;
        };
        if self.in_old {
            if !is_arg {
                self.errors.push(
                    Diagnostic::new(
                        "E_ANNEAL_OLD_NON_PARAM_LOCAL",
                        inner.span,
                        format!("`old(*{name})` refers to non-parameter local `{name}`"),
                    )
                    .help(format!(
                        "use `anneal::snapshot!({name}0 = *{name});` before the loop to capture \
                         an intermediate value"
                    )),
                );
                return None;
            }
            let (param_local, fields) = match arg_projection {
                Some(ap) => (ap.param_local, ap.fields.clone()),
                None => (*local_id, Vec::new()),
            };
            let r = match kind {
                ExpectKind::Int => {
                    HintPlaceRead::OldArgDerefInt { param_local, local_id: *local_id, fields }
                }
                ExpectKind::Bool => {
                    HintPlaceRead::OldArgDerefBool { param_local, local_id: *local_id, fields }
                }
            };
            let b = r.binder_name();
            self.reads.insert(r);
            return Some(b);
        }
        if matches!(init_state, LocalInitState::MaybeUninit | LocalInitState::PartiallyUninit) {
            self.errors.push(Diagnostic::new(
                "E_ANNEAL_HINT_MAYBE_UNINIT",
                inner.span,
                format!("local `{name}` may be uninitialized or moved at this hint anchor"),
            ));
            return None;
        }
        let r = match kind {
            ExpectKind::Int => HintPlaceRead::LocalDerefInt { local_id: *local_id },
            ExpectKind::Bool => HintPlaceRead::LocalDerefBool { local_id: *local_id },
        };
        let b = r.binder_name();
        self.reads.insert(r);
        Some(b)
    }

    /// Wraps `inner_prop` in nested `hintWithSome` backstops for every place
    /// referenced in this hint so any `none` yields `False`.
    fn wrap_prop(&self, mut inner_prop: String) -> String {
        for r in self.reads.iter().rev() {
            let opt = r.lean_option_expr();
            let b = r.binder_name();
            inner_prop = format!("hintWithSome ({opt}) (fun {b} => {inner_prop})");
        }
        inner_prop
    }
}

fn collect_calls_in_hint_body(body: &HintBody, out: &mut Vec<String>) {
    match body {
        HintBody::LoopInvariant { pred, decreases, .. } => {
            if let Some(e) = pred {
                crate::check::calls_in(e, out);
            }
            if let Some(exprs) = decreases {
                for e in exprs {
                    crate::check::calls_in(e, out);
                }
            }
        }
        HintBody::ProofAssert { pred, sub_hints, .. } => {
            crate::check::calls_in(pred, out);
            for sh in sub_hints {
                collect_calls_in_hint_body(&sh.body, out);
            }
        }
        HintBody::Snapshot { expr, .. } => {
            crate::check::calls_in(expr, out);
        }
    }
}

/// Extracts `txt[lo..hi]` preceded by whitespace/newline padding so that
/// `proc_macro2` spans match `(line, column)` offsets in `txt`.
fn slice_with_line_col_padding(txt: &str, lo: usize, hi: usize) -> String {
    let mut padded = String::with_capacity(hi);
    for ch in txt[..lo].chars() {
        padded.push(if ch == '\n' { '\n' } else { ' ' });
    }
    padded.push_str(&txt[lo..hi]);
    padded
}

/// Collects helper names referenced by hints inside `selected_bodies` so
/// hint-only `#[anneal::pure]` helpers are lowered locally into `Hints.lean`
/// (`namespace Hints` or `namespace Proof.Hints.«crate».«claim»`) and never
/// enter `Spec.lean`.
pub(crate) fn collect_hint_helper_calls(
    sources: &[Source],
    table: &HintSiteTable,
    hint_cfg: &HintCheckConfig,
    expanded_specs: Option<&ExpandedHintsTable>,
    selected_bodies: &BTreeSet<String>,
    out: &mut Vec<String>,
) {
    for site in table.sites() {
        if !selected_bodies.contains(&site.body) {
            continue;
        }
        let Some(verb) = hint_cfg.resolve_verb(&site.macro_path) else {
            continue;
        };
        let slice = if site.expansion_depth > 1 {
            let Some(exp) = expanded_specs else { continue };
            let ek = (
                site.body.clone(),
                (site.call_site.file.clone(), site.call_site.lo, site.call_site.hi),
                (
                    site.hint_invocation_span.file.clone(),
                    site.hint_invocation_span.lo,
                    site.hint_invocation_span.hi,
                ),
                site.macro_ordinal,
            );
            let Some(t) = exp.entries.get(&ek) else { continue };
            t.clone()
        } else {
            let Some(src_idx) = find_source_for_file(sources, &site.call_site.file) else {
                continue;
            };
            let txt = &sources[src_idx].text;
            let lo = site.call_site.lo as usize;
            let hi = site.call_site.hi as usize;
            if hi > txt.len() || lo > hi || !txt.is_char_boundary(lo) || !txt.is_char_boundary(hi) {
                continue;
            }
            slice_with_line_col_padding(txt, lo, hi)
        };
        if let Ok(parsed) = parse_hint_invocation_slice_with_cfg(&slice, verb, hint_cfg) {
            collect_calls_in_hint_body(&parsed.body, out);
        }
    }
}

fn extract_field_chain(mut expr: &Expr) -> Option<(String, Vec<u32>, String)> {
    let mut rev_fields = Vec::new();
    while let ExprKind::Field(base, name) = &expr.kind {
        let idx: u32 = name.parse().ok()?;
        rev_fields.push(idx);
        expr = base;
    }
    if rev_fields.is_empty() {
        return None;
    }
    let ExprKind::Ident(root) = &expr.kind else {
        return None;
    };
    rev_fields.reverse();
    let proj_str: String = rev_fields.iter().map(|i| format!(".{i}")).collect();
    Some((root.clone(), rev_fields, proj_str))
}

#[derive(Clone)]
struct AnchorHint {
    src_idx: usize,
    site: HintSite,
    order: usize,
    parsed: ParsedHint,
}

fn push_body_err(errors: &mut Vec<(usize, Diagnostic)>, file: usize, diag: Diagnostic) {
    errors.push((file, diag));
}

fn push_ctx_errors(
    errors: &mut Vec<(usize, Diagnostic)>,
    file: usize,
    ctx_errs: &mut Vec<Diagnostic>,
) {
    for d in ctx_errs.drain(..) {
        errors.push((file, d));
    }
}

/// Lowers all hints in `table` to deterministic `Hints.lean` source text.
#[allow(clippy::too_many_arguments)]
pub fn lower_hints_lean(
    sources: &[Source],
    table: &HintSiteTable,
    cfgs: &BTreeMap<String, BodyCfg>,
    hint_cfg: &HintCheckConfig,
    expanded_specs: Option<&ExpandedHintsTable>,
    spec_import_module: &str,
    hints_namespace: &str,
    is_module: bool,
    helpers: &BTreeMap<String, HelperSig>,
    hint_local_helpers_lean: &str,
    _fns: &[SpecFn],
    selected_bodies: Option<&BTreeSet<String>>,
) -> Result<String, Vec<(usize, Diagnostic)>> {
    let mut errors: Vec<(usize, Diagnostic)> = Vec::new();

    // 1. Validate macro-generated expansion groups & ordinals.
    let mut macro_groups: BTreeMap<GroupKey, Vec<&HintSite>> = BTreeMap::new();
    for site in table.sites() {
        if let Some(sel) = selected_bodies {
            if !sel.contains(&site.body) {
                continue;
            }
        }
        if site.expansion_depth > 1 {
            let err_file = find_source_for_file(sources, &site.call_site.file).unwrap_or(0);
            if expanded_specs.is_none() {
                push_body_err(
                    &mut errors,
                    err_file,
                    Diagnostic::new(
                        "E_ANNEAL_MACRO_GENERATED_HINT_NEEDS_EXPAND",
                        Span::call_site(),
                        format!(
                            "macro-generated hint at `{}::bb{}[{}]` (`expansion_depth = {}`) \
                             requires `--expanded-specs`",
                            site.body, site.block, site.stmt, site.expansion_depth
                        ),
                    ),
                );
                continue;
            }
            let gk = (
                site.body.clone(),
                (site.call_site.file.clone(), site.call_site.lo, site.call_site.hi),
                (
                    site.hint_invocation_span.file.clone(),
                    site.hint_invocation_span.lo,
                    site.hint_invocation_span.hi,
                ),
            );
            macro_groups.entry(gk).or_default().push(site);
        }
    }
    if let Some(exp) = expanded_specs {
        for (gk, sites) in &macro_groups {
            let err_file = find_source_for_file(sources, &gk.1 .0).unwrap_or(0);
            let exp_cnt = exp.group_counts.get(gk).copied().unwrap_or(0);
            if exp_cnt != sites.len() {
                push_body_err(
                    &mut errors,
                    err_file,
                    Diagnostic::new(
                        "E_ANNEAL_MACRO_HINT_ORDINAL_MISMATCH",
                        Span::call_site(),
                        format!(
                            "macro hint ordinal count mismatch for `{}`: mir_span_map has {}, \
                             expanded_specs has {}",
                            gk.0,
                            sites.len(),
                            exp_cnt
                        ),
                    ),
                );
            }
        }
        for (gk, &exp_cnt) in &exp.group_counts {
            if macro_groups.contains_key(gk) {
                continue;
            }
            if let Some(sel) = selected_bodies {
                if !sel.contains(&gk.0) {
                    continue;
                }
            }
            let err_file = find_source_for_file(sources, &gk.1 .0).unwrap_or(0);
            let site_cnt = macro_groups.get(gk).map_or(0, Vec::len);
            if site_cnt != exp_cnt {
                push_body_err(
                    &mut errors,
                    err_file,
                    Diagnostic::new(
                        "E_ANNEAL_MACRO_HINT_ORDINAL_MISMATCH",
                        Span::call_site(),
                        format!(
                            "macro hint ordinal count mismatch for `{}`: mir_span_map has {}, \
                             expanded_specs has {}",
                            gk.0, site_cnt, exp_cnt
                        ),
                    ),
                );
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // 2. Parse each selected site into an AnchorHint, grouped by body.
    let mut by_body: BTreeMap<String, Vec<AnchorHint>> = BTreeMap::new();
    for (order, site) in table.sites().iter().enumerate() {
        if let Some(sel) = selected_bodies {
            if !sel.contains(&site.body) {
                continue;
            }
        }
        let mapped_file = find_source_for_file(sources, &site.call_site.file);
        let err_file = mapped_file.unwrap_or(0);
        let Some(verb) = hint_cfg.resolve_verb(&site.macro_path) else {
            push_body_err(
                &mut errors,
                err_file,
                Diagnostic::new(
                    "E_ANNEAL_UNKNOWN_HINT_MACRO",
                    Span::call_site(),
                    format!(
                        "cannot resolve hint macro `{}` to a known verb (`loop_invariant`, \
                         `proof_assert`, `snapshot`); pass `--hint-marker-verb` if using a \
                         custom path",
                        site.macro_path
                    ),
                ),
            );
            continue;
        };
        let slice = if site.expansion_depth > 1 {
            let exp = expanded_specs.expect("checked above");
            let ek = (
                site.body.clone(),
                (site.call_site.file.clone(), site.call_site.lo, site.call_site.hi),
                (
                    site.hint_invocation_span.file.clone(),
                    site.hint_invocation_span.lo,
                    site.hint_invocation_span.hi,
                ),
                site.macro_ordinal,
            );
            let Some(tokens) = exp.entries.get(&ek) else {
                push_body_err(
                    &mut errors,
                    err_file,
                    Diagnostic::new(
                        "E_ANNEAL_MACRO_HINT_ORDINAL_MISMATCH",
                        Span::call_site(),
                        format!(
                            "missing expanded hint entry for `{}` ordinal {}",
                            site.body, site.macro_ordinal
                        ),
                    ),
                );
                continue;
            };
            tokens.clone()
        } else {
            let Some(src_idx) = mapped_file else {
                push_body_err(
                    &mut errors,
                    0,
                    Diagnostic::new(
                        "E_ANNEAL_INVALID_HINT_SPAN_MAP",
                        Span::call_site(),
                        format!(
                            "cannot map hint file `{}` to any input source",
                            site.call_site.file
                        ),
                    ),
                );
                continue;
            };
            let txt = &sources[src_idx].text;
            let lo = site.call_site.lo as usize;
            let hi = site.call_site.hi as usize;
            if hi > txt.len() || lo > hi || !txt.is_char_boundary(lo) || !txt.is_char_boundary(hi) {
                push_body_err(
                    &mut errors,
                    src_idx,
                    Diagnostic::new(
                        "E_ANNEAL_SPEC_SYNTAX",
                        Span::call_site(),
                        format!(
                            "hint span {}..{} is out of bounds for `{}`",
                            lo, hi, sources[src_idx].label
                        ),
                    ),
                );
                continue;
            }
            slice_with_line_col_padding(txt, lo, hi)
        };
        match parse_hint_invocation_slice_with_cfg(&slice, verb, hint_cfg) {
            Ok(parsed) => {
                by_body.entry(site.body.clone()).or_default().push(AnchorHint {
                    src_idx: err_file,
                    site: site.clone(),
                    order,
                    parsed,
                });
            }
            Err(d) => push_body_err(&mut errors, err_file, d),
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // 3. Emit prelude + imports + body definitions.
    let mut lean = String::new();
    lean.push_str(
        "-- Copyright 2026 The Fuchsia Authors\n\
         --\n\
         -- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0\n\
         -- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT\n\
         -- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.\n\
         -- This file may not be copied, modified, or distributed except according to\n\
         -- those terms.\n\n",
    );
    if is_module {
        lean.push_str("module\n");
        lean.push_str("prelude\n");
        lean.push_str("public import Trusted.MirSemantics\n");
        lean.push_str("public import Anneal.LoopInvV2\n");
        lean.push_str(&format!("public import {spec_import_module}\n\n"));
        lean.push_str("@[expose] public section\n\n");
    } else {
        lean.push_str("prelude\n");
        lean.push_str("import Trusted.MirSemantics\n");
        lean.push_str("import Anneal.LoopInvV2\n");
        lean.push_str(&format!("import {spec_import_module}\n\n"));
    }
    lean.push_str(&format!("namespace {hints_namespace}\n\n"));
    lean.push_str("open Trusted.MirAst Trusted.MirSemantics Anneal.LoopInvV2\n\n");
    lean.push_str(HINTS_PREAMBLE_HELPERS);
    if !hint_local_helpers_lean.is_empty() {
        lean.push_str(hint_local_helpers_lean);
    }

    for (body_idx, (body_name, mut hints)) in by_body.into_iter().enumerate() {
        let Some(body_cfg) = cfgs.get(&body_name) else {
            for h in &hints {
                push_body_err(
                    &mut errors,
                    h.src_idx,
                    Diagnostic::new(
                        "E_ANNEAL_MISSING_CAPTURE_CFG",
                        h.parsed.span,
                        format!(
                            "capture JSON contains no MIR CFG for hinted body `{body_name}`; \
                             cannot validate loop membership, duplicate `decreases:`, or \
                             snapshot dominance"
                        ),
                    )
                    .help(
                        "pass the matching `--capture-json` containing this body's CFG alongside \
                         `--hint-span-map`",
                    ),
                );
            }
            continue;
        };
        let dom = Some(BodyDom::compute(body_cfg));
        let body_cfg = Some(body_cfg);
        if let Some(d) = &dom {
            hints.sort_by_key(|h| d.rpo_key(h.site.block, h.site.stmt, h.order));
        } else {
            hints.sort_by_key(|h| (h.site.block, h.site.stmt, h.order));
        }

        // Validate loop SCC membership and duplicate `decreases:` per header.
        let mut decreases_by_header: BTreeMap<usize, Span> = BTreeMap::new();
        let mut snapshots: Vec<SnapshotDecl> = Vec::new();

        for h in &hints {
            if h.parsed.verb == HintVerb::LoopInvariant {
                if let Some(d) = &dom {
                    if !d.is_in_loop(h.site.block) {
                        push_body_err(
                            &mut errors,
                            h.src_idx,
                            Diagnostic::new(
                                "E_ANNEAL_INVARIANT_OUTSIDE_LOOP",
                                h.parsed.span,
                                format!(
                                    "`loop_invariant!` at bb{}[{}] is outside any natural loop",
                                    h.site.block, h.site.stmt
                                ),
                            )
                            .help("use `anneal::proof_assert!(...)` for non-loop checkpoints"),
                        );
                    } else if matches!(
                        &h.parsed.body,
                        HintBody::LoopInvariant { decreases: Some(_), .. }
                    ) {
                        if let Some(hdr) = d.innermost_loop_header(h.site.block) {
                            if decreases_by_header.insert(hdr, h.parsed.span).is_some() {
                                push_body_err(
                                    &mut errors,
                                    h.src_idx,
                                    Diagnostic::new(
                                        "E_ANNEAL_DUPLICATE_DECREASES",
                                        h.parsed.span,
                                        "a loop may carry at most one `decreases:` measure",
                                    ),
                                );
                            }
                        }
                    }
                }
            }
        }

        // Collect & lower snapshots in RPO/declaration order (rejecting
        // reassignments and local shadowing).
        for h in &hints {
            if let HintBody::Snapshot { name, name_span, expr } = &h.parsed.body {
                if find_snapshot(&snapshots, name).is_some() {
                    push_body_err(
                        &mut errors,
                        h.src_idx,
                        Diagnostic::new(
                            "E_ANNEAL_SNAPSHOT_REASSIGN",
                            *name_span,
                            format!(
                                "snapshot `{name}` is assigned more than once; Wave 1 snapshots \
                                 are single-assignment"
                            ),
                        ),
                    );
                    continue;
                }
                if h.site.in_scope_locals.iter().any(|l| l.name == *name) {
                    push_body_err(
                        &mut errors,
                        h.src_idx,
                        Diagnostic::new(
                            "E_ANNEAL_SPEC_SHADOWING",
                            *name_span,
                            format!("snapshot `{name}` shadows an in-scope Rust local variable"),
                        )
                        .help(format!("rename the snapshot (for example `{name}_snap`)")),
                    );
                    continue;
                }
                let mut ctx = HintLowerCtx {
                    site: &h.site,
                    order: h.order,
                    dom: dom.as_ref(),
                    body_cfg,
                    snapshots: &snapshots,
                    helpers,
                    reads: BTreeSet::new(),
                    snap_deps: BTreeSet::new(),
                    local_binders: BTreeMap::new(),
                    next_let_id: 0,
                    in_old: false,
                    errors: Vec::new(),
                };
                let is_bool = ctx.infer_is_bool(expr);
                let inner_expr = if is_bool { ctx.lower_prop(expr) } else { ctx.lower_int(expr) };
                push_ctx_errors(&mut errors, h.src_idx, &mut ctx.errors);
                let deps = transitive_snap_deps(&snapshots, &ctx.snap_deps);
                let mut opt_term = format!("some ({inner_expr})");
                for r in ctx.reads.iter().rev() {
                    let o = r.lean_option_expr();
                    let b = r.binder_name();
                    opt_term = format!("Option.bind ({o}) (fun {b} => {opt_term})");
                }
                snapshots.push(SnapshotDecl {
                    name: name.clone(),
                    block: h.site.block,
                    stmt: h.site.stmt,
                    order: h.order,
                    deps,
                    lean_option_expr: opt_term,
                    is_bool,
                });
            }
        }

        lean.push_str(&format!(
            "\ndef body{body_idx}_id : String := \"{}\"\n",
            lean_escape_str(&body_name)
        ));

        for snap in &snapshots {
            let ret_ty = if snap.is_bool { "Option Prop" } else { "Option Int" };
            let val_ty = if snap.is_bool { "Prop" } else { "Int" };
            let (dep_params, dep_args) = format_snap_params(&snapshots, &snap.deps);
            lean.push_str(&format!(
                "\nnoncomputable def body{body_idx}_snap_{}_eval {dep_params}(_body__anneal : Body) \
                 (_frame__anneal : FrameState) (_q__anneal : Query) (_l__anneal : List LocalSlot) \
                 (_cm__anneal : CallerMemory) (_m__anneal : MemoryState) : {ret_ty} :=\n  {}\n",
                snap.name, snap.lean_option_expr
            ));
            let eq_prop = if snap.is_bool {
                format!("(_sv__anneal ↔ _snap_{})", snap.name)
            } else {
                format!("(_sv__anneal = _snap_{})", snap.name)
            };
            lean.push_str(&format!(
                "\nnoncomputable def body{body_idx}_snap_{}_checkpoint {dep_params}\
                 (_body__anneal : Body) (callers : List FrameState) (_frame__anneal : FrameState) \
                 (_q__anneal : Query) (_snap_{} : {val_ty}) (s : State) : Prop :=\n  \
                 hintStmtCheckpointV2 callers _frame__anneal {} {} \
                 (fun _l__anneal _cm__anneal _m__anneal => \
                 hintWithSome (body{body_idx}_snap_{}_eval {dep_args}_body__anneal _frame__anneal \
                 _q__anneal _l__anneal _cm__anneal _m__anneal) (fun _sv__anneal => {eq_prop})) s\n",
                snap.name, snap.name, snap.block, snap.stmt, snap.name
            ));
        }

        let mut cut_sites: Vec<(usize, usize)> = Vec::new();
        for (hint_idx, h) in hints.iter().enumerate() {
            let mut ctx = HintLowerCtx {
                site: &h.site,
                order: h.order,
                dom: dom.as_ref(),
                body_cfg,
                snapshots: &snapshots,
                helpers,
                reads: BTreeSet::new(),
                snap_deps: BTreeSet::new(),
                local_binders: BTreeMap::new(),
                next_let_id: 0,
                in_old: false,
                errors: Vec::new(),
            };
            match &h.parsed.body {
                HintBody::LoopInvariant { pred, lean: raw_lean, decreases } => {
                    cut_sites.push((h.site.block, h.site.stmt));
                    let pred_body = match (pred, raw_lean) {
                        (Some(p), None) => {
                            let lp = ctx.lower_prop(p);
                            ctx.wrap_prop(lp)
                        }
                        (None, Some(rl)) => {
                            if let Err(msg) = validate_raw_lean_expr(rl) {
                                push_body_err(
                                    &mut errors,
                                    h.src_idx,
                                    Diagnostic::new("E_ANNEAL_SPEC_SYNTAX", h.parsed.span, msg),
                                );
                                "False".into()
                            } else {
                                format!("(({rl}) _l__anneal _cm__anneal _m__anneal)")
                            }
                        }
                        // Standalone `loop_invariant!(decreases: R)` carries
                        // implicit loop invariant `True`.
                        (None, None) => "True".into(),
                        (Some(_), Some(_)) => {
                            push_body_err(
                                &mut errors,
                                h.src_idx,
                                Diagnostic::new(
                                    "E_ANNEAL_LOOP_INV_BOTH_RUST_AND_LEAN",
                                    h.parsed.span,
                                    "`loop_invariant!` cannot combine a Rust predicate with \
                                     `lean: \"...\"`",
                                ),
                            );
                            "False".into()
                        }
                    };
                    let t_deps = transitive_snap_deps(&snapshots, &ctx.snap_deps);
                    let (snap_params, snap_args) = format_snap_params(&snapshots, &t_deps);
                    lean.push_str(&format!(
                        "\nnoncomputable def body{body_idx}_hint{hint_idx}_pred {snap_params}\
                         (_body__anneal : Body) (_frame__anneal : FrameState) (_q__anneal : Query) \
                         (_l__anneal : List LocalSlot) (_cm__anneal : CallerMemory) \
                         (_m__anneal : MemoryState) : Prop :=\n  {pred_body}\n"
                    ));
                    lean.push_str(&format!(
                        "\nnoncomputable def body{body_idx}_hint{hint_idx}_checkpoint {snap_params}\
                         (_body__anneal : Body) (callers : List FrameState) \
                         (_frame__anneal : FrameState) (_q__anneal : Query) (s : State) : Prop :=\n  \
                         hintStmtCheckpointV2 callers _frame__anneal {} {} \
                         (body{body_idx}_hint{hint_idx}_pred {snap_args}_body__anneal \
                         _frame__anneal _q__anneal) s\n",
                        h.site.block, h.site.stmt
                    ));
                    if let Some(exprs) = decreases {
                        let mut rank_ctx = HintLowerCtx {
                            site: &h.site,
                            order: h.order,
                            dom: dom.as_ref(),
                            body_cfg,
                            snapshots: &snapshots,
                            helpers,
                            reads: BTreeSet::new(),
                            snap_deps: BTreeSet::new(),
                            local_binders: BTreeMap::new(),
                            next_let_id: 0,
                            in_old: false,
                            errors: Vec::new(),
                        };
                        let terms: Vec<String> =
                            exprs.iter().map(|e| rank_ctx.lower_int(e)).collect();
                        let nonneg_terms: Vec<String> =
                            terms.iter().map(|t| format!("(0 ≤ ({t}))")).collect();
                        let valid_body = rank_ctx.wrap_prop(nonneg_terms.join(" ∧ "));
                        // Rank list; when any read fails, `valid` is False and
                        // rank defaults to [].
                        let rank_items: Vec<String> =
                            terms.iter().map(|t| format!("({t}).toNat")).collect();
                        let mut rank_expr = format!("[{}]", rank_items.join(", "));
                        for r in rank_ctx.reads.iter().rev() {
                            let o = r.lean_option_expr();
                            let b = r.binder_name();
                            rank_expr = format!(
                                "(match ({o}) with | some {b} => {rank_expr} | none => [])"
                            );
                        }
                        let r_deps = transitive_snap_deps(&snapshots, &rank_ctx.snap_deps);
                        let (r_params, _) = format_snap_params(&snapshots, &r_deps);
                        push_ctx_errors(&mut errors, h.src_idx, &mut rank_ctx.errors);
                        lean.push_str(&format!(
                            "\nnoncomputable def body{body_idx}_hint{hint_idx}_rankValid {r_params}\
                             (_body__anneal : Body) (_frame__anneal : FrameState) \
                             (_q__anneal : Query) (_l__anneal : List LocalSlot) \
                             (_cm__anneal : CallerMemory) (_m__anneal : MemoryState) : Prop :=\n  \
                             {valid_body}\n"
                        ));
                        lean.push_str(&format!(
                            "\nnoncomputable def body{body_idx}_hint{hint_idx}_rank {r_params}\
                             (_body__anneal : Body) (_frame__anneal : FrameState) \
                             (_q__anneal : Query) (_l__anneal : List LocalSlot) \
                             (_cm__anneal : CallerMemory) (_m__anneal : MemoryState) : List Nat :=\n  \
                             {rank_expr}\n"
                        ));
                    }
                }
                HintBody::ProofAssert { pred, lean: raw_lean, sub_hints } => {
                    cut_sites.push((h.site.block, h.site.stmt));
                    // Block-local `snapshot!` abbreviations scoped strictly to
                    // subsequent sub-hints inside this `by { ... }` block.
                    struct BlockLocalSnap {
                        name: String,
                        binder: String,
                        is_bool: bool,
                        lean_expr: String,
                        reads: BTreeSet<HintPlaceRead>,
                        snap_deps: BTreeSet<String>,
                    }
                    let mut block_snaps: Vec<BlockLocalSnap> = Vec::new();
                    for (sub_i, sh) in sub_hints.iter().enumerate() {
                        let seed_local_binders = |snaps: &[BlockLocalSnap]| {
                            let mut m = BTreeMap::new();
                            for bs in snaps {
                                let k = if bs.is_bool { ExpectKind::Bool } else { ExpectKind::Int };
                                m.insert(bs.name.clone(), (bs.binder.clone(), k));
                            }
                            m
                        };
                        match &sh.body {
                            HintBody::Snapshot { name, name_span, expr } => {
                                if find_snapshot(&snapshots, name).is_some()
                                    || block_snaps.iter().any(|bs| bs.name == *name)
                                {
                                    push_body_err(
                                        &mut errors,
                                        h.src_idx,
                                        Diagnostic::new(
                                            "E_ANNEAL_SNAPSHOT_REASSIGN",
                                            *name_span,
                                            format!(
                                                "snapshot `{name}` is assigned more than once; \
                                                 Wave 1 snapshots are single-assignment"
                                            ),
                                        ),
                                    );
                                    continue;
                                }
                                if h.site.in_scope_locals.iter().any(|l| l.name == *name) {
                                    push_body_err(
                                        &mut errors,
                                        h.src_idx,
                                        Diagnostic::new(
                                            "E_ANNEAL_SPEC_SHADOWING",
                                            *name_span,
                                            format!(
                                                "snapshot `{name}` shadows an in-scope Rust local \
                                                 variable"
                                            ),
                                        )
                                        .help(format!(
                                            "rename the snapshot (for example `{name}_snap`)"
                                        )),
                                    );
                                    continue;
                                }
                                let mut sub_ctx = HintLowerCtx {
                                    site: &h.site,
                                    order: h.order,
                                    dom: dom.as_ref(),
                                    body_cfg,
                                    snapshots: &snapshots,
                                    helpers,
                                    reads: BTreeSet::new(),
                                    snap_deps: BTreeSet::new(),
                                    local_binders: seed_local_binders(&block_snaps),
                                    next_let_id: 0,
                                    in_old: false,
                                    errors: Vec::new(),
                                };
                                let is_bool = sub_ctx.infer_is_bool(expr);
                                let lean_expr = if is_bool {
                                    sub_ctx.lower_prop(expr)
                                } else {
                                    sub_ctx.lower_int(expr)
                                };
                                push_ctx_errors(&mut errors, h.src_idx, &mut sub_ctx.errors);
                                block_snaps.push(BlockLocalSnap {
                                    name: name.clone(),
                                    binder: format!("_bsnap_{sub_i}_{name}"),
                                    is_bool,
                                    lean_expr,
                                    reads: sub_ctx.reads,
                                    snap_deps: sub_ctx.snap_deps,
                                });
                            }
                            HintBody::ProofAssert {
                                pred: sp,
                                lean: sub_lean,
                                sub_hints: nested,
                            } => {
                                if !nested.is_empty() {
                                    push_body_err(
                                        &mut errors,
                                        h.src_idx,
                                        Diagnostic::new(
                                            "E_ANNEAL_NESTED_PROOF_BY",
                                            sh.span,
                                            "nested `by { ... }` blocks inside `proof_assert!` \
                                             are not supported",
                                        ),
                                    );
                                }
                                let mut sub_ctx = HintLowerCtx {
                                    site: &h.site,
                                    order: h.order,
                                    dom: dom.as_ref(),
                                    body_cfg,
                                    snapshots: &snapshots,
                                    helpers,
                                    reads: BTreeSet::new(),
                                    snap_deps: BTreeSet::new(),
                                    local_binders: seed_local_binders(&block_snaps),
                                    next_let_id: 0,
                                    in_old: false,
                                    errors: Vec::new(),
                                };
                                for bs in &block_snaps {
                                    sub_ctx.reads.extend(bs.reads.iter().cloned());
                                    sub_ctx.snap_deps.extend(bs.snap_deps.iter().cloned());
                                }
                                let mut inner = sub_ctx.lower_prop(sp);
                                for bs in block_snaps.iter().rev() {
                                    let ty = if bs.is_bool { "Prop" } else { "Int" };
                                    inner = format!(
                                        "(let {} : {ty} := {}; {inner})",
                                        bs.binder, bs.lean_expr
                                    );
                                }
                                let sb = sub_ctx.wrap_prop(inner);
                                let sub_t_deps =
                                    transitive_snap_deps(&snapshots, &sub_ctx.snap_deps);
                                let (sub_params, _) = format_snap_params(&snapshots, &sub_t_deps);
                                push_ctx_errors(&mut errors, h.src_idx, &mut sub_ctx.errors);
                                if sub_lean.is_some() {
                                    push_body_err(
                                        &mut errors,
                                        h.src_idx,
                                        Diagnostic::new(
                                            "E_ANNEAL_UNSUPPORTED_HINT_CLAUSE",
                                            sh.span,
                                            "`lean: \"...\"` tactic clauses on `proof_assert!` are \
                                             not yet lowered to Lean proof terms",
                                        ),
                                    );
                                    continue;
                                }
                                lean.push_str(&format!(
                                    "\nnoncomputable def body{body_idx}_hint{hint_idx}_sub{sub_i}_pred \
                                     {sub_params}(_body__anneal : Body) (_frame__anneal : FrameState) \
                                     (_q__anneal : Query) (_l__anneal : List LocalSlot) \
                                     (_cm__anneal : CallerMemory) (_m__anneal : MemoryState) : Prop :=\n  \
                                     {sb}\n"
                                ));
                            }
                            _ => {
                                push_body_err(
                                    &mut errors,
                                    h.src_idx,
                                    Diagnostic::new(
                                        "E_ANNEAL_INVALID_PROOF_BY_STMT",
                                        sh.span,
                                        format!(
                                            "only `proof_assert!` and `snapshot!` sub-hints are \
                                             supported inside `by {{ ... }}`, found `{}`",
                                            sh.verb.as_str()
                                        ),
                                    ),
                                );
                            }
                        }
                    }
                    let lp = ctx.lower_prop(pred);
                    let pred_body = ctx.wrap_prop(lp);
                    let t_deps = transitive_snap_deps(&snapshots, &ctx.snap_deps);
                    let (snap_params, snap_args) = format_snap_params(&snapshots, &t_deps);
                    push_ctx_errors(&mut errors, h.src_idx, &mut ctx.errors);
                    if raw_lean.is_some() {
                        push_body_err(
                            &mut errors,
                            h.src_idx,
                            Diagnostic::new(
                                "E_ANNEAL_UNSUPPORTED_HINT_CLAUSE",
                                h.parsed.span,
                                "`lean: \"...\"` tactic clauses on `proof_assert!` are not yet \
                                 lowered to Lean proof terms",
                            ),
                        );
                        continue;
                    }
                    lean.push_str(&format!(
                        "\nnoncomputable def body{body_idx}_hint{hint_idx}_pred {snap_params}\
                         (_body__anneal : Body) (_frame__anneal : FrameState) (_q__anneal : Query) \
                         (_l__anneal : List LocalSlot) (_cm__anneal : CallerMemory) \
                         (_m__anneal : MemoryState) : Prop :=\n  {pred_body}\n"
                    ));
                    lean.push_str(&format!(
                        "\nnoncomputable def body{body_idx}_hint{hint_idx}_checkpoint {snap_params}\
                         (_body__anneal : Body) (callers : List FrameState) \
                         (_frame__anneal : FrameState) (_q__anneal : Query) (s : State) : Prop :=\n  \
                         hintStmtCheckpointV2 callers _frame__anneal {} {} \
                         (body{body_idx}_hint{hint_idx}_pred {snap_args}_body__anneal \
                         _frame__anneal _q__anneal) s\n",
                        h.site.block, h.site.stmt
                    ));
                }
                HintBody::Snapshot { .. } => {}
            }
            push_ctx_errors(&mut errors, h.src_idx, &mut ctx.errors);
        }

        cut_sites.sort();
        cut_sites.dedup();
        let sites_lit: Vec<String> = cut_sites.iter().map(|(b, s)| format!("({b}, {s})")).collect();
        lean.push_str(&format!(
            "\ndef body{body_idx}_cutSites : List (BasicBlockId × Nat) :=\n  [{}]\n",
            sites_lit.join(", ")
        ));
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    lean.push_str(&format!("\nend {hints_namespace}\n"));
    if is_module {
        lean.push_str("\nend\n");
    }
    Ok(lean)
}

fn lean_escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

const HINTS_PREAMBLE_HELPERS: &str = "\
/-- Generalized mid-block cutpoint checkpoint for in-body hints (`loop_invariant!`,
`proof_assert!`, and `snapshot!` anchors). Generalizes
`Anneal.LoopInvV2.LoopHeadV2` to arbitrary mid-block statement indices (`stmtIdx := 0`
specializes definitionally to `LoopHeadV2`). -/
noncomputable def hintStmtCheckpointV2 (callers : List FrameState) (frame : FrameState)
    (b : BasicBlockId) (stmtIdx : Nat)
    (P : List LocalSlot → CallerMemory → MemoryState → Prop)
    (s : State) : Prop :=
  ∃ l : List LocalSlot,
    s.frames = { frame with blockIdx := b, stmtIdx := stmtIdx, locals := l } :: callers ∧
      P l s.callerMem s.mem

/-- Read the whole runtime value of compacted local `lid` in active frame `frame`,
transparently loading spilled `LocalSlot.indirect` slots via `loadIndirectV2`.
Returns `none` for `.dead`, uninitialized `.immediate none`, failed indirect loads,
and `.partialTuple` (a partially-moved tuple cannot be read as a whole). -/
noncomputable def hintLocalVal (body : Body) (frame : FrameState)
    (mem : MemoryState) (lid : LocalId) : Option Val :=
  match Trusted.MirSemantics.getElem? frame.locals lid,
        Trusted.MirSemantics.getElem? body.locals lid with
  | some (.immediate (some v)), some _ => some v
  | some (.indirect mp), some ty =>
      match Trusted.MirSemantics.loadIndirectV2 mem ty mp with
      | .ok v => v
      | .error _ => none
  | _, _ => none

noncomputable def hintBuildFieldProjs : MirTy → List Nat → Option (List ProjectionElem)
  | _, [] => some []
  | .struct_ _ fs, idx :: rest =>
      match Trusted.MirSemantics.getElem? fs idx with
      | some elemTy =>
          match hintBuildFieldProjs elemTy rest with
          | some ps => some (.field idx elemTy :: ps)
          | none => none
      | none => none
  | .recAdt id defn, idx :: rest =>
      match Trusted.MirSemantics.unfoldRecV2 id defn with
      | .struct_ _ fs =>
          match Trusted.MirSemantics.getElem? fs idx with
          | some elemTy =>
              match hintBuildFieldProjs elemTy rest with
              | some ps => some (.field idx elemTy :: ps)
              | none => none
          | none => none
      | _ => none
  | .tuple ts, idx :: rest =>
      match Trusted.MirSemantics.getElem? ts idx with
      | some elemTy =>
          match hintBuildFieldProjs elemTy rest with
          | some ps => some (.field idx elemTy :: ps)
          | none => none
      | none => none
  | _, _ => none

noncomputable def hintTupleFieldChainVal : Val → List Nat → Option Val
  | v, [] => some v
  | .tuple vs, idx :: rest =>
      match Trusted.MirSemantics.getElem? vs idx with
      | some fv => hintTupleFieldChainVal fv rest
      | none => none
  | _, _ => none

/-- Read field projection chain `fields` of a tuple/struct local `lid`, supporting
initialized fields of `LocalSlot.partialTuple` and spilled `LocalSlot.indirect`
aggregates via `projectMemoryLayoutV2` + leaf `loadIndirectV2` (without loading
partially-moved sibling fields). -/
noncomputable def hintLocalTupleFieldVal (body : Body) (frame : FrameState)
    (mem : MemoryState) (lid : LocalId) (fields : List Nat) : Option Val :=
  match Trusted.MirSemantics.getElem? frame.locals lid,
        Trusted.MirSemantics.getElem? body.locals lid with
  | some (.partialTuple fs), some _ =>
      match fields with
      | idx :: rest =>
          match Trusted.MirSemantics.getElem? fs idx with
          | some (some fv) => hintTupleFieldChainVal fv rest
          | _ => none
      | [] => none
  | some (.immediate (some v)), some _ =>
      hintTupleFieldChainVal v fields
  | some (.indirect mp), some ty =>
      match hintBuildFieldProjs ty fields with
      | some projs =>
          match Trusted.MirSemantics.projectMemoryLayoutV2 ty projs with
          | .ok (leafTy, off) =>
              match Trusted.MirSemantics.loadIndirectV2 mem leafTy ⟨mp.allocId, mp.offset + off⟩ with
              | .ok ov => ov
              | .error _ => none
          | .error _ => none
      | none => none
  | _, _ => none

/-- Soundness backstop: any missing or uninitialized slot (`none`) lowers to `False`. -/
noncomputable def hintWithSome {α : Type} (o : Option α) (P : α → Prop) : Prop :=
  match o with
  | some v => P v
  | none => False

noncomputable def hintTupleFieldVal (v : Val) (fieldIdx : Nat) : Option Val :=
  match v with
  | .tuple vs => Trusted.MirSemantics.getElem? vs fieldIdx
  | _ => none

noncomputable def hintPointeeTy : MirTy → Option MirTy
  | .ref _ p | .rawPtr _ p | .box p => some p
  | _ => none

noncomputable def hintDerefVal (mem : MemoryState) (pointeeTy : MirTy) (v : Val) : Option Val :=
  match v with
  | .ptr p | .boxPtr p none =>
      match p.allocId with
      | some aid =>
          match Trusted.MirSemantics.loadIndirectV2 mem pointeeTy ⟨aid, p.offsetBytes.toNat⟩ with
          | .ok ov => ov
          | .error _ => none
      | none => none
  | _ => none

noncomputable def hintLocalDerefVal (body : Body) (frame : FrameState)
    (mem : MemoryState) (lid : LocalId) : Option Val :=
  match hintLocalVal body frame mem lid, Trusted.MirSemantics.getElem? body.locals lid with
  | some v, some ty =>
      match hintPointeeTy ty with
      | some pty => hintDerefVal mem pty v
      | none => none
  | _, _ => none

noncomputable def hintCallerMemState (q : Query) : MemoryState :=
  { nextAllocId := q.callerMem.allocations.length + 1, allocations := q.callerMem.allocations }

noncomputable def hintDerefArgVal (body : Body) (q : Query) (tyLid : LocalId) (v : Val) :
    Option Val :=
  match Trusted.MirSemantics.getElem? body.locals tyLid with
  | some ty =>
      match hintPointeeTy ty with
      | some pty => hintDerefVal (hintCallerMemState q) pty v
      | none => none
  | none => none

noncomputable def hintSliceLen? : Val → Option Int
  | .slicePtr _ len => some (Int.ofNat len.toNat)
  | .vec _ _ len => some (Int.ofNat len.toNat)
  | .boxPtr _ (some len) => some (Int.ofNat len.toNat)
  | .array vs => some (Int.ofNat vs.length)
  | _ => none

noncomputable def hintValInt? : Val → Option Int
  | .scalar s => some (Trusted.MirSemantics.scalarAsInt s)
  | _ => none

noncomputable def hintValBool? : Val → Option Bool
  | .bool b => some b
  | _ => none
";
