// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Query-hook and post-analysis CTFE gate for `anneal-corpus-scan-driver`.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, VecDeque},
    panic::{AssertUnwindSafe, catch_unwind},
    sync::{Mutex, OnceLock},
};

use rustc_hir::def::DefKind;
use rustc_index::IndexVec;
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir::{
        self, ConstValue,
        interpret::{
            AllocId, EvalStaticInitializerRawResult, EvalToAllocationRawResult,
            EvalToConstValueResult, GlobalAlloc, GlobalId, Scalar,
        },
        visit::{MutatingUseContext, PlaceContext, Visitor as MirVisitor},
    },
    traits::ObligationCause,
    ty::{self, TyCtxt, TypeVisitableExt as _},
    util::Providers,
};
use rustc_span::{
    Symbol,
    def_id::{CrateNum, DefId, DefIndex, LocalDefId},
    sym,
};

type BodyKey = (u32, u32, Option<u32>);
fn bkey(did: DefId, promoted: Option<u32>) -> BodyKey {
    (did.krate.as_u32(), did.index.as_u32(), promoted)
}
fn kdef(k: BodyKey) -> DefId {
    DefId { krate: CrateNum::from_u32(k.0), index: DefIndex::from_u32(k.1) }
}

type MirIdx<'tcx> = &'tcx IndexVec<mir::Promoted, mir::Body<'tcx>>;
type Body<'a, 'tcx> = &'a mir::Body<'tcx>;
type GId<'tcx> = ty::PseudoCanonicalInput<'tcx, GlobalId<'tcx>>;
type StRes<'tcx> = EvalStaticInitializerRawResult<'tcx>;
type ARes<'tcx> = EvalToAllocationRawResult<'tcx>;
type CRes<'tcx> = EvalToConstValueResult<'tcx>;
struct OrigProviders {
    eval_alloc: for<'tcx> fn(TyCtxt<'tcx>, GId<'tcx>) -> ARes<'tcx>,
    eval_const_val: for<'tcx> fn(TyCtxt<'tcx>, GId<'tcx>) -> CRes<'tcx>,
    eval_static_local: for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> StRes<'tcx>,
    eval_static_extern: for<'tcx> fn(TyCtxt<'tcx>, DefId) -> StRes<'tcx>,
    mir_for_ctfe_local: for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> Body<'tcx, 'tcx>,
    mir_for_ctfe_extern: for<'tcx> fn(TyCtxt<'tcx>, DefId) -> Body<'tcx, 'tcx>,
    promoted_local: for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> MirIdx<'tcx>,
    promoted_extern: for<'tcx> fn(TyCtxt<'tcx>, DefId) -> MirIdx<'tcx>,
    mir_shims: for<'tcx> fn(TyCtxt<'tcx>, ty::InstanceKind<'tcx>) -> mir::Body<'tcx>,
    const_caller_loc: for<'tcx> fn(TyCtxt<'tcx>, Symbol, u32, u32) -> ConstValue,
}

static ORIG: OnceLock<OrigProviders> = OnceLock::new();
static STATE: Mutex<Option<CtfeState>> = Mutex::new(None);
// CTFE queries run synchronously on the active thread (`-Zthreads=1`).
thread_local! {
    static EVAL_STACK: RefCell<Vec<bool>> = const { RefCell::new(Vec::new()) };
}

#[derive(Default)]
struct BodySummary {
    is_static_init: bool,
    ambient: bool,
    static_ref: bool,
    defer_casts: bool,
    callees: Vec<BodyKey>,
}

#[derive(Default)]
struct CtfeState {
    const_roots: BTreeSet<BodyKey>,
    static_roots: BTreeSet<BodyKey>,
    summaries: BTreeMap<BodyKey, BodySummary>,
    hook_violated: bool,
    seeded: bool,
    audit_done: bool,
    draining: bool,
}

struct EvalGuard;
impl EvalGuard {
    fn enter(is_static: bool) -> Self {
        EVAL_STACK.with(|s| s.borrow_mut().push(is_static));
        Self
    }
}
impl Drop for EvalGuard {
    fn drop(&mut self) {
        let _ = EVAL_STACK.with(|s| s.borrow_mut().pop());
    }
}

fn in_eval(const_only: bool) -> bool {
    EVAL_STACK.with(|s| {
        let b = s.borrow();
        if const_only { b.last() == Some(&false) } else { !b.is_empty() }
    })
}
fn with_state<R>(f: impl FnOnce(&mut CtfeState) -> R) -> R {
    f(STATE.lock().expect("CTFE mutex poisoned").get_or_insert_with(CtfeState::default))
}

pub(super) fn sysroot_core_crate(tcx: TyCtxt<'_>) -> Option<CrateNum> {
    let sized = tcx.lang_items().get(rustc_hir::LangItem::Sized)?;
    (!sized.is_local() && tcx.crate_name(sized.krate) == sym::core).then_some(sized.krate)
}

fn core_def_path(tcx: TyCtxt<'_>, def: DefId) -> Option<String> {
    if def.is_local() || Some(def.krate) != sysroot_core_crate(tcx) {
        return None;
    }
    Some(rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(tcx.def_path_str(def))
    ))
}

pub(super) fn core_or_alloc_def_path(tcx: TyCtxt<'_>, def: DefId) -> Option<String> {
    if def.is_local() {
        return None;
    }
    if tcx.crate_name(def.krate).as_str() != "alloc" {
        return core_def_path(tcx, def);
    }
    Some(rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(tcx.def_path_str(def))
    ))
}

#[rustfmt::skip]
fn is_bad_intr(n: Symbol) -> bool {
    const BAD: &[Symbol] = &[
        sym::caller_location, sym::type_name, sym::type_id, sym::type_id_eq, sym::type_id_vtable,
        sym::type_of, sym::size_of_type_id, sym::type_id_fields, sym::type_id_variants,
        sym::type_id_field_representing_type, sym::field_offset, sym::vtable_size,
        sym::field_representing_type_actual_type_id, sym::vtable_align, sym::const_allocate,
        sym::const_deallocate, sym::const_make_global, sym::ptr_guaranteed_cmp, sym::const_eval_select,
    ];
    BAD.contains(&n)
}

fn is_panic_location(tcx: TyCtxt<'_>, did: DefId) -> bool {
    let Some(loc) = tcx.lang_items().panic_location() else { return false };
    let inherent = |i| {
        matches!(tcx.def_kind(i), DefKind::Impl { of_trait: false })
            && tcx
                .type_of(i)
                .instantiate_identity()
                .skip_norm_wip()
                .ty_adt_def()
                .is_some_and(|a| a.did() == loc)
    };
    did == loc || (did.krate == loc.krate && tcx.impl_of_assoc(did).is_some_and(inherent))
}

fn is_exempt_diverging_panic(tcx: TyCtxt<'_>, did: DefId, diverging: bool) -> bool {
    diverging
        && core_def_path(tcx, did).is_some_and(|p| {
            p.starts_with("core::panicking::") || p.starts_with("core::ub_checks::")
        })
        && tcx.fn_sig(did).instantiate_identity().skip_binder().output().is_never()
}

fn is_exempt_local_tracked_const_fn(tcx: TyCtxt<'_>, did: DefId) -> bool {
    did.is_local()
        && !is_panic_location(tcx, did)
        && tcx.intrinsic(did).is_none_or(|i| !is_bad_intr(i.name))
        && matches!(tcx.def_kind(did), DefKind::Fn | DefKind::AssocFn)
        && has_ctfe_mir(tcx, did)
}

fn check_def(tcx: TyCtxt<'_>, did: DefId, sum: &mut BodySummary) {
    check_def_inner(tcx, did, false, sum);
}

fn is_exempt_core_tracked_helper(tcx: TyCtxt<'_>, did: DefId) -> bool {
    Some(did.krate) == sysroot_core_crate(tcx)
        && !is_panic_location(tcx, did)
        && tcx.intrinsic(did).is_none_or(|i| !is_bad_intr(i.name))
        && matches!(tcx.def_kind(did), DefKind::Fn | DefKind::AssocFn)
}

fn check_def_inner(tcx: TyCtxt<'_>, did: DefId, allow_tc: bool, sum: &mut BodySummary) {
    let k = tcx.def_kind(did);
    let tracked = k.has_codegen_attrs()
        && tcx.codegen_fn_attrs(did).flags.contains(CodegenFnAttrFlags::TRACK_CALLER);
    if is_panic_location(tcx, did)
        || tcx.intrinsic(did).is_some_and(|i| is_bad_intr(i.name))
        || (!allow_tc && tracked && !is_exempt_core_tracked_helper(tcx, did))
    {
        sum.ambient = true;
    }
}

fn scan_allocs(tcx: TyCtxt<'_>, roots: Vec<AllocId>, is_static: bool, sum: &mut BodySummary) {
    let (mut seen, mut q) = (BTreeSet::new(), VecDeque::from(roots));
    while let Some(id) = q.pop_front() {
        if !seen.insert(id) {
            continue;
        }
        match tcx.try_get_global_alloc(id) {
            Some(GlobalAlloc::VTable(..) | GlobalAlloc::TypeId { .. }) => sum.ambient = true,
            Some(GlobalAlloc::Function { instance }) => {
                scan_walk(tcx, instance.args.iter().flat_map(|a| a.walk()), sum);
                let did = instance.def_id();
                check_def(tcx, did, sum);
                if instance.def.requires_caller_location(tcx)
                    && !is_exempt_core_tracked_helper(tcx, did)
                {
                    sum.ambient = true;
                }
                sum.callees.push(bkey(did, None));
            }
            Some(GlobalAlloc::Static(..)) if !is_static => sum.static_ref = true,
            Some(GlobalAlloc::Memory(a)) => {
                q.extend(a.inner().provenance().ptrs().values().map(|p| p.alloc_id()))
            }
            _ => {}
        }
    }
}

fn scan_cv(tcx: TyCtxt<'_>, cv: ConstValue, is_static: bool, sum: &mut BodySummary) {
    let roots = match cv {
        ConstValue::Scalar(Scalar::Ptr(p, _)) => vec![p.provenance.alloc_id()],
        ConstValue::Indirect { alloc_id, .. } | ConstValue::Slice { alloc_id, .. } => {
            vec![alloc_id]
        }
        _ => return,
    };
    scan_allocs(tcx, roots, is_static, sum);
}

fn scan_walk<'tcx>(
    tcx: TyCtxt<'tcx>,
    iter: impl Iterator<Item = ty::GenericArg<'tcx>>,
    sum: &mut BodySummary,
) {
    for arg in iter {
        if let Some(t) = arg.as_type() {
            match *t.kind() {
                ty::Adt(adt, _) if is_panic_location(tcx, adt.did()) => sum.ambient = true,
                ty::FnDef(d, _) => {
                    check_def(tcx, d, sum);
                    sum.callees.push(bkey(d, None));
                }
                ty::Closure(d, _) => sum.callees.push(bkey(d, None)),
                _ => {}
            }
        } else if let Some(ct) = arg.as_const()
            && let ty::ConstKind::Unevaluated(uv) = ct.kind()
        {
            sum.callees.push(bkey(uv.def, None));
        }
    }
}

struct CtfeVisitor<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a mir::Body<'tcx>,
    sum: BodySummary,
}

impl<'tcx> CtfeVisitor<'_, 'tcx> {
    fn scan_mir_const(&mut self, c: mir::Const<'tcx>) {
        scan_walk(self.tcx, c.ty().walk(), &mut self.sum);
        match c {
            mir::Const::Val(cv, _) => scan_cv(self.tcx, cv, false, &mut self.sum),
            mir::Const::Unevaluated(uv, _) => {
                scan_walk(self.tcx, uv.args.iter().flat_map(|a| a.walk()), &mut self.sum);
                self.sum.callees.push(bkey(uv.def, uv.promoted.map(|p| p.as_u32())));
            }
            mir::Const::Ty(_, ct) => scan_walk(self.tcx, ct.walk(), &mut self.sum),
            #[allow(unreachable_patterns)]
            _ => self.sum.ambient = true,
        }
    }
}

fn norm_ty<'tcx>(tcx: TyCtxt<'tcx>, did: DefId, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
    if !t.has_aliases() {
        return t;
    }
    let env = ty::TypingEnv::non_body_analysis(tcx, did);
    tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new(t)).unwrap_or(t)
}

fn unsize_is_dyn<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
    mut ty: ty::Ty<'tcx>,
    mut d: usize,
    norm: bool,
) -> Result<bool, ()> {
    loop {
        if d > 64 {
            return Ok(true);
        }
        d += 1;
        if norm {
            ty = norm_ty(tcx, did, ty);
        } else if ty.has_aliases() {
            return Err(());
        }
        if let Some(pt) = ty.builtin_deref(true) {
            if !norm && pt.has_aliases() {
                return Err(());
            }
            let need = std::cell::Cell::new(false);
            let n = |u: ty::Unnormalized<'tcx, ty::Ty<'tcx>>| {
                let inner = u.skip_norm_wip();
                if norm {
                    norm_ty(tcx, did, inner)
                } else {
                    if inner.has_aliases() {
                        need.set(true);
                    }
                    inner
                }
            };
            let tail = tcx.struct_tail_raw(pt, &ObligationCause::dummy(), n, || {});
            return if !norm && need.get() {
                Err(())
            } else {
                Ok(matches!(tail.kind(), ty::Dynamic(..)))
            };
        }
        let ty::Adt(adt, args) = *ty.kind() else { return Ok(false) };
        if !adt.is_struct() {
            return Ok(false);
        }
        let mut fs = Vec::new();
        for f in &adt.non_enum_variant().fields {
            let mut ft = f.ty(tcx, args).skip_norm_wip();
            if norm {
                ft = norm_ty(tcx, did, ft);
            } else if !ft.is_phantom_data() && ft.has_aliases() {
                return Err(());
            }
            if !ft.is_phantom_data() {
                fs.push(ft);
            }
        }
        match fs.as_slice() {
            [a] => ty = *a,
            [..] if fs.len() >= 2 => {
                let mut hit = false;
                for &t in &fs {
                    hit |= unsize_is_dyn(tcx, did, t, d, norm)?;
                }
                return Ok(hit);
            }
            _ => return Ok(false),
        }
    }
}

fn check_cast_rvalue<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
    rv: &mir::Rvalue<'tcx>,
    norm: bool,
) -> (bool, bool) {
    use mir::CastKind as K;
    use ty::adjustment::PointerCoercion::*;
    let is_dyn = |t: ty::Ty<'tcx>| matches!(t.kind(), ty::Dynamic(..));
    match *rv {
        mir::Rvalue::ThreadLocalRef(_) => (true, false),
        mir::Rvalue::Cast(K::PointerCoercion(Unsize, _), _, d) => {
            match unsize_is_dyn(tcx, did, d, 0, norm) {
                Ok(b) => (b, false),
                Err(()) => (false, true),
            }
        }
        mir::Rvalue::Cast(K::Transmute | K::PtrToPtr, _, d) => {
            if d.walk().any(|a| a.as_type().is_some_and(is_dyn)) {
                (true, false)
            } else if !d.has_aliases() {
                (false, false)
            } else if !norm {
                (false, true)
            } else {
                let hit = norm_ty(tcx, did, d)
                    .walk()
                    .any(|a| a.as_type().is_some_and(|t| is_dyn(norm_ty(tcx, did, t))));
                (hit, false)
            }
        }
        _ => (false, false),
    }
}

impl<'tcx> MirVisitor<'tcx> for CtfeVisitor<'_, 'tcx> {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>, _ctx: mir::visit::TyContext) {
        scan_walk(self.tcx, ty.walk(), &mut self.sum);
    }
    fn visit_rvalue(&mut self, rv: &mir::Rvalue<'tcx>, loc: mir::Location) {
        let (amb, def) = check_cast_rvalue(self.tcx, self.body.source.def_id(), rv, false);
        self.sum.ambient |= amb;
        self.sum.defer_casts |= def;
        self.super_rvalue(rv, loc);
    }
    fn visit_const_operand(&mut self, c: &mir::ConstOperand<'tcx>, _loc: mir::Location) {
        self.scan_mir_const(c.const_);
    }
    fn visit_terminator(&mut self, term: &mir::Terminator<'tcx>, loc: mir::Location) {
        use mir::TerminatorKind as TK;
        if let TK::Call { func, args, destination, target, .. } = &term.kind {
            if let ty::FnDef(cdid, gargs) = *func.ty(self.body, self.tcx).kind() {
                if is_exempt_diverging_panic(self.tcx, cdid, target.is_none()) {
                    scan_walk(self.tcx, gargs.iter().flat_map(|a| a.walk()), &mut self.sum);
                    args.iter().for_each(|a| self.visit_operand(&a.node, loc));
                    let ctx = PlaceContext::MutatingUse(MutatingUseContext::Call);
                    return self.visit_place(destination, ctx, loc);
                }
                let tr = self.tcx.opt_associated_item(cdid);
                if Some(cdid.krate) != sysroot_core_crate(self.tcx)
                    && tr.is_some_and(|i| i.container == ty::AssocContainer::Trait)
                {
                    self.sum.ambient = true;
                }
                if matches!(
                    func,
                    mir::Operand::Constant(c)
                        if matches!(c.const_, mir::Const::Val(ConstValue::ZeroSized, _))
                ) && is_exempt_local_tracked_const_fn(self.tcx, cdid)
                {
                    scan_walk(self.tcx, gargs.iter().flat_map(|a| a.walk()), &mut self.sum);
                    self.sum.callees.push(bkey(cdid, None));
                    args.iter().for_each(|a| self.visit_operand(&a.node, loc));
                    let ctx = PlaceContext::MutatingUse(MutatingUseContext::Call);
                    return self.visit_place(destination, ctx, loc);
                }
                check_def(self.tcx, cdid, &mut self.sum);
                self.sum.callees.push(bkey(cdid, None));
            } else {
                self.sum.ambient = true;
            }
        } else if matches!(
            term.kind,
            TK::TailCall { .. } | TK::InlineAsm { .. } | TK::Yield { .. } | TK::CoroutineDrop
        ) {
            self.sum.ambient = true;
        }
        self.super_terminator(term, loc);
    }
}

fn summarize_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
    body: Body<'_, 'tcx>,
    st: bool,
    allow_owner_tc: bool,
) -> BodySummary {
    let mut sum = BodySummary { is_static_init: st, ..Default::default() };
    check_def_inner(tcx, did, allow_owner_tc, &mut sum);
    let mut v = CtfeVisitor { tcx, body, sum };
    v.visit_body(body);
    body.required_consts.as_deref().into_iter().flatten().for_each(|r| v.scan_mir_const(r.const_));
    v.sum.callees.sort();
    v.sum.callees.dedup();
    v.sum
}

fn record_hook_summary(sum: BodySummary, to_const: bool) {
    if !sum.ambient && !sum.static_ref && sum.callees.is_empty() {
        return;
    }
    with_state(|s| {
        s.hook_violated |= sum.ambient || sum.static_ref;
        (if to_const { &mut s.const_roots } else { &mut s.static_roots }).extend(sum.callees);
    });
}

fn record_mir_summary(key: BodyKey, sum: BodySummary, is_static_init: bool) {
    let (active, from_const) = (in_eval(false), in_eval(true) && !is_static_init);
    with_state(|s| {
        s.summaries.insert(key, sum);
        if active {
            (if from_const { &mut s.const_roots } else { &mut s.static_roots }).insert(key);
        }
    });
}

fn orig() -> &'static OrigProviders {
    ORIG.get().expect("CTFE query hooks not installed")
}

fn enter_eval<'tcx>(tcx: TyCtxt<'tcx>, key: &GId<'tcx>) -> (bool, EvalGuard) {
    let did = key.value.instance.def_id();
    let (st, read) = (tcx.is_static(did), tcx.is_static(did) && in_eval(true));
    let (g, bk) = (EvalGuard::enter(st), bkey(did, key.value.promoted.map(|p| p.as_u32())));
    with_state(|s| {
        (if st { &mut s.static_roots } else { &mut s.const_roots }).insert(bk);
        s.hook_violated |= read;
    });
    finish_hook(!st, |sum| {
        scan_walk(tcx, key.value.instance.args.iter().flat_map(|a| a.walk()), sum)
    });
    (st, g)
}

fn finish_hook(to_const: bool, build: impl FnOnce(&mut BodySummary)) {
    let mut sum = BodySummary::default();
    build(&mut sum);
    record_hook_summary(sum, to_const);
}

fn flush_eval<R>(tcx: TyCtxt<'_>, g: EvalGuard, r: R) -> R {
    drop(g);
    flush_post_audit(tcx);
    r
}

fn hook_eval_alloc<'tcx>(tcx: TyCtxt<'tcx>, key: GId<'tcx>) -> ARes<'tcx> {
    let (st, g) = enter_eval(tcx, &key);
    let r = (orig().eval_alloc)(tcx, key);
    if let Ok(ca) = &r {
        finish_hook(!st, |sum| scan_allocs(tcx, vec![ca.alloc_id], st, sum));
    }
    flush_eval(tcx, g, r)
}
fn hook_eval_const_val<'tcx>(tcx: TyCtxt<'tcx>, key: GId<'tcx>) -> CRes<'tcx> {
    let (st, g) = enter_eval(tcx, &key);
    let r = (orig().eval_const_val)(tcx, key);
    if let Ok(cv) = &r {
        finish_hook(!st, |sum| scan_cv(tcx, *cv, st, sum));
    }
    flush_eval(tcx, g, r)
}
fn hook_eval_static_local<'tcx>(tcx: TyCtxt<'tcx>, did: LocalDefId) -> StRes<'tcx> {
    let (read, g) = (in_eval(true), EvalGuard::enter(true));
    with_state(|s| {
        s.static_roots.insert(bkey(did.to_def_id(), None));
        s.hook_violated |= read;
    });
    let r = (orig().eval_static_local)(tcx, did);
    if let Ok(ca) = &r {
        let roots: Vec<_> = ca.inner().provenance().ptrs().values().map(|p| p.alloc_id()).collect();
        finish_hook(false, |sum| scan_allocs(tcx, roots, true, sum));
    }
    flush_eval(tcx, g, r)
}
fn hook_eval_static_extern<'tcx>(tcx: TyCtxt<'tcx>, did: DefId) -> StRes<'tcx> {
    let (read, g) = (in_eval(true), EvalGuard::enter(true));
    with_state(|s| s.hook_violated |= read);
    flush_eval(tcx, g, (orig().eval_static_extern)(tcx, did))
}
fn record_loaded<'tcx>(tcx: TyCtxt<'tcx>, did: DefId, b: Body<'tcx, 'tcx>) -> Body<'tcx, 'tcx> {
    let st = tcx.is_static(did);
    let allow_tc = is_exempt_local_tracked_const_fn(tcx, did);
    record_mir_summary(bkey(did, None), summarize_mir(tcx, did, b, st, allow_tc), st);
    flush_post_audit(tcx);
    b
}
fn hook_mir_for_ctfe_local<'tcx>(tcx: TyCtxt<'tcx>, d: LocalDefId) -> Body<'tcx, 'tcx> {
    record_loaded(tcx, d.to_def_id(), (orig().mir_for_ctfe_local)(tcx, d))
}
fn hook_mir_for_ctfe_extern<'tcx>(tcx: TyCtxt<'tcx>, d: DefId) -> Body<'tcx, 'tcx> {
    record_loaded(tcx, d, (orig().mir_for_ctfe_extern)(tcx, d))
}
fn record_promoted<'tcx>(tcx: TyCtxt<'tcx>, did: DefId, bs: MirIdx<'tcx>) -> MirIdx<'tcx> {
    let st = tcx.is_static(did);
    for (p, b) in bs.iter_enumerated() {
        record_mir_summary(bkey(did, Some(p.as_u32())), summarize_mir(tcx, did, b, st, true), st);
    }
    flush_post_audit(tcx);
    bs
}
fn hook_promoted_local<'tcx>(tcx: TyCtxt<'tcx>, d: LocalDefId) -> MirIdx<'tcx> {
    record_promoted(tcx, d.to_def_id(), (orig().promoted_local)(tcx, d))
}
fn hook_promoted_extern<'tcx>(tcx: TyCtxt<'tcx>, d: DefId) -> MirIdx<'tcx> {
    record_promoted(tcx, d, (orig().promoted_extern)(tcx, d))
}
fn hook_mir_shims<'tcx>(tcx: TyCtxt<'tcx>, inst: ty::InstanceKind<'tcx>) -> mir::Body<'tcx> {
    let b = (orig().mir_shims)(tcx, inst);
    if in_eval(false) {
        record_hook_summary(summarize_mir(tcx, inst.def_id(), &b, false, false), in_eval(true));
    }
    flush_post_audit(tcx);
    b
}
fn hook_const_caller_loc<'tcx>(tcx: TyCtxt<'tcx>, f: Symbol, l: u32, c: u32) -> ConstValue {
    if in_eval(false) {
        with_state(|s| s.hook_violated = true);
    }
    (orig().const_caller_loc)(tcx, f, l, c)
}

pub(super) fn install_query_overrides(providers: &mut Providers) {
    let (q, eq) = (&mut providers.queries, &mut providers.extern_queries);
    let _ = ORIG.set(OrigProviders {
        eval_alloc: q.eval_to_allocation_raw,
        eval_const_val: q.eval_to_const_value_raw,
        eval_static_local: q.eval_static_initializer,
        eval_static_extern: eq.eval_static_initializer,
        mir_for_ctfe_local: q.mir_for_ctfe,
        mir_for_ctfe_extern: eq.mir_for_ctfe,
        promoted_local: q.promoted_mir,
        promoted_extern: eq.promoted_mir,
        mir_shims: q.mir_shims,
        const_caller_loc: providers.hooks.const_caller_location,
    });
    (q.eval_to_allocation_raw, q.eval_to_const_value_raw) = (hook_eval_alloc, hook_eval_const_val);
    (q.eval_static_initializer, eq.eval_static_initializer) =
        (hook_eval_static_local, hook_eval_static_extern);
    (q.mir_for_ctfe, eq.mir_for_ctfe) = (hook_mir_for_ctfe_local, hook_mir_for_ctfe_extern);
    (q.promoted_mir, eq.promoted_mir) = (hook_promoted_local, hook_promoted_extern);
    (q.mir_shims, providers.hooks.const_caller_location) = (hook_mir_shims, hook_const_caller_loc);
}

fn has_ctfe_mir(tcx: TyCtxt<'_>, did: DefId) -> bool {
    use DefKind::*;
    // RUSTC-WORKAROUND(#4503): is_mir_available omits CTFE-only items.
    let skip = tcx.is_type_const(did) || tcx.is_constructor(did) || tcx.is_foreign_item(did);
    if skip || tcx.intrinsic(did).is_some_and(|i| i.must_be_overridden) {
        return false;
    }
    let ext = || {
        let f = |i: ty::AssocItem| {
            i.container != ty::AssocContainer::Trait || i.defaultness(tcx).has_value()
        };
        tcx.opt_associated_item(did).is_none_or(f)
    };
    let hir = |l| tcx.hir_maybe_body_owned_by(l).is_some();
    match tcx.def_kind(did) {
        AssocConst { is_type_const: false } => did.as_local().map_or_else(ext, hir),
        Const { is_type_const: false } | AnonConst | InlineConst => did.as_local().is_none_or(hir),
        Static { .. } => did.as_local().is_some_and(hir),
        Fn | AssocFn | Closure if !tcx.is_coroutine(did) && tcx.is_const_fn(did) => {
            did.as_local().map_or_else(ext, |l| hir(l) && tcx.hir_body_const_context(l).is_some())
        }
        _ => false,
    }
}

fn summarize_key(tcx: TyCtxt<'_>, key: BodyKey) {
    let did = kdef(key);
    if key.2.is_some() {
        if !tcx.is_trivial_const(did) && !tcx.is_type_const(did) {
            let _ = tcx.promoted_mir(did);
        }
        return with_state(|s| _ = s.summaries.entry(key).or_default());
    }
    let mut sum = BodySummary::default();
    check_def(tcx, did, &mut sum);
    if !has_ctfe_mir(tcx, did) {
        with_state(|s| s.summaries.insert(key, sum));
    } else if !tcx.is_const_fn(did)
        && !tcx.is_static(did)
        && let Some((tv, tt)) = tcx.trivial_const(did)
    {
        // RUSTC-WORKAROUND(#4503): trivial_const skips CTFE MIR.
        scan_walk(tcx, tcx.type_of(did).instantiate_identity().skip_norm_wip().walk(), &mut sum);
        scan_walk(tcx, tt.walk(), &mut sum);
        scan_cv(tcx, tv, false, &mut sum);
        with_state(|s| s.summaries.insert(key, sum));
    } else {
        let _ = tcx.mir_for_ctfe(did);
    }
}

fn summarize_reachable(tcx: TyCtxt<'_>) {
    let mut seen = BTreeSet::new();
    loop {
        while let Some(key) = with_state(|s| {
            s.const_roots.iter().chain(&s.static_roots).copied().find(|k| !seen.contains(k))
        }) {
            let mut q = VecDeque::from([key]);
            while let Some(k) = q.pop_front() {
                if !seen.insert(k) {
                    continue;
                }
                if !with_state(|s| s.summaries.contains_key(&k)) {
                    summarize_key(tcx, k);
                }
                let cs =
                    with_state(|s| s.summaries.get(&k).map_or(Vec::new(), |x| x.callees.clone()));
                q.extend(cs.into_iter().filter(|c| !seen.contains(c)));
            }
        }
        let deferred: Vec<BodyKey> = with_state(|s| {
            s.summaries
                .iter_mut()
                .filter(|(_, v)| v.defer_casts && !v.ambient)
                .map(|(k, v)| {
                    v.defer_casts = false;
                    *k
                })
                .collect()
        });
        if deferred.is_empty() {
            break;
        }
        for k in deferred {
            let did = kdef(k);
            let body = if let Some(p) = k.2 {
                &tcx.promoted_mir(did)[mir::Promoted::from_u32(p)]
            } else {
                tcx.mir_for_ctfe(did)
            };
            let amb = body.basic_blocks.iter().any(|bb| {
                bb.statements.iter().any(|st| {
                    matches!(&st.kind, mir::StatementKind::Assign(bx) if check_cast_rvalue(tcx, did, &bx.1, true).0)
                })
            });
            if amb {
                with_state(|s| {
                    if let Some(sum) = s.summaries.get_mut(&k) {
                        sum.ambient = true;
                    }
                });
            }
        }
    }
}

fn flush_post_audit(tcx: TyCtxt<'_>) {
    if in_eval(false) || !with_state(|s| s.audit_done && !s.draining) {
        return;
    }
    with_state(|s| s.draining = true);
    let ok = catch_unwind(AssertUnwindSafe(|| summarize_reachable(tcx))).is_ok();
    with_state(|s| (s.draining = false, s.hook_violated |= !ok));
}

pub(super) fn audit_after_analysis(tcx: TyCtxt<'_>) {
    use DefKind::*;
    let tc = |k| matches!(k, Const { is_type_const: true } | AssocConst { is_type_const: true });
    let nt = |k| matches!(k, Const { is_type_const: false } | AssocConst { is_type_const: false });
    if tcx.sess.opts.incremental.is_some()
        || tcx.sess.threads().is_some_and(|n| n != 1)
        || tcx.iter_local_def_id().any(|d| tc(tcx.def_kind(d)))
    {
        with_state(|s| s.hook_violated = true);
    }
    if with_state(|s| !s.seeded) {
        let (mut cs, mut sts) = (Vec::new(), Vec::new());
        for def in tcx.hir_body_owners() {
            let (did, k) = (def.to_def_id(), tcx.def_kind(def));
            let dst = if matches!(k, Static { .. }) { &mut sts } else { &mut cs };
            let imp = |i| matches!(tcx.def_kind(i), Impl { of_trait: true });
            if matches!(k, Static { .. } if !tcx.is_foreign_item(did))
                || matches!(k, AnonConst | InlineConst)
                || nt(k)
                || (matches!(k, AssocFn)
                    && tcx.is_const_fn(did)
                    && tcx.impl_of_assoc(did).is_some_and(imp))
            {
                dst.push(bkey(did, None));
            }
            if !tcx.is_trivial_const(did) && !tc(k) && !matches!(k, GlobalAsm) {
                dst.extend(tcx.promoted_mir(did).indices().map(|p| bkey(did, Some(p.as_u32()))));
            }
        }
        with_state(|s| (s.const_roots.extend(cs), s.static_roots.extend(sts), s.seeded = true));
    }
    summarize_reachable(tcx);
    with_state(|s| s.audit_done = true);
}

fn bfs_violated<'a>(
    s: &CtfeState,
    roots: impl IntoIterator<Item = &'a BodyKey>,
    allow: bool,
) -> bool {
    let (mut q, mut seen) = (roots.into_iter().copied().collect::<VecDeque<_>>(), BTreeSet::new());
    while let Some(k) = q.pop_front() {
        if seen.insert(k) {
            let Some(sum) = s.summaries.get(&k) else { return true };
            if sum.ambient || (sum.static_ref && !(allow && sum.is_static_init)) {
                return true;
            }
            q.extend(sum.callees.iter().copied().filter(|c| !seen.contains(c)));
        }
    }
    false
}

pub(super) fn has_violation() -> bool {
    with_state(|s| {
        !s.audit_done
            || s.hook_violated
            || bfs_violated(s, &s.const_roots, false)
            || bfs_violated(s, &s.static_roots, true)
    })
}
