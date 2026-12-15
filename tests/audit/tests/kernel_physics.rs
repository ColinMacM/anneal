// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Ratchet on kernel-cost and axiom-hygiene patterns in the bundled theory.
//!
//! The test compiles `trusted/lean` and every module in
//! `theory/bundle-manifest.json`, then runs
//! `fixtures/kernel_physics_census.lean` over the result. It fails if:
//!
//! - the set of pairs of a constant outside `Anneal` that depends on
//!   `Quot.sound` and a bundled declaration that refers to it differs from
//!   `ALLOWED_QUOT_SOUND_ENTRIES`;
//! - a declaration's type or a definition's body mentions a `PTree` of
//!   functions;
//! - user-written code applies a `Trusted.MirAst` recursor with a motive into
//!   `Sort (u + 1)` (`Type` or a `Prop`-valued predicate);
//! - the number of compiler-generated `_sparseCasesOn` helpers differs from
//!   `MAX_SPARSE_CASES_ON`; or
//! - a detector stops firing on its positive control in
//!   `fixtures/KernelPhysicsControls.lean`.
//!
//! The recorded sets and counts must match exactly, so that a change which
//! improves one also records it and the improvement cannot silently regress.

use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque},
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::{Condvar, Mutex},
    thread,
};

use anneal_testkit::toolchain::{default_lean_path, lean_prefix};

/// `(entry point, Anneal referrer)` pairs through which `Quot.sound` may enter
/// the bundled theory.
///
/// - `funext` in `prop_em` is inherent: Diaconescu's argument needs function
///   extensionality.
/// - `Nat.instLawfulBEq` reaches `Quot.sound` through its `LawfulBEq` proof;
///   the canary exercises `list_beq_iff` at `Nat`. Elsewhere,
///   `of_decide_eq_true` avoids it.
///
/// `Nat.bitwise`'s generated `eq_def` (proved with `WellFounded.Nat.fix_eq`,
/// which uses `funext`) is not an entry point: `NatBitwise.unfold_eq` proves
/// the unfolding without it.
///
/// The observed set must equal this list exactly: a new pair is a regression,
/// and a pair that disappears must be removed here so that it cannot return.
const ALLOWED_QUOT_SOUND_ENTRIES: &[(&str, &str)] = &[
    ("funext", "Anneal.ClassicalEm.prop_em"),
    ("Nat.instLawfulBEq", "Anneal.InitLemmas.canary_list_beq_edge"),
];

/// Exact number of compiler-generated `_sparseCasesOn` helpers in the bundled
/// theory. Each one is a `casesOn` over a large inductive that the kernel
/// unfolds whenever it reduces the enclosing match.
///
/// - `270 -> 271`: `Anneal.MirSymExec.mirTyEqExact._sparseCasesOn_N` from the
///   diagonal `MirTy.str` arm on the `MirTy` inductive.
/// - `271 -> 275`: `mirTyEqExact`'s diagonal `MirTy.vec`/`MirTy.box` arms (+2)
///   and the `refsValidInMem` match splitter that `Anneal.MirWp.V2Memory`
///   unfolds gaining the `.vec`/`.box` arms (+2).
/// - `275 -> 277`: the diagonal `MirTy.struct_` arm of `mirTyEqExact` (+1)
///   and the default-`false` wildcard of `MirWp.isCallTerminatorV2` (+1).
/// - `277 -> 279`: `Anneal.LoopInvV2.isFrameLocalTerminatorV2` and
///   `Anneal.WlpStepV2.SwitchTargetV2`, whose wildcard arms make new
///   `TerminatorKind` and `Val` constructors fail closed.
/// - `279 -> 287`: the splitters `V2Memory` generates for the recursive
///   `ownedValidInMem` (+7) and `ownedValidInMemList` (+2), and the match of
///   `ownedValidInMem_shared_of_mut` (+1); the `refsValidInMemList` splitter
///   is no longer generated (-2).
/// - `287 -> 301`: the diagonal `MirTy.recAdt` and `MirTy.recSelf` arms of
///   `mirTyEqExact` (+2), and the splitters `V2Memory` generates after unifying
///   `ownedValidInMem` (`recOwnedWalkV2`/`recOwnedWalkListV2`, replacing
///   `ownedValidInMem`/`ownedValidInMemList`), adding `nestedOwnedWalkSpansV2`/
///   `nestedOwnedWalkSpansListV2`, and factoring `recEnterBufV2` (`+12` net
///   from `287`, exact bundled count verified by `kernel_physics_census.lean`).
/// - `301 -> 500`: bundling `Anneal.ElfX86.*`, `Anneal.ElfAArch64.*`,
///   `Anneal.Hybrid.ExtGateKit`, and their transitive dependencies
///   (`Anneal.Backend.*`, `Anneal.Core.SpecRealizability`, `Anneal.Hybrid`) in
///   `theory/bundle-manifest.json` (`+199` match splitters across the 18 newly
///   bundled modules, exact bundled count verified by
///   `kernel_physics_census.lean`).
/// - `500 -> 503`: the diagonal `MirTy.adtEnum` arm of `mirTyEqExact` (+1),
///   and the `.adtEnum` arms of `recOwnedWalkV2` and
///   `nestedOwnedWalkSpansV2`, which enlarge the splitters `V2Memory`
///   generates for them (+2).
/// - `503 -> 508`: the `.array` and two-level `&&T` arms of `refAccessSpans`
///   and `refsValidInMem` in `V2Memory` (+5, verified by
///   `kernel_physics_census.lean`).
/// - `508 -> 514`: the four new `Anneal.ElfX86.DecodedInsn` constructors
///   (`rotateRmImm`, `rotateRmCl`, `notRm`, `jneRel`) adding diagonal arms in
///   `DecodedInsn.beq` (+4) and bundled `ElfX86` observer match splitters (+2,
///   verified by `kernel_physics_census.lean`).
/// - `514 -> 457`: replacing the diagonal sparse match in
///   `Anneal.ElfX86.DecodedInsn.beq` with canonical key projection
///   (`DecodedInsn.toKey`) and index equality on `OpSize`/`VShiftOp`/
///   `GpShiftOp`/`GpRotateOp` removes 57 `_sparseCasesOn` splitters net
///   across `Anneal.ElfX86` even while adding `shiftRmCl`, `negRm`,
///   `imulRegRmImm`, and `leave` (verified by `kernel_physics_census.lean`).
/// - `457 -> 509`: the four Profile v2 proof-automation modules
///   `Anneal.{WlpInvV2,PureExecV2,SetterExecV2,EffectGenV2}` (+52, verified by
///   `kernel_physics_census.lean`).
/// - `509 -> 519`: bundling the 9-module `Anneal.SafeTwin` transitive closure
///   (`ConjunctiveWp.Wlp`, `Core.{BlockTree,StageCut}`, `SafeTwin`, and
///   `SafeTwin.{BiAlign,Equiv,Refines,SymBridge,V2}` after decoupling inline
///   canaries into unbundled `SafeTwin.SymBridgeCanaries`) adds 10 match
///   splitters across `BlockTree`, `SafeTwin.V2`, and `SafeTwin.SymBridge`
///   (verified by `kernel_physics_census.lean`).
/// - `519 -> 520`: adding the `.nonZero` diagonal arm to `mirTyEqExact` in
///   `Anneal.MirSymExec` adds 1 `_sparseCasesOn` splitter (verified by
///   `kernel_physics_census.lean`).
/// - `520 -> 530`: mechanically splitting `Anneal.MirWp.V2Memory` (5
///   submodules) and `Anneal.MirSymExec` (4 submodules) resets Lean's
///   per-module `_sparseCasesOn` deduplication cache across the 4
///   `Anneal.MirSymExec.*` submodules (`+10` net; `Anneal.MirWp.V2Memory.*`
///   is `+0`, verified by `kernel_physics_census.lean`).
/// - `530 -> 531`: adding the `.float` diagonal arm to `mirTyEqExact` in
///   `Anneal.MirSymExec` adds 1 `_sparseCasesOn` splitter (verified by
///   `kernel_physics_census.lean`).
/// - `531 -> 524`: relocating the C++-only bundled theory modules
///   (`Anneal.CppEquiv`, `Anneal.PureLift.CppBridge`,
///   `Anneal.SafeTwin.Refines`, and `Anneal.SafeTwin.SymBridge`) out of
///   `theory/` removes 7 `_sparseCasesOn` splitters.
/// - `524 -> 499`: replacing the diagonal sparse match in
///   `Anneal.MirSymExec.TyEq.mirTyEqExact` with canonical head-key dispatch
///   (`MirTyHead`) while adding `MirTy.dynTrait`/`MirTy.dynMetadata`,
///   `Val.dynPtr`/`Val.dynMeta`, and Tree Borrows profile v3 removes 25
///   `_sparseCasesOn` splitters net across the bundled theory (verified by
///   `kernel_physics_census.lean`).
/// - `499 -> 500`: adding `MirTy.fmtFormatter` and `CoreCallOp.fmtWriteStr`
///   adds 1 `_sparseCasesOn` splitter across the bundled theory (verified by
///   `kernel_physics_census.lean`).
/// - `500 -> 503`: adding `&mut str`/range, uninhabited/overaligned enum, and
///   float negation/comparison semantics adds 3 `_sparseCasesOn` splitters
///   across the bundled theory (verified by `kernel_physics_census.lean`).
/// - `503 -> 501`: adding `MirTy.fnDef`/`MirTy.fnPtr`/`MirTy.union_`,
///   `Rvalue.aggregateUnion`/`Rvalue.aggregateRawPtr`, and function-pointer
///   comparisons removes 2 `_sparseCasesOn` splitters net across the bundled
///   theory (observed by `bundled_theory_kernel_physics_ratchet`).
/// - `501 -> 496`: replacing wildcard `match elem` in `sliceNonIntBody`/
///   `sliceNonIntFromBody` with explicit `isDirectCellOrAtomic`, replacing
///   `eq_def`-realizing `unfold` calls (`refsValidInMemWithVTables`,
///   `refAccessSpans`, `refsValidInMem`, `refPointeeBytesValidV2`,
///   `refStructFieldsValidV2`, `recOwnedWalkV2`, `recOwnedWalkListV2`,
///   `nestedOwnedWalkSpansV2`) in `V2Memory.{Refs,InitPlaces}` and `Values`,
///   and expanding wildcard matches in `retagDefId`/`EvalAssignVal`/
///   `EvalAssignWith`/`isCallTerminatorV2` removes 5 `_sparseCasesOn`
///   splitters net vs `main` while adding `MirTy.unsafeCell`/`MirTy.atomic`
///   and ORC11 concurrency support (observed by
///   `bundled_theory_kernel_physics_ratchet`).
/// - `496 -> 515`: modeling `Option::is_some`/`is_none`/`take`/`unwrap` on
///   payload-enum Options (`MirTy.adtEnum`) in the trusted core-call
///   contracts and Tree Borrows core dispatch, and in the symbolic executor
///   and its soundness proofs in `Anneal.MirSymExec.V2`, adds 19
///   `_sparseCasesOn` splitters across the bundled theory (observed by
///   `bundled_theory_kernel_physics_ratchet`).
const MAX_SPARSE_CASES_ON: usize = 515;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_path_buf()
}

/// Returns the modules named by `import` commands in `src`'s header, which
/// ends at the first command other than `module`, `prelude`, or an import.
/// Skips line comments and (nested) block comments.
fn header_imports(src: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    for line in src.lines() {
        let mut code = String::new();
        let mut rest = line;
        loop {
            if depth > 0 {
                match (rest.find("/-"), rest.find("-/")) {
                    (Some(open), Some(close)) if open < close => {
                        depth += 1;
                        rest = &rest[open + 2..];
                    }
                    (_, Some(close)) => {
                        depth -= 1;
                        rest = &rest[close + 2..];
                    }
                    _ => break,
                }
            } else {
                let open = rest.find("/-");
                let comment = rest.find("--");
                match (open, comment) {
                    (Some(o), c) if c.is_none_or(|c| o < c) => {
                        code.push_str(&rest[..o]);
                        depth += 1;
                        rest = &rest[o + 2..];
                    }
                    (_, Some(c)) => {
                        code.push_str(&rest[..c]);
                        break;
                    }
                    _ => {
                        code.push_str(rest);
                        break;
                    }
                }
            }
        }
        let tokens: Vec<&str> = code.split_whitespace().collect();
        if tokens.is_empty() || matches!(tokens.as_slice(), ["module"] | ["prelude"]) {
            continue;
        }
        let Some(pos) = tokens.iter().position(|t| *t == "import") else { break };
        if !tokens[..pos].iter().all(|t| matches!(*t, "public" | "private" | "meta")) {
            break;
        }
        out.extend(tokens[pos + 1..].iter().filter(|t| **t != "all").map(|t| t.to_string()));
    }
    out
}

struct Module {
    root: PathBuf,
    source: PathBuf,
    deps: BTreeSet<String>,
}

/// Collects the `trusted/lean` modules and the bundled theory modules, with
/// their dependencies restricted to that set.
fn bundled_modules(root: &Path) -> BTreeMap<String, Module> {
    let mut modules = BTreeMap::new();
    let mut add = |name: String, src_root: PathBuf, source: PathBuf| {
        modules.insert(name, Module { root: src_root, source, deps: BTreeSet::new() });
    };
    for rel in anneal_audit::bundle::list_trusted_bundle_sources(root)
        .expect("load trusted bundle sources")
    {
        if let Some(stem) = rel.strip_prefix("trusted/lean/").and_then(|r| r.strip_suffix(".lean"))
        {
            add(stem.replace('/', "."), root.join("trusted/lean"), root.join(&rel));
        }
    }
    let (_, manifest) = anneal_audit::bundle::load_theory_bundle_manifest(root)
        .expect("load theory/bundle-manifest.json");
    for entry in &manifest.modules {
        let stem = entry
            .path
            .strip_prefix("theory/")
            .and_then(|r| r.strip_suffix(".lean"))
            .expect("bundled theory path under theory/");
        add(stem.replace('/', "."), root.join("theory"), root.join(&entry.path));
    }
    let names: BTreeSet<String> = modules.keys().cloned().collect();
    for module in modules.values_mut() {
        let src = fs::read_to_string(&module.source).unwrap();
        module.deps = header_imports(&src).into_iter().filter(|d| names.contains(d)).collect();
    }
    modules
}

/// Compiles `modules` into `out` in dependency order with up to four `lean`
/// processes at a time, prioritizing modules on the longest source-size
/// critical path so long import chains start as soon as their imports build.
fn compile_all(lean: &Path, lean_path: &str, modules: &BTreeMap<String, Module>, out: &Path) {
    if modules.is_empty() {
        return;
    }

    let mut dependents: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut unmet: BTreeMap<&str, usize> = BTreeMap::new();
    let mut sizes: BTreeMap<&str, u64> = BTreeMap::new();
    for (name, module) in modules {
        unmet.insert(name.as_str(), module.deps.len());
        sizes.insert(name.as_str(), fs::metadata(&module.source).map_or(0, |m| m.len()));
        for dep in &module.deps {
            assert!(modules.contains_key(dep), "unknown dependency {dep} of {name}");
            dependents.entry(dep.as_str()).or_default().push(name.as_str());
        }
    }

    // Verify acyclicity upfront and compute bottom-up critical-path weights
    // (`size(m) + max_{d in dependents(m)} weight(d)`).
    let mut topo_unmet = unmet.clone();
    let mut topo_order: Vec<&str> = Vec::with_capacity(modules.len());
    let mut queue: VecDeque<&str> =
        topo_unmet.iter().filter(|&(_, &deg)| deg == 0).map(|(&n, _)| n).collect();
    while let Some(name) = queue.pop_front() {
        topo_order.push(name);
        if let Some(deps) = dependents.get(name) {
            for &dep in deps {
                let deg = topo_unmet.get_mut(dep).unwrap();
                *deg -= 1;
                if *deg == 0 {
                    queue.push_back(dep);
                }
            }
        }
    }
    if topo_order.len() != modules.len() {
        let cycle: Vec<&str> =
            topo_unmet.into_iter().filter(|(_, deg)| *deg > 0).map(|(n, _)| n).collect();
        panic!("import cycle among {cycle:?}");
    }

    let mut cp_weight: BTreeMap<&str, u64> = BTreeMap::new();
    for &name in topo_order.iter().rev() {
        let child_max =
            dependents.get(name).into_iter().flatten().map(|&d| cp_weight[d]).max().unwrap_or(0);
        cp_weight.insert(name, sizes[name].saturating_add(child_max));
    }

    struct State<'a> {
        ready: BinaryHeap<(u64, Reverse<&'a str>)>,
        unmet: BTreeMap<&'a str, usize>,
        remaining: usize,
        aborted: bool,
    }

    let mut initial_ready = BinaryHeap::new();
    for (&name, &deg) in &unmet {
        if deg == 0 {
            initial_ready.push((cp_weight[name], Reverse(name)));
        }
    }
    let state =
        Mutex::new(State { ready: initial_ready, unmet, remaining: modules.len(), aborted: false });
    let cv = Condvar::new();

    struct AbortOnDrop<'a, 'b> {
        state: &'b Mutex<State<'a>>,
        cv: &'b Condvar,
        armed: bool,
    }
    impl Drop for AbortOnDrop<'_, '_> {
        fn drop(&mut self) {
            if self.armed {
                let mut guard = self.state.lock().unwrap_or_else(|e| e.into_inner());
                guard.aborted = true;
                self.cv.notify_all();
            }
        }
    }

    let workers =
        thread::available_parallelism().map_or(1, |n| n.get().clamp(1, 4)).min(modules.len());
    thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| {
                let mut abort_guard = AbortOnDrop { state: &state, cv: &cv, armed: true };
                loop {
                    let name = {
                        let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                        loop {
                            if guard.aborted || guard.remaining == 0 {
                                abort_guard.armed = false;
                                return;
                            }
                            if let Some((_, Reverse(name))) = guard.ready.pop() {
                                break name;
                            }
                            guard = cv.wait(guard).unwrap_or_else(|e| e.into_inner());
                        }
                    };
                    let module = &modules[name];
                    let olean = out.join(name.replace('.', "/")).with_extension("olean");
                    fs::create_dir_all(olean.parent().unwrap()).unwrap();
                    let output = Command::new(lean)
                        .env("LEAN_PATH", lean_path)
                        .arg("-j1")
                        .arg("-R")
                        .arg(&module.root)
                        .arg("-o")
                        .arg(&olean)
                        .arg(&module.source)
                        .output()
                        .unwrap();
                    assert!(
                        output.status.success(),
                        "compiling {name} failed:\n{}{}",
                        String::from_utf8_lossy(&output.stdout),
                        String::from_utf8_lossy(&output.stderr)
                    );
                    let mut guard = state.lock().unwrap_or_else(|e| e.into_inner());
                    guard.remaining -= 1;
                    if let Some(deps) = dependents.get(name) {
                        for &dep in deps {
                            let deg = guard.unmet.get_mut(dep).unwrap();
                            *deg -= 1;
                            if *deg == 0 {
                                guard.ready.push((cp_weight[dep], Reverse(dep)));
                            }
                        }
                    }
                    cv.notify_all();
                }
            });
        }
    });
}

#[test]
fn bundled_theory_kernel_physics_ratchet() {
    let root = repo_root();
    let lean = default_lean_path().expect("resolve pinned lean");
    let prefix = lean_prefix(&lean).expect("lean --print-prefix");
    let stdlib = prefix.join("lib/lean");
    let modules = bundled_modules(&root);

    let tmp = tempfile::tempdir().unwrap();
    let out = tmp.path().join("lib");
    fs::create_dir_all(&out).unwrap();
    let lean_path = env::join_paths([out.as_path(), stdlib.as_path()]).unwrap();
    let lean_path = lean_path.to_str().unwrap();
    compile_all(&lean, lean_path, &modules, &out);

    let fixtures = root.join("tests/audit/tests/fixtures");
    let census = Census {
        lean: &lean,
        lean_path,
        sysroot: &prefix,
        script: &fixtures.join("kernel_physics_census.lean"),
    };

    // Positive controls: every detector must fire on `KernelPhysicsControls`.
    let controls = BTreeMap::from([(
        "KernelPhysicsControls".to_owned(),
        Module {
            root: fixtures.clone(),
            source: fixtures.join("KernelPhysicsControls.lean"),
            deps: BTreeSet::new(),
        },
    )]);
    compile_all(&lean, lean_path, &controls, &out);
    let control_out = census.run("KernelPhysicsControls", ["KernelPhysicsControls"]);
    for (kind, needle) in [
        ("QUOT_ENTRY", "QUOT_ENTRY\tInt.instLawfulBEq\tKernelPhysicsControls.int_eq_of_beq"),
        ("AST_REC", "AST_REC\tKernelPhysicsControls.tyDepth\t"),
        (
            "nested AST_REC",
            "AST_REC\tKernelPhysicsControls.tySize.fieldsSize\tTrusted.MirAst.MirTy.brecOn_1",
        ),
        ("PTREE_FUN", "PTREE_FUN\tKernelPhysicsControls.handlers\n"),
        ("point-free PTREE_FUN", "PTREE_FUN\tKernelPhysicsControls.etaHandlers\n"),
        ("identity-alias PTREE_FUN", "PTREE_FUN\tKernelPhysicsControls.idHandlers\n"),
        ("let-alias PTREE_FUN", "PTREE_FUN\tKernelPhysicsControls.letHandlers\n"),
        ("let-body PTREE_FUN", "PTREE_FUN\tKernelPhysicsControls.letBodyHandlers\n"),
    ] {
        assert!(
            control_out.lines().any(|l| match needle.strip_suffix('\n') {
                Some(exact) => l == exact,
                None => l.starts_with(needle),
            }),
            "the census no longer reports {kind} for its positive control:\n{control_out}"
        );
    }

    let theory: Vec<&String> =
        modules.iter().filter(|(_, m)| m.root.ends_with("theory")).map(|(n, _)| n).collect();
    assert!(!theory.is_empty(), "no bundled theory modules found");
    let stdout = census.run("Anneal", theory);

    let allowed: BTreeSet<(&str, &str)> = ALLOWED_QUOT_SOUND_ENTRIES.iter().copied().collect();
    let mut seen_quot = BTreeSet::new();
    let mut problems = Vec::new();
    let mut sparse = None;
    let mut decls = None;
    for line in stdout.lines() {
        let fields: Vec<&str> = line.split('\t').collect();
        match fields.as_slice() {
            ["QUOT_ENTRY", entry, referrer] if allowed.contains(&(*entry, *referrer)) => {
                seen_quot.insert((*entry, *referrer));
            }
            ["QUOT_ENTRY", entry, referrer] => problems
                .push(format!("{referrer} refers to {entry}, which depends on `Quot.sound`")),
            ["PTREE_FUN", decl] => {
                problems.push(format!("the type or body of {decl} stores functions in a `PTree`"))
            }
            ["AST_REC", decl, rec] => {
                problems.push(format!("{decl} applies {rec} at a nonzero universe level"))
            }
            ["SPARSE", n] => sparse = Some(n.parse::<usize>().unwrap()),
            ["DECLS", n] => decls = Some(n.parse::<usize>().unwrap()),
            _ => problems.push(format!("unrecognized census output: {line}")),
        }
    }
    let sparse = sparse.expect("census reports a `_sparseCasesOn` count");
    let decls = decls.expect("census reports a declaration count");
    // Guard against a census that silently scanned nothing.
    assert!(decls > 0 && sparse > 0, "census scanned {decls} declarations, {sparse} helpers");
    if sparse > MAX_SPARSE_CASES_ON {
        problems.push(format!(
            "{sparse} `_sparseCasesOn` helpers exceed the bound of {MAX_SPARSE_CASES_ON}"
        ));
    } else if sparse < MAX_SPARSE_CASES_ON {
        problems.push(format!(
            "only {sparse} `_sparseCasesOn` helpers remain; lower `MAX_SPARSE_CASES_ON` to {sparse}"
        ));
    }
    for (entry, referrer) in allowed.difference(&seen_quot) {
        problems.push(format!(
            "{referrer} no longer refers to {entry}; remove the pair from `ALLOWED_QUOT_SOUND_ENTRIES`"
        ));
    }
    assert!(problems.is_empty(), "kernel-physics ratchet failed:\n{}", problems.join("\n"));
}

/// How to run `kernel_physics_census.lean` against the compiled modules.
struct Census<'a> {
    lean: &'a Path,
    lean_path: &'a str,
    sysroot: &'a Path,
    script: &'a Path,
}

impl Census<'_> {
    /// Runs the census over `modules`, scanning declarations from modules
    /// whose names start with `scan_prefix`, and returns its output.
    fn run<I, S>(&self, scan_prefix: &str, modules: I) -> String
    where
        I: IntoIterator<Item = S>,
        S: AsRef<std::ffi::OsStr>,
    {
        // `findSysroot` in the census prefers `LEAN_SYSROOT` over `PATH`.
        let output = Command::new(self.lean)
            .env("LEAN_PATH", self.lean_path)
            .env("LEAN_SYSROOT", self.sysroot)
            .arg("-j1")
            .arg("--run")
            .arg(self.script)
            .arg(scan_prefix)
            .args(modules)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        assert!(
            output.status.success(),
            "census failed:\n{stdout}{}",
            String::from_utf8_lossy(&output.stderr)
        );
        stdout
    }
}
