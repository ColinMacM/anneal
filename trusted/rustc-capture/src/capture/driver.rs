// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeMap, BTreeSet},
    io,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, OnceLock},
};

use rustc_abi::Endian;
use rustc_ast::expand::allocator::AllocatorKind;
use rustc_ast::{Attribute, Crate, MetaItem, MetaItemInner};
use rustc_data_structures::steal::Steal;
use rustc_driver::Compilation;
use rustc_feature::{
    ACCEPTED_LANG_FEATURES, EnabledLangFeature, EnabledLibFeature, Features, UNSTABLE_LANG_FEATURES,
};
use rustc_hir as hir;
use rustc_hir::LangItem;
use rustc_hir::attrs::AttributeKind;
use rustc_interface::interface;
use rustc_middle::mir;
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;
use rustc_session::EarlyDiagCtxt;
use rustc_session::config::{CrateType, ExternLocation, Externs, OptLevel, Options};
use rustc_span::def_id::{CrateNum, DefId, LOCAL_CRATE, LocalDefId};
use rustc_span::hygiene::{ExpnData, ExpnKind, LocalExpnId, MacroKind};
use rustc_span::source_map::{FileLoader, RealFileLoader};
use rustc_span::{DUMMY_SP, Symbol, kw, sym};
use rustc_target::spec::PanicStrategy as RustcPanicStrategy;

use crate::{Args, DeclaredExtern, Failure, ctfe, identity, ir};

use super::lowering::collect;
use super::scope::callable;

// RUSTC-WORKAROUND(#4365): fn-pointer query providers force a OnceLock hook.
// rustc query providers are function pointers, so the hook cannot borrow a
// callback instance. These cells hold one process's session authority and owned
// snapshots. They are initialized once before queries and never reused for a
// second capture, avoiding stale bodies or selectors from another compilation.
pub(super) type Provider = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> &'tcx Steal<mir::Body<'tcx>>;
pub(super) static DEFAULT_PROVIDER: OnceLock<Provider> = OnceLock::new();
pub(super) static CAPTURE_STARTED: OnceLock<()> = OnceLock::new();
pub(super) static OBSERVED_HOOK: Mutex<BTreeSet<u32>> = Mutex::new(BTreeSet::new());

/// The query returns `Steal<Body>` and later codegen queries consume it. Call
/// the original provider, record that it ran for this callable `LocalDefId`,
/// and return the exact original result without running CTFE inside the active
/// query frame (evaluating a self-referential `const fn`'s `const { ... }`
/// inside the hook would trigger a `rustc` query cycle `E0391`). Extraction
/// runs immediately after the query returns in `collect`, before codegen can
/// steal the body; `mir_for_ctfe` clones `ConstFn` bodies without stealing.
/// The compiler explicitly supports overriding this query: "can be overridden
/// by custom rustc drivers".
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L495-L503
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L567-L598
///
/// Early hook observation does not decide coverage. The independent compiler
/// census is enumerated in full before selecting or assembling any output.
pub(super) fn hook<'tcx>(tcx: TyCtxt<'tcx>, def: LocalDefId) -> &'tcx Steal<mir::Body<'tcx>> {
    let provider = DEFAULT_PROVIDER.get().expect("provider installed before queries");
    let original = provider(tcx, def);
    // Closure bodies are recorded too: capture extracts a static closure's
    // body as the callee of a lowered closure call.
    if callable(tcx.def_kind(def)) || tcx.def_kind(def) == rustc_hir::def::DefKind::Closure {
        OBSERVED_HOOK
            .lock()
            .expect("capture hook mutex poisoned")
            .insert(def.local_def_index.as_u32());
    }
    original
}

pub(super) fn override_queries(sess: &rustc_session::Session, providers: &mut Providers) {
    DEFAULT_PROVIDER
        .set(providers.queries.mir_drops_elaborated_and_const_checked)
        .expect("one compiler session per capture process");
    providers.queries.mir_drops_elaborated_and_const_checked = hook;
    ctfe::install_query_overrides(sess, providers);
}

#[derive(Default)]
pub(super) struct Reads {
    pub(super) files: BTreeMap<PathBuf, ir::SourceFile>,
    pub(super) refusals: Vec<String>,
    pub(super) tool_errors: Vec<String>,
}

pub(super) struct RecordingLoader {
    pub(super) reads: Arc<Mutex<Reads>>,
    pub(super) allowed: BTreeSet<PathBuf>,
    pub(super) directories: BTreeSet<PathBuf>,
    /// Absolute roots under which an undeclared text read is a diagnostic
    /// snippet probe for an imported standard-library source (see
    /// [`Self::is_snippet_probe`]), never an input of this compilation.
    pub(super) snippet_roots: Vec<PathBuf>,
    /// Set when `--extern` crates are declared: their imported sources keep
    /// whatever (absolute or relative) paths they were built at, so every
    /// undeclared text read is answered as a snippet probe (see
    /// [`Self::is_snippet_probe`]).
    pub(super) all_text_probes: bool,
}

impl RecordingLoader {
    pub(super) fn new(
        reads: Arc<Mutex<Reads>>,
        allowed: BTreeSet<PathBuf>,
        snippet_roots: Vec<PathBuf>,
    ) -> Self {
        // Directories are derived authority, not another ambient inventory.
        // Requiring every original parent prefix preserves normal ../ lookup
        // through declared ancestors without admitting missing/../file when an
        // unrelated ambient directory happens to appear.
        let directories = allowed
            .iter()
            .flat_map(|path| path.ancestors().skip(1).map(Path::to_path_buf))
            .collect();
        Self {
            reads,
            allowed,
            directories,
            snippet_roots,
            all_text_probes: false,
        }
    }

    // RUSTC-WORKAROUND(#4368): diagnostic snippet probes share the FileLoader.
    /// Classify an undeclared text read as a diagnostic snippet probe.
    ///
    /// To render a span in an imported crate, rustc's `SourceMap` re-reads
    /// that crate's source because "The compiler produces better error
    /// messages if the sources of dependencies are available", and it
    /// discards any failure:
    /// `self.file_loader.read_file(&local_path).ok()`. The file then stays
    /// marked absent, the same state as a sysroot without the `rust-src`
    /// component. The decoder names sysroot sources `/rustc/<commit>/...`
    /// or, when `rust-src` is installed, paths under the session's
    /// `real_rust_source_base_dir` (`<sysroot>/lib/rustlib/src/rust`).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/source_map.rs#L1058-L1083
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_metadata/src/rmeta/decoder.rs#L1784-L1793
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/config.rs#L2678-L2697
    ///
    /// Answering such a probe `NotFound` without a refusal lets a warning or
    /// error that points into the sysroot render (or report its own compiler
    /// failure) instead of failing as an undeclared read. No bytes are
    /// returned or recorded, so the probe cannot change what rustc compiles
    /// or enter the source binding. Every read that defines this crate's
    /// contents (crate root, `#[path]` modules, `include!`, `include_str!`)
    /// treats `NotFound` as a compiler error, so the probe roots cannot stand
    /// in for an input. Binary reads, other prefixes, and lexical `..` escapes
    /// out of a root stay hard refusals. So do relative paths: both decoder
    /// names are absolute, and resolving a relative read against the working
    /// directory would let ambient state decide the classification. The
    /// roots themselves are absolute and lexically normalized by
    /// [`snippet_roots`], so the component-wise prefix test compares like
    /// with like.
    pub(super) fn is_snippet_probe(&self, path: &Path) -> bool {
        if self.all_text_probes {
            return true;
        }
        if !path.is_absolute() {
            return false;
        }
        let Ok(normalized) = path.normalize_lexically() else {
            return false;
        };
        self.snippet_roots
            .iter()
            .any(|root| normalized.starts_with(root))
    }

    /// Resolve within the declared file-and-ancestor namespace. The standard
    /// normalizer works "without traversing the filesystem" and warns that
    /// lexical .. can differ when an intermediate component is a symlink.
    /// Check every parent prefix against derived directories, then open only
    /// the admitted normalized name. Neither missing prefixes nor undeclared
    /// aliases may acquire authority from ambient filesystem state.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std/src/path.rs#L3407-L3422
    ///
    /// This is a configured source namespace, not evidence that undeclared
    /// alternatives were absent in the original tree. The CLI stages regular
    /// files; direct capture callers must keep declared canonical inputs and
    /// their ancestors unchanged throughout the compiler session. These checks
    /// do not make filesystem mutation by a compromised host atomic or safe.
    pub(super) fn lookup(&self, path: &Path) -> io::Result<PathBuf> {
        let absolute = std::path::absolute(path)?;
        for parent in absolute.ancestors().skip(1) {
            let parent = parent.normalize_lexically().map_err(io::Error::other)?;
            if !self.directories.contains(&parent) {
                return Err(io::Error::other("undeclared source directory"));
            }
        }
        let path = absolute.normalize_lexically().map_err(io::Error::other)?;
        if !self.allowed.contains(&path) {
            return Err(io::Error::other("undeclared source filename"));
        }
        // Membership must precede filesystem queries: even a symlink to an
        // allowed target is invisible under an undeclared name. The canonical
        // name itself must still denote the declared regular file.
        if path.canonicalize()? != path || !path.is_file() {
            return Err(io::Error::other("declared source is not a canonical regular file"));
        }
        Ok(path)
    }

    pub(super) fn read_path(&self, path: &Path) -> io::Result<PathBuf> {
        match self.lookup(path) {
            Ok(path) => Ok(path),
            Err(cause) => {
                let error = format!("undeclared compiler read: {}: {cause}", path.display());
                // Missing module candidates are normal negative probes. An
                // actual denied read is different: compiler recovery must not
                // publish a capture after handling this I/O error.
                let mut reads =
                    self.reads.lock().map_err(|_| io::Error::other("input read mutex poisoned"))?;
                reads.refusals.push(error.clone());
                Err(io::Error::other(error))
            }
        }
    }

    pub(super) fn record(&self, path: &Path, bytes: &[u8], read_kind: &'static str) -> io::Result<()> {
        let path = path.canonicalize()?;
        let mut reads =
            self.reads.lock().map_err(|_| io::Error::other("input read mutex poisoned"))?;
        // Membership, not an empty-list convention, authorizes the read. Keep
        // refusals separately so a compiler recovery path cannot turn a denied
        // input into success merely by handling the loader's I/O error.
        if !self.allowed.contains(&path) {
            let error = format!("undeclared compiler read: {}", path.display());
            reads.refusals.push(error.clone());
            return Err(io::Error::other(error));
        }
        let sha256 = identity::sha256_bytes(bytes);
        if let Some(previous) = reads.files.get(&path) {
            if previous.sha256 != sha256 {
                let error = format!("input changed between compiler reads: {}", path.display());
                reads.refusals.push(error.clone());
                return Err(io::Error::other(error));
            }
        } else {
            reads.files.insert(path.clone(), ir::SourceFile { path, sha256, read_kind });
        }
        Ok(())
    }
}

/// Roots under which an undeclared text read is a sysroot snippet probe:
/// the compiler's virtual `/rustc/<commit>` prefix and, when the session
/// has one, `real_rust_source_base_dir`. rustc joins that directory onto
/// the sysroot and, if it is a symlink, will "Replace the symlink bootstrap
/// creates, with its destination" (`candidate = symlink_dest;`, the raw
/// `std::fs::read_link` result), so it may be relative or contain `.` and
/// `..` components.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/config.rs#L2678-L2697
///
/// A relative value is dropped rather than resolved against the working
/// directory. An absolute value is lexically normalized, as
/// `is_snippet_probe` normalizes the probed path, and dropped if
/// normalization fails. Dropping a root only turns its probes back into
/// hard refusals.
pub(super) fn snippet_roots(real_rust_source_base_dir: Option<&Path>) -> Vec<PathBuf> {
    let mut roots = vec![Path::new("/rustc").join(ir::COMPILER_COMMIT)];
    if let Some(real) = real_rust_source_base_dir
        && real.is_absolute()
        && let Ok(real) = real.normalize_lexically()
    {
        roots.push(real);
    }
    roots
}

/// Hash the exact bytes returned to rustc, before SourceMap normalization.
/// `FileLoader::read_file` must "return a String because we normalize source
/// files"; binary inputs have a separate read method and are recorded too.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/source_map.rs#L81-L96
impl FileLoader for RecordingLoader {
    fn file_exists(&self, path: &Path) -> bool {
        // FileLoader asks to "Query the existence of a file." rustc probes
        // both name.rs and name/mod.rs and rejects two visible candidates.
        // Answer in the same closed namespace as reads: ambient alternatives
        // must not change module choice or ambiguity without a declaration.
        // A negative probe is not a refused read and needs no recorded input.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/source_map.rs#L81-L84
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_expand/src/module.rs#L246-L264
        self.lookup(path).is_ok()
    }

    fn read_file(&self, path: &Path) -> io::Result<String> {
        if self.lookup(path).is_err() && self.is_snippet_probe(path) {
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                "imported standard-library source is not a capture input",
            ));
        }
        let path = self.read_path(path)?;
        let text = RealFileLoader.read_file(&path)?;
        self.record(&path, text.as_bytes(), "text")?;
        Ok(text)
    }

    fn read_binary_file(&self, path: &Path) -> io::Result<Arc<[u8]>> {
        let path = self.read_path(path)?;
        let bytes = RealFileLoader.read_binary_file(&path)?;
        self.record(&path, &bytes, "binary")?;
        Ok(bytes)
    }

    fn current_directory(&self) -> io::Result<PathBuf> {
        RealFileLoader.current_directory()
    }
}

pub(crate) struct CaptureArtifacts {
    pub(crate) manifest: ir::Manifest,
    pub(crate) ffi_exports: Option<crate::ffi_exports::FfiExportsManifest>,
    pub(crate) families_lean: Option<String>,
    pub(crate) families_shards: Vec<(usize, String)>,
}

pub(super) struct Callbacks<'a> {
    pub(super) args: &'a Args,
    pub(super) declared_env: &'a BTreeMap<String, String>,
    pub(super) declared_externs: &'a BTreeMap<String, DeclaredExtern>,
    pub(super) verified_sysroot: &'a Path,
    pub(super) verified_compiler: &'a identity::VerifiedCompiler,
    pub(super) scope: &'a ir::Scope,
    pub(super) reads: Arc<Mutex<Reads>>,
    pub(super) result: Option<Result<CaptureArtifacts, Failure>>,
}

impl rustc_driver::Callbacks for Callbacks<'_> {
    fn config(&mut self, config: &mut interface::Config) {
        crate::driver::configure(config);
        // Pin both explicit and default sysroot unconditionally to the
        // pre-verified logical sysroot so `rustc_session::filesearch` can
        // never fall back to `AT_FDCWD` `./lib/rustlib`.
        config.opts.sysroot.explicit = Some(self.verified_sysroot.to_path_buf());
        config.opts.sysroot.default = self.verified_sysroot.to_path_buf();
        if let Err(reason) = validate_compiler_options(
            &config.opts,
            self.args.crate_type.into(),
            self.args.panic.into(),
            self.args.overflow_checks,
            FeaturePolicy::of(self.args),
            self.declared_externs,
        ) {
            if let Ok(mut reads) = self.reads.lock() {
                reads.tool_errors.push(reason.clone());
            }
            EarlyDiagCtxt::new(config.opts.error_format).early_fatal(reason);
        }
        // Load every declared `--extern` even if nothing names it, so each
        // artifact passes the metadata admission gates in
        // `verify_sysroot_only_crates` rather than silently going unchecked.
        if !self.declared_externs.is_empty() {
            let mut forced = BTreeMap::new();
            for (name, entry) in config.opts.externs.iter() {
                let mut entry = entry.clone();
                entry.force = true;
                forced.insert(name.clone(), entry);
            }
            config.opts.externs = Externs::new(forced);
        }
        // Populate `rustc`'s logical compile-time environment directly instead
        // of mutating process environment variables or passing `--env-set`
        // through argv. `lookup_env` checks `cx.sess.opts.logical_env.get(var)`
        // before falling back to `std::env::var(var)`, so explicit `--env`
        // bindings override ambient values without exposing them to the
        // compiler process environment or response-file expansion.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/env.rs#L21-L29
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/config.rs#L1436
        for (key, value) in self.declared_env {
            config.opts.logical_env.insert(key.clone(), value.clone());
        }
        config.override_queries = Some(override_queries);
        // Imported sysroot sources appear under the compiler's virtual
        // `/rustc/<commit>` prefix or, with `rust-src` installed, under the
        // session's own `real_rust_source_base_dir`, which rustc derives from
        // the sysroot pinned above (following one symlink). Use the session
        // value rather than recomputing it so the roots match the decoder's
        // names. See `snippet_roots` and `RecordingLoader::is_snippet_probe`.
        //
        // An `--extern` crate's imported sources keep whatever paths it was
        // built at (absolute or relative), so with `--extern` every
        // undeclared text read is answered as a snippet probe. That stays
        // sound for the reason `is_snippet_probe` gives: no bytes are
        // returned, and every read that defines this crate's contents fails
        // to compile on `NotFound`.
        let mut loader = RecordingLoader::new(
            self.reads.clone(),
            self.args.source_file.iter().cloned().collect(),
            snippet_roots(config.opts.real_rust_source_base_dir.as_deref()),
        );
        loader.all_text_probes = !self.declared_externs.is_empty();
        config.file_loader = Some(Box::new(loader));
    }

    fn after_crate_root_parsing(
        &mut self,
        compiler: &interface::Compiler,
        krate: &mut Crate,
    ) -> Compilation {
        // Refuse operator-allowed features in the hard-ban floor first, so a
        // misconfigured allowlist is reported as such whatever the crate
        // enables.
        let policy = FeaturePolicy::of(self.args);
        if let FeaturePolicy::Normal(operator) = policy
            && let Err(reason) = check_operator_features(operator)
        {
            if let Ok(mut reads) = self.reads.lock() {
                reads.refusals.push(reason);
            }
            return Compilation::Stop;
        }
        // Reject `#![crate_type]` (other than a top-level restatement of
        // `--crate-type=lib`; see `crate_type_attr_matches`) and
        // `#![feature(rustc_private)]` (including under `#![cfg_attr]`) before
        // macro expansion so sysroot `rustc-dev` proc-macro dylibs can never
        // load or execute.
        if let Err(reason) = validate_crate_root_attrs(&krate.attrs, self.args.crate_type.into()) {
            if let Ok(mut reads) = self.reads.lock() {
                reads.refusals.push(reason);
            }
            return Compilation::Stop;
        }
        // Refuse `cfg(miri)` before macro expansion so Miri-only `#[cfg(miri)]`
        // branches or `#[cfg_attr(miri, ...)]` attributes cannot alter what is
        // compiled or captured.
        if let Err(reason) =
            check_no_cfg_miri(compiler.sess.config.iter().map(|(name, _)| name.as_str()))
        {
            if let Ok(mut reads) = self.reads.lock() {
                reads.refusals.push(reason);
            }
            return Compilation::Stop;
        }
        // Refuse any active `#![feature(...)]` outside the closed positive
        // allowlist before macro expansion, while leaving inactive
        // `#![cfg_attr(..., feature(...))]` lines (such as
        // `zerocopy/src/lib.rs` under default cfgs) untouched.
        if let Err(reason) = validate_active_crate_features(&compiler.sess, &krate.attrs, policy) {
            if let Ok(mut reads) = self.reads.lock() {
                reads.refusals.push(reason);
            }
            return Compilation::Stop;
        }
        Compilation::Continue
    }

    fn after_analysis<'tcx>(&mut self, _: &interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        self.result = Some(collect(tcx, self));
        // Continue through metadata/object emission and rustc's final check.
        // A candidate manifest is published only after the session returns
        // successfully, so errors after this callback still prohibit capture.
        // `run_compiler` finishes with "sess.dcx().abort_if_errors()".
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_interface/src/interface.rs#L491-L509
        Compilation::Continue
    }
}

/// Whether a top-level `#![crate_type = "..."]` restates the requested crate
/// type. Only `lib` and `rlib` on a `--crate-type=lib` capture qualify: both
/// parse to `CrateType::Rlib`, the default crate type, which capture already
/// passes on the command line. rustc reads the attribute only when the
/// command line names no crate type (`if base.is_empty()`), and
/// `validate_compiler_options` requires exactly the requested one there, so a
/// matching attribute selects nothing. Every other value, a non-literal
/// form, and any `crate_type` under `#![cfg_attr]` (which rustc itself
/// rejects when the predicate holds) stay refused before expansion.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_interface/src/passes.rs#L1429-L1449
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/attrs/data_structures.rs#L640-L677
pub(super) fn crate_type_attr_matches(meta: &MetaItem, expected: ir::CrateType) -> bool {
    expected == ir::CrateType::Lib
        && meta.path == sym::crate_type
        && matches!(meta.value_str(), Some(sym::lib | sym::rlib))
}

pub(super) fn validate_crate_root_meta(
    meta: &MetaItem,
    expected: ir::CrateType,
    top_level: bool,
) -> Result<(), String> {
    let last_ident = meta.path.segments.last().map(|seg| seg.ident.name);
    let admitted = top_level && crate_type_attr_matches(meta, expected);
    if last_ident == Some(sym::crate_type) && !admitted {
        return Err("crate-level #![crate_type] attributes are unsupported during capture".into());
    }
    if last_ident == Some(sym::feature)
        && let Some(items) = meta.meta_item_list()
    {
        for item in items {
            if item.has_name(sym::rustc_private) {
                return Err("#![feature(rustc_private)] is unsupported during capture".into());
            }
        }
    }
    if last_ident == Some(sym::cfg_attr)
        && let Some(items) = meta.meta_item_list()
    {
        for item in items.iter().skip(1) {
            if let MetaItemInner::MetaItem(nested) = item {
                validate_crate_root_meta(nested, expected, false)?;
            }
        }
    }
    // Inside a `cfg_attr`, `Attribute::meta` parses `unsafe(feature(..))` as
    // a meta item named `unsafe`, while `cfg_attr` expansion parses it as an
    // unsafe-wrapped `feature(..)` attribute, so check what it wraps.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_parse/src/parser/attr.rs#L321-L334
    if last_ident == Some(kw::Unsafe)
        && let Some(items) = meta.meta_item_list()
    {
        for item in items {
            if let MetaItemInner::MetaItem(nested) = item {
                validate_crate_root_meta(nested, expected, false)?;
            }
        }
    }
    Ok(())
}

/// `Attribute::meta` parses only parenthesized lists of meta items with
/// literal values, so it returns `None` for a whole `#![cfg_attr(..)]` if
/// any item uses a non-literal value such as `doc = concat!(..)`, while
/// rustc's own `cfg_attr` expansion accepts it. Refuse such `cfg_attr`,
/// `feature`, and `crate_type` attributes instead of skipping them, or a
/// `feature(rustc_private)` or `crate_type` item inside would go unchecked.
/// This also refuses harmless forms such as
/// `#![cfg_attr(not(doctest), doc = include_str!(..))]`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ast/src/attr/mod.rs#L288-L293
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_expand/src/config.rs#L248-L306
pub(super) fn validate_crate_root_attrs(attrs: &[Attribute], expected: ir::CrateType) -> Result<(), String> {
    for attr in attrs {
        if let Some(meta) = attr.meta() {
            validate_crate_root_meta(&meta, expected, true)?;
        } else if attr.has_name(sym::crate_type) {
            return Err(
                "crate-level #![crate_type] attributes are unsupported during capture".into()
            );
        } else if attr.has_name(sym::cfg_attr) || attr.has_name(sym::feature) {
            return Err("crate-level #![cfg_attr] or #![feature] attributes with \
                 unparsed (such as non-literal) arguments are unsupported during capture"
                .into());
        }
    }
    Ok(())
}

/// Version-pinned positive allowlist of crate-level `#![feature(...)]` gates
/// permitted under `--stdlib-crate core`.
///
/// Matches the exact set of `#![feature(...)]` declarations in the pinned
/// standard library crate root (`library/core/src/lib.rs`, sorted
/// lexicographically). Explicitly excludes post-capture-divergent and
/// host-loading gates such as `ergonomic_clones`, `rustc_private`, and
/// `custom_mir`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/lib.rs#L97-L194
pub(super) const STDLIB_CORE_ALLOWED_FEATURES: &[&str] = &[
    "aarch64_unstable_target_feature",
    "abi_unadjusted",
    "adt_const_params",
    "allow_internal_unsafe",
    "allow_internal_unstable",
    "arm_target_feature",
    "asm_experimental_arch",
    "auto_traits",
    "avx10_target_feature",
    "bstr_internals",
    "cfg_sanitize",
    "cfg_target_has_atomic",
    "cfg_target_has_reliable_f16_f128",
    "cfg_ub_checks",
    "const_carrying_mul_add",
    "const_closures",
    "const_cmp",
    "const_destruct",
    "const_eval_select",
    "const_precise_live_drops",
    "const_select_unpredictable",
    "const_trait_impl",
    "core_intrinsics",
    "coverage_attribute",
    "decl_macro",
    "deprecated_suggestion",
    "derive_const",
    "diagnostic_on_const",
    "diagnostic_on_unmatch_args",
    "disjoint_bitor",
    "doc_cfg",
    "doc_notable_trait",
    "extern_types",
    "f128",
    "f16",
    "field_projections",
    "freeze_impls",
    "fundamental",
    "funnel_shifts",
    "hexagon_target_feature",
    "intra_doc_pointers",
    "intrinsics",
    "lang_items",
    "link_cfg",
    "link_llvm_intrinsics",
    "loongarch_target_feature",
    "macro_metavar_expr",
    "macro_metavar_expr_concat",
    "marker_trait_attr",
    "min_specialization",
    "mips_target_feature",
    "movrs_target_feature",
    "multiple_supertrait_upcastable",
    "must_not_suspend",
    "negative_impls",
    "never_type",
    "no_core",
    "nvptx_target_feature",
    "offset_of_enum",
    "optimize_attribute",
    "panic_internals",
    "pattern_type_macro",
    "pattern_types",
    "pin_macro_internals",
    "powerpc_target_feature",
    "prelude_import",
    "repr_simd",
    "riscv_target_feature",
    "rtm_target_feature",
    "rustc_attrs",
    "rustdoc_internals",
    "s390x_target_feature",
    "sealed",
    "simd_ffi",
    "staged_api",
    "stmt_expr_attributes",
    "strict_provenance_lints",
    "trait_alias",
    "transparent_unions",
    "try_blocks",
    "ub_checks",
    "uint_carryless_mul",
    "unboxed_closures",
    "unsized_fn_params",
    "wasm_target_feature",
    "with_negative_coherence",
    "x86_amx_intrinsics",
];

/// Feature gates that stay refused on normal crates even when the operator
/// names them via `--allow-unstable-feature`, in addition to every enabled
/// feature that `rustc_feature` itself classifies as internal
/// (`Features::internal`: internal language features, `core_intrinsics`, and
/// library features ending in `_internal` or `_internals`).
///
/// `rustc_private` is an unstable language feature that `Features::internal`
/// does not classify as internal, yet it loads compiler dylibs into the
/// capture process. `ergonomic_clones` lets post-capture `optimize_use_clone`
/// diverge from captured MIR (see `collect`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_feature/src/unstable.rs#L187-L207
// RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls after capture.
// RUSTC-WORKAROUND(#4361): `rustc` exposes no internal-feature table, and
// its `Features::internal` misses `rustc_private`, so this list supplements
// it explicitly.
pub(super) const HARD_BANNED_FEATURES: &[&str] = &["ergonomic_clones", "rustc_private"];

/// The `#![feature(...)]` gates one capture may activate.
///
/// Normal crates admit no unstable feature by default. Enforcing a closed
/// positive allowlist (backed by expansion-time `-Zallow-features=` and
/// post-analysis `tcx.features()` inspection) prevents unmodeled nightly
/// features such as `ergonomic_clones`, `custom_mir`, `specialization`,
/// `const_eval_select`, `rustc_attrs`, `intrinsics`, `core_intrinsics`,
/// `generic_const_exprs`, and `adt_const_params` from altering lowering,
/// trait resolution, or post-capture codegen unless the operator names them.
/// Inactive `#![cfg_attr(..., feature(...))]` attributes (for example
/// `zerocopy/src/lib.rs` under default cfgs) remain admitted when their
/// configuration predicate evaluates to false.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_expand/src/config.rs#L50-L128
#[derive(Clone, Copy, Debug)]
pub(crate) enum FeaturePolicy<'a> {
    /// A normal crate admits exactly the unstable features named by
    /// `--allow-unstable-feature` (sorted and duplicate-free; empty by
    /// default). `cargo anneal verify` taints every receipt produced under a
    /// non-empty list, whether or not the crate enables those features.
    Normal(&'a [String]),
    /// `--stdlib-crate` admits its version-pinned feature set.
    Stdlib(ir::StdlibCrate),
}

impl<'a> FeaturePolicy<'a> {
    pub(crate) fn of(args: &'a Args) -> Self {
        match args.stdlib_crate {
            Some(krate) => Self::Stdlib(krate.into()),
            None => Self::Normal(&args.allow_unstable_feature),
        }
    }

    /// The exact `-Zallow-features` list, sorted as `rustc` stores it.
    pub(super) fn allowlist(self) -> Vec<&'a str> {
        match self {
            Self::Normal(operator) => operator.iter().map(String::as_str).collect(),
            Self::Stdlib(ir::StdlibCrate::Core) => STDLIB_CORE_ALLOWED_FEATURES.to_vec(),
        }
    }

    pub(super) fn allows(self, feature: &str) -> bool {
        match self {
            Self::Normal(operator) => {
                operator.binary_search_by(|allowed| allowed.as_str().cmp(feature)).is_ok()
            }
            Self::Stdlib(ir::StdlibCrate::Core) => {
                STDLIB_CORE_ALLOWED_FEATURES.binary_search(&feature).is_ok()
            }
        }
    }

    /// Whether this policy admits `#![feature(...)]` attributes naming
    /// language features that the pinned compiler has already stabilized
    /// (`ACCEPTED_LANG_FEATURES`, recorded with `stable_since: Some(_)`).
    ///
    /// Such an attribute activates no unstable behavior:
    /// `rustc_expand::config::features` records it before consulting
    /// `-Zallow-features`, and `check_unused_or_stable_features` only warns
    /// (`stable_features`). Normal crates admit it without taint (`collect`
    /// records it in `configuration.stabilized_features_present`), so a crate
    /// that keeps the attribute for older compilers still verifies here.
    /// `--stdlib-crate` keeps its exact pinned list. Stabilized library
    /// features get no such exemption from `rustc`, so they stay subject to
    /// the allowlist.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_expand/src/config.rs#L77-L98
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_passes/src/stability.rs#L958-L975
    // RUSTC-WORKAROUND(#4360): `-Zallow-features` exempts stabilized language
    // features but not stabilized library features; the lang-only exemption
    // here mirrors that asymmetry.
    pub(super) fn admits_stabilized_lang_features(self) -> bool {
        matches!(self, Self::Normal(_))
    }
}

/// Check every enabled crate feature against the closed positive allowlist of
/// `policy`.
///
/// Disallowed features are collected into a `BTreeSet` so diagnostics remain
/// deterministic across source order and repeated attributes.
pub(super) fn check_feature_allowlist<'a>(
    enabled: impl IntoIterator<Item = &'a str>,
    policy: FeaturePolicy<'_>,
) -> Result<(), String> {
    let disallowed: BTreeSet<&str> =
        enabled.into_iter().filter(|feat| !policy.allows(feat)).collect();
    if disallowed.is_empty() {
        return Ok(());
    }
    let scope_note = match policy {
        FeaturePolicy::Normal(_) => {
            "feature is not in the positive allowlist (see --allow-unstable-feature)"
        }
        FeaturePolicy::Stdlib(ir::StdlibCrate::Core) => {
            "feature is not in the pinned --stdlib-crate core allowlist"
        }
    };
    let extra = if disallowed.contains("ergonomic_clones") {
        " (post-capture optimize_use_clone can diverge from captured MIR)"
    } else {
        ""
    };
    let names: Vec<&str> = disallowed.into_iter().collect();
    if names.len() == 1 {
        Err(format!("#![feature({})] is unsupported during capture: {scope_note}{extra}", names[0]))
    } else {
        Err(format!(
            "#![feature({})] are unsupported during capture: {scope_note}{extra}",
            names.join(", ")
        ))
    }
}

/// Whether `name` belongs to the non-overridable hard-ban floor. `features`
/// must enable `name`: `Features::internal` panics on a name that is neither
/// enabled nor declared as a language feature.
// RUSTC-WORKAROUND(#4361): `Features::internal` panics on undeclared,
// unenabled names, so callers classify only enabled names (see
// `enabled_probe`).
pub(super) fn is_hard_banned(features: &Features, name: Symbol) -> bool {
    HARD_BANNED_FEATURES.contains(&name.as_str()) || features.internal(name)
}

pub(super) fn hard_ban_error(names: BTreeSet<&str>) -> Result<(), String> {
    if names.is_empty() {
        return Ok(());
    }
    let names: Vec<&str> = names.into_iter().collect();
    Err(format!(
        "#![feature({})] cannot be allowed during capture: compiler-internal and \
         capture-divergent features stay refused even under --allow-unstable-feature",
        names.join(", ")
    ))
}

/// Build a `Features` table enabling each of `names` the way
/// `rustc_expand::config::features` would if a crate enabled it: as an
/// unstable language feature when declared as one, and otherwise as a library
/// feature. Classifying with `rustc`'s own `Features::{internal, incomplete}`
/// keeps the hard-ban floor in step with the pinned compiler.
pub(super) fn enabled_probe(names: &[String]) -> (Features, Vec<Symbol>) {
    let mut probe = Features::default();
    let names: Vec<Symbol> = names.iter().map(|name| Symbol::intern(name)).collect();
    for &name in &names {
        if UNSTABLE_LANG_FEATURES.iter().any(|feat| feat.name == name) {
            probe.set_enabled_lang_feature(EnabledLangFeature {
                gate_name: name,
                attr_sp: DUMMY_SP,
                stable_since: None,
            });
        } else {
            probe.set_enabled_lib_feature(EnabledLibFeature { gate_name: name, attr_sp: DUMMY_SP });
        }
    }
    (probe, names)
}

/// Refuse operator-named features in the hard-ban floor before compilation
/// proceeds.
pub(super) fn check_operator_features(operator: &[String]) -> Result<(), String> {
    let (probe, names) = enabled_probe(operator);
    hard_ban_error(
        operator
            .iter()
            .zip(&names)
            .filter(|&(_, &name)| is_hard_banned(&probe, name))
            .map(|(name, _)| name.as_str())
            .collect(),
    )
}

/// `#![feature(...)]` gates classified from `tcx.features()`.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct ObservedFeatures {
    /// All enabled gated unstable features (sorted), populated across both
    /// normal and `--stdlib-crate` captures for Phase-0 tripwire predicates.
    pub(crate) tripwire_unstable: Vec<String>,
    /// Enabled unstable language and library features recorded in normal-crate
    /// manifests (sorted; empty on `--stdlib-crate` captures).
    pub(crate) manifest_unstable: Vec<String>,
    /// The subset of `manifest_unstable` that `rustc_feature` marks incomplete
    /// (empty on `--stdlib-crate` captures).
    pub(crate) manifest_incomplete: Vec<String>,
    /// Enabled language features that the pinned compiler has stabilized
    /// (empty on `--stdlib-crate` captures).
    pub(crate) manifest_stabilized: Vec<String>,
}

/// Verify that every feature recorded in `tcx.features()` is admitted by
/// `policy`, reporting all enabled gated unstable features for Phase-0
/// tripwires and normal-crate manifest taint fields.
///
/// `rustc_expand::config::features` populates `enabled_lang_features` (both
/// unstable features and already-accepted `ACCEPTED_LANG_FEATURES` with
/// `stable_since: Some(_)`) and `enabled_lib_features`, and mirrors their union
/// in `enabled_features`. Because `-Zallow-features` skips
/// `ACCEPTED_LANG_FEATURES`, this check classifies them explicitly (see
/// `FeaturePolicy::admits_stabilized_lang_features`) and holds every other
/// feature to the allowlist and, on normal crates, to the hard-ban floor.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_expand/src/config.rs#L77-L115
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_feature/src/unstable.rs#L46-L111
pub(crate) fn check_allowed_features(
    tcx: TyCtxt<'_>,
    policy: FeaturePolicy<'_>,
) -> Result<ObservedFeatures, String> {
    check_allowed_features_table(tcx.features(), policy)
}

pub(super) fn check_allowed_features_table(
    features: &Features,
    policy: FeaturePolicy<'_>,
) -> Result<ObservedFeatures, String> {
    // RUSTC-WORKAROUND(#4362): `tcx.features()` is crate-global with no record
    // of which items a feature affected, so observations (and the receipt
    // taint they back) are crate-level rather than per selected unit.
    let mut gated: BTreeSet<Symbol> = BTreeSet::new();
    let mut stabilized: BTreeSet<String> = BTreeSet::new();
    for feat in features.enabled_lang_features() {
        if feat.stable_since.is_some() && policy.admits_stabilized_lang_features() {
            stabilized.insert(feat.gate_name.as_str().to_owned());
        } else {
            gated.insert(feat.gate_name);
        }
    }
    gated.extend(features.enabled_lib_features().iter().map(|feat| feat.gate_name));
    // `enabled_features` should be exactly the union classified above; a
    // member outside it would otherwise escape both checks.
    for name in features.enabled_features() {
        if !gated.contains(name) && !stabilized.contains(name.as_str()) {
            return Err(format!("#![feature({name})] escaped feature classification"));
        }
    }
    if matches!(policy, FeaturePolicy::Normal(_)) {
        hard_ban_error(
            gated
                .iter()
                .filter(|&&name| is_hard_banned(features, name))
                .map(|name| name.as_str())
                .collect(),
        )?;
    }
    check_feature_allowlist(gated.iter().map(|name| name.as_str()), policy)?;
    let unstable: Vec<String> = gated
        .iter()
        .map(|name| name.as_str().to_owned())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if !matches!(policy, FeaturePolicy::Normal(_)) {
        return Ok(ObservedFeatures { tripwire_unstable: unstable, ..ObservedFeatures::default() });
    }
    let incomplete: BTreeSet<String> = gated
        .iter()
        .filter(|&&name| features.incomplete(name))
        .map(|name| name.as_str().to_owned())
        .collect();
    Ok(ObservedFeatures {
        tripwire_unstable: unstable.clone(),
        manifest_unstable: unstable,
        manifest_incomplete: incomplete.into_iter().collect(),
        manifest_stabilized: stabilized.into_iter().collect(),
    })
}

pub(super) fn meta_mentions_feature(meta: &MetaItem) -> bool {
    let last_ident = meta.path.segments.last().map(|seg| seg.ident.name);
    if last_ident == Some(sym::feature) {
        return true;
    }
    if last_ident == Some(sym::cfg_attr)
        && let Some(items) = meta.meta_item_list()
    {
        return items.iter().skip(1).any(|item| match item {
            MetaItemInner::MetaItem(nested) => meta_mentions_feature(nested),
            MetaItemInner::Lit(_) => false,
        });
    }
    if last_ident == Some(kw::Unsafe)
        && let Some(items) = meta.meta_item_list()
    {
        return items.iter().any(|item| match item {
            MetaItemInner::MetaItem(nested) => meta_mentions_feature(nested),
            MetaItemInner::Lit(_) => false,
        });
    }
    false
}

/// Evaluate only feature-bearing crate-root attributes through `rustc`'s own
/// `pre_configure_attrs` (`StripUnconfigured`) and check every active
/// `#![feature(...)]` against the closed positive allowlist before macro
/// expansion.
///
/// Limiting pre-configuration to attributes that mention `feature` avoids
/// duplicating lints on unrelated `#[cfg_attr]` attributes while matching
/// `rustc_interface::passes::create_and_enter_global_ctxt` on active vs.
/// inactive `#![cfg_attr(..., feature(...))]` predicates. If
/// `pre_configure_attrs` itself records compiler errors (such as a malformed
/// `cfg_attr` predicate), this function returns `Ok(())` so `rustc` reports
/// the compilation failure cleanly rather than masking it as an unsupported
/// refusal.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_interface/src/passes.rs#L925
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_expand/src/config.rs#L130-L144
pub(super) fn validate_active_crate_features(
    sess: &rustc_session::Session,
    attrs: &[Attribute],
    policy: FeaturePolicy<'_>,
) -> Result<(), String> {
    if sess.dcx().has_errors().is_some() {
        return Ok(());
    }
    let feature_attrs: Vec<Attribute> = attrs
        .iter()
        .filter(|attr| attr.meta().is_some_and(|meta| meta_mentions_feature(&meta)))
        .cloned()
        .collect();
    if feature_attrs.is_empty() {
        return Ok(());
    }
    let pre_configured = rustc_expand::config::pre_configure_attrs(sess, &feature_attrs);
    if sess.dcx().has_errors().is_some() {
        return Ok(());
    }
    let mut active_names = Vec::new();
    for attr in &pre_configured {
        if !attr.has_name(sym::feature) {
            continue;
        }
        let Some(meta) = attr.meta() else {
            return Err("crate-level #![feature] attribute with unparsed arguments is \
                 unsupported during capture"
                .into());
        };
        let Some(items) = meta.meta_item_list() else {
            return Err(
                "crate-level #![feature] attribute must list feature identifiers during capture"
                    .into(),
            );
        };
        for item in items {
            if !item.is_word() {
                return Err(
                    "crate-level #![feature] attribute must list feature identifiers during capture"
                        .into(),
                );
            }
            let Some(ident) = item.ident() else {
                return Err(
                    "crate-level #![feature] attribute must list feature identifiers during capture"
                        .into(),
                );
            };
            active_names.push(ident.name);
        }
    }
    let admits_stabilized = policy.admits_stabilized_lang_features();
    check_feature_allowlist(
        active_names
            .iter()
            .filter(|&&name| {
                !(admits_stabilized && ACCEPTED_LANG_FEATURES.iter().any(|feat| feat.name == name))
            })
            .map(|name| name.as_str()),
        policy,
    )
}

/// Verify that `-Zallow-features` matches the exact closed positive allowlist
/// of `policy`.
///
/// `rustc`'s `parse_opt_comma_list` parses `Some(s)` via
/// `s.split(',').map(|s| s.to_string()).collect()` and sorts the result, so an
/// empty `-Zallow-features=` parses to `Some(vec![""])` (which matches no
/// feature identifier in `rustc_expand::config::features`). Accept either
/// `Some([])` or `Some([""])` for an empty allowlist, and require an exact
/// element-for-element match for non-empty allowlists.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/options.rs#L1059-L1069
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_expand/src/config.rs#L87-L98
pub(super) fn validate_allow_features_option(opts: &Options, policy: FeaturePolicy<'_>) -> Result<(), String> {
    let expected = policy.allowlist();
    // RUSTC-WORKAROUND(#4360): `rustc` parses `-Zallow-features=` as
    // `Some([""])` rather than `Some([])`, so both spell the empty allowlist.
    let Some(actual) = opts.unstable_opts.allow_features.as_deref() else {
        return Err("-Zallow-features must be explicitly configured during capture".into());
    };
    let matches = if expected.is_empty() {
        actual.is_empty() || (actual.len() == 1 && actual[0].is_empty())
    } else {
        actual.len() == expected.len()
            && actual.iter().zip(&expected).all(|(got, want)| got == want)
    };
    if !matches {
        return Err(format!(
            "-Zallow-features disagreed with the capture allowlist (got {actual:?})"
        ));
    }
    Ok(())
}

/// Refuse `cfg(miri)` on every capture (both normal crates and
/// `--stdlib-crate`).
///
/// In the pinned standard library, `core::ub_checks::check_language_ub`
/// evaluates `!cfg!(miri) && intrinsics::ub_checks()` ("Disable UB checks in
/// Miri"), and real crates (such as `zerocopy/src/util/mod.rs` and
/// `zerocopy/src/pointer/ptr.rs`) branch on `#[cfg(miri)]` to substitute
/// Miri-only bodies or bypass checks that execute in non-Miri builds. Checking
/// the cfg name alone rejects both bare `--cfg miri` and key-value
/// `--cfg miri="..."`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ub_checks.rs#L96-L108
pub(super) fn check_no_cfg_miri<'a>(cfgs: impl IntoIterator<Item = &'a str>) -> Result<(), String> {
    if cfgs.into_iter().any(|name| name == "miri") {
        return Err(
            "cfg(miri) is forbidden during capture: it disables UB checks and selects Miri-only \
             branches"
                .into(),
        );
    }
    Ok(())
}

pub(super) fn validate_compiler_args(compiler_args: &[String]) -> Result<(), Failure> {
    for arg in compiler_args {
        if arg.starts_with('@') {
            return Err(Failure::tool("response-file arguments are forbidden during capture"));
        }
        if arg == "--extern" || arg.starts_with("--extern=") || arg == "-L" || arg.starts_with("-L")
        {
            return Err(Failure::tool(format!(
                "external crate and library search arguments are forbidden: {arg}"
            )));
        }
        if arg == "--env-set" || arg.starts_with("--env-set=") {
            return Err(Failure::tool(format!(
                "raw compiler --env-set arguments are forbidden: {arg}"
            )));
        }
        if arg == "--crate-type"
            || (arg.starts_with("--crate-type=")
                && !matches!(
                    arg.as_str(),
                    "--crate-type=lib" | "--crate-type=rlib" | "--crate-type=bin"
                ))
        {
            return Err(Failure::tool(format!("unsupported crate type during capture: {arg}")));
        }
        if arg == "-C"
            || arg == "-Cpanic"
            || (arg.starts_with("-Cpanic=")
                && !matches!(arg.as_str(), "-Cpanic=unwind" | "-Cpanic=abort"))
        {
            return Err(Failure::tool(format!(
                "unsupported panic or split -C compiler option during capture: {arg}"
            )));
        }
    }
    Ok(())
}

pub(super) fn rustc_crate_type(crate_type: ir::CrateType) -> CrateType {
    match crate_type {
        ir::CrateType::Lib => CrateType::Rlib,
        ir::CrateType::Bin => CrateType::Executable,
    }
}

/// Validate the captured compilation's optimization level (`-Copt-level=0`),
/// `-Zmir-opt-level=0`, debug-assertion, overflow-check, and UB-preservation
/// flags, returning the numeric optimization level encoded in
/// `ir::Configuration`.
///
/// `rustc` defines `OptLevel::No` as `"-Copt-level=0"`, computes
/// `"let debug_assertions = cg.debug_assertions.unwrap_or(opt_level ==`
/// `OptLevel::No);"`, and computes `Session::overflow_checks` as
/// `"self.opts.cg.overflow_checks.unwrap_or(self.opts.debug_assertions)"`.
/// Require explicit `-Coverflow-checks=no` (`Some(false)`) here so missing
/// flags cannot pass silently by defaulting through `debug_assertions`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/config.rs#L91-L105
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/config.rs#L2629-L2634
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/session.rs#L724-L726
pub(super) fn validate_profile_options(opts: &Options, expected_overflow_checks: bool) -> Result<u8, String> {
    let opt_level = match opts.optimize {
        OptLevel::No => 0,
        other @ (OptLevel::Less
        | OptLevel::More
        | OptLevel::Aggressive
        | OptLevel::Size
        | OptLevel::SizeMin) => {
            return Err(format!("-Copt-level=0 is required during capture (got {other:?})"));
        }
    };
    if opts.debug_assertions {
        return Err("-Cdebug-assertions=no is required during capture".into());
    }
    if opts.cg.overflow_checks != Some(expected_overflow_checks) {
        let expected_flag = if expected_overflow_checks {
            "-Coverflow-checks=yes"
        } else {
            "-Coverflow-checks=no"
        };
        return Err(format!(
            "{expected_flag} is required during capture (got {:?})",
            opts.cg.overflow_checks
        ));
    }
    // RUSTC-WORKAROUND(#4365): MIR UB checks survive only under this flag.
    if !opts.unstable_opts.mir_preserve_ub {
        return Err("-Zmir-preserve-ub must be enabled during capture".into());
    }
    if opts.unstable_opts.mir_opt_level != Some(0) {
        return Err(format!(
            "-Zmir-opt-level=0 is required during capture (got {:?})",
            opts.unstable_opts.mir_opt_level
        ));
    }
    if opts.incremental.is_some() {
        return Err("-Cincremental is forbidden during capture".into());
    }
    if !opts.unstable_opts.mir_enable_passes.is_empty() {
        return Err(format!(
            "-Zmir-enable-passes is forbidden during capture (got {:?})",
            opts.unstable_opts.mir_enable_passes
        ));
    }
    if opts.unstable_opts.inline_mir.is_some() {
        return Err(format!(
            "-Zinline-mir is forbidden during capture (got {:?})",
            opts.unstable_opts.inline_mir
        ));
    }
    if opts.unstable_opts.unsound_mir_opts {
        return Err("-Zunsound-mir-opts is forbidden during capture".into());
    }
    if opts.unstable_opts.ub_checks == Some(true) {
        return Err("-Zub-checks=yes is forbidden during capture".into());
    }
    Ok(opt_level)
}

/// Require the session's `--extern` entries to be exactly the declared ones,
/// each bound to its single staged artifact (by canonical path and inode).
/// With nothing declared, any `--extern` is refused.
pub(super) fn validate_session_externs(
    opts: &Options,
    declared_externs: &BTreeMap<String, DeclaredExtern>,
) -> Result<(), String> {
    let mut seen = 0;
    for (name, entry) in opts.externs.iter() {
        let Some(expected) = declared_externs.get(name) else {
            return Err(format!("undeclared external crate flag `--extern {name}` is forbidden"));
        };
        let ExternLocation::ExactPaths(paths) = &entry.location else {
            return Err(format!("--extern `{name}` must bind an exact artifact path"));
        };
        let mut paths = paths.iter();
        let (Some(path), None) = (paths.next(), paths.next()) else {
            return Err(format!("--extern `{name}` must bind exactly one artifact path"));
        };
        let path = path.canonicalized();
        if path != expected.path.as_path()
            || identity::regular_file_dev_ino(path).ok() != Some(expected.dev_ino)
        {
            return Err(format!("compiler session --extern `{name}` is not the staged artifact"));
        }
        seen += 1;
    }
    if seen != declared_externs.len() {
        return Err("compiler session dropped a declared --extern artifact".into());
    }
    Ok(())
}

pub(super) fn validate_compiler_options(
    opts: &Options,
    expected_crate_type: ir::CrateType,
    expected_panic: ir::PanicStrategy,
    expected_overflow_checks: bool,
    features: FeaturePolicy<'_>,
    declared_externs: &BTreeMap<String, DeclaredExtern>,
) -> Result<(), String> {
    if opts.sysroot.explicit.is_none() {
        return Err("explicit --sysroot is required during capture".into());
    }
    validate_session_externs(opts, declared_externs)?;
    if !opts.search_paths.is_empty() {
        return Err("library search path flags (-L) are forbidden during capture".into());
    }
    if !opts.libs.is_empty() {
        return Err("native library link flags (-l) are forbidden during capture".into());
    }
    let expected_rustc_ct = rustc_crate_type(expected_crate_type);
    if opts.crate_types.as_slice() != [expected_rustc_ct] {
        return Err(format!(
            "unsupported or mismatched crate types during capture: {:?}",
            opts.crate_types
        ));
    }
    let panic_ok = match expected_panic {
        ir::PanicStrategy::Unwind => {
            matches!(opts.cg.panic, None | Some(RustcPanicStrategy::Unwind))
        }
        ir::PanicStrategy::Abort => matches!(opts.cg.panic, Some(RustcPanicStrategy::Abort)),
    };
    if !panic_ok {
        return Err(format!(
            "panic strategy {:?} disagreed with configured strategy `{}`",
            opts.cg.panic,
            expected_panic.as_str()
        ));
    }
    let _ = validate_profile_options(opts, expected_overflow_checks)?;
    validate_allow_features_option(opts, features)?;
    if !opts.logical_env.is_empty() {
        return Err("raw compiler --env-set flags are forbidden during capture".into());
    }
    Ok(())
}

pub(super) fn collect_sysroot_lib_identities(
    sysroot: &Path,
    target: &str,
) -> Result<BTreeSet<(u64, u64)>, Failure> {
    let target_lib = sysroot.join("lib/rustlib").join(target).join("lib");
    if !target_lib.is_dir() {
        return Err(Failure::tool(format!(
            "target sysroot library directory missing: {}",
            target_lib.display()
        )));
    }
    let mut allowed = BTreeSet::new();
    let entries = std::fs::read_dir(&target_lib).map_err(Failure::io)?;
    for entry in entries {
        let entry = entry.map_err(Failure::io)?;
        if let Ok(dev_ino) = identity::regular_file_dev_ino(&entry.path()) {
            allowed.insert(dev_ino);
        }
    }
    if allowed.is_empty() {
        return Err(Failure::tool(format!(
            "no target libraries found in sysroot {}",
            target_lib.display()
        )));
    }
    Ok(allowed)
}

pub(super) struct ExternalCrate<'a> {
    pub(super) name: &'a str,
    pub(super) macros_only: bool,
    pub(super) has_rlib: bool,
    pub(super) has_dylib: bool,
    pub(super) has_sdylib: bool,
    pub(super) paths: &'a [&'a Path],
}

/// When `allow_dual_rlib_dylib` is true (specifically `CrateType::Bin`, where
/// `rustc_metadata::locator::Context::needs_crate_flavor` probes all flavors
/// and sysroot `std` carries both `.rlib` and `.so`), a sysroot crate with both
/// `rlib` and `dylib` artifacts is admitted provided every resolved artifact
/// resides inside `allowed_sysroot_ids`. Pure dynamic/proc-macro crates
/// (`!has_rlib`) and `CrateType::Lib` dylibs remain refused.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_metadata/src/locator.rs#L550-L561
pub(super) fn admit_external_crate<F>(
    krate: &ExternalCrate<'_>,
    allow_dual_rlib_dylib: bool,
    allowed_sysroot_ids: &BTreeSet<(u64, u64)>,
    stat_dev_ino: F,
) -> Result<(), Failure>
where
    F: Fn(&Path) -> io::Result<(u64, u64)>,
{
    if krate.macros_only || krate.name == "proc_macro" {
        return Err(Failure::unsupported(format!(
            "proc-macro or macro-only crate is unsupported: {}",
            krate.name
        )));
    }
    if krate.has_dylib && !(allow_dual_rlib_dylib && krate.has_rlib) {
        return Err(Failure::unsupported(format!(
            "dynamic library or proc-macro crate is unsupported: {}",
            krate.name
        )));
    }
    if krate.has_sdylib {
        return Err(Failure::unsupported(format!(
            "sdylib interface crate is unsupported: {}",
            krate.name
        )));
    }
    if krate.paths.is_empty() {
        return Err(Failure::unsupported(format!(
            "external crate lacks a resolved artifact path: {}",
            krate.name
        )));
    }
    for path in krate.paths {
        let dev_ino = stat_dev_ino(path).map_err(|error| {
            Failure::tool(format!(
                "cannot stat artifact for crate {} at {}: {error}",
                krate.name,
                path.display()
            ))
        })?;
        if !allowed_sysroot_ids.contains(&dev_ino) {
            return Err(Failure::unsupported(format!(
                "external crate {} resolved outside target sysroot: {}",
                krate.name,
                path.display()
            )));
        }
    }
    Ok(())
}

/// Whether a parsed `#![crate_type]` attribute that survived expansion is
/// admitted: it must name `Rlib` alone, and `Rlib` must be the requested
/// (and, checked by the caller, the session's only) crate type.
pub(super) fn parsed_crate_type_attr_admitted(types: &[CrateType], expected: CrateType) -> bool {
    expected == CrateType::Rlib
        && !types.is_empty()
        && types.iter().all(|ty| *ty == CrateType::Rlib)
}

/// Defense-in-depth sysroot-only and no-proc-macro gate run in
/// `after_analysis`, extended to declared `--extern` crates. Returns the
/// `CrateNum`s loaded from declared `--extern` artifacts.
///
/// Each declared artifact must load as its own crate (matched to its staged
/// inode) and pass the same proc-macro/dylib checks as sysroot crates. Its
/// metadata crate name may not be one of the reserved or listed
/// standard-library crate names (`crate::RESERVED_OR_SYSROOT_CRATE_NAMES`), so
/// name-keyed sysroot checks (such as `extract::core_or_alloc_def_path` and the
/// `std` allocator exemption) still mean the authenticated sysroot crate. It
/// may not be a compiler, panic, or profiler runtime or define a language item.
pub(super) fn verify_sysroot_only_crates(
    tcx: TyCtxt<'_>,
    sysroot: &Path,
    target: &str,
    expected_crate_type: ir::CrateType,
    declared_externs: &BTreeMap<String, DeclaredExtern>,
) -> Result<BTreeSet<CrateNum>, Failure> {
    let crate_types = tcx.crate_types();
    let expected_rustc_ct = rustc_crate_type(expected_crate_type);
    if crate_types != [expected_rustc_ct] {
        return Err(Failure::unsupported(format!(
            "unsupported or mismatched crate types during capture: {crate_types:?}"
        )));
    }
    // Defense in depth for the pre-expansion `validate_crate_root_attrs`.
    if tcx.hir_krate_attrs().iter().any(|attr| match attr {
        rustc_hir::Attribute::Parsed(rustc_hir::attrs::AttributeKind::CrateType(types)) => {
            !parsed_crate_type_attr_admitted(types, expected_rustc_ct)
        }
        other => other.has_name(rustc_span::sym::crate_type),
    }) {
        return Err(Failure::unsupported(
            "crate-level #![crate_type] attributes are unsupported during capture",
        ));
    }
    if tcx.proc_macro_decls_static(()).is_some() {
        return Err(Failure::unsupported("proc-macro declarations are unsupported during capture"));
    }
    validate_session_externs(&tcx.sess.opts, declared_externs).map_err(Failure::tool)?;
    if !tcx.sess.opts.search_paths.is_empty() || !tcx.sess.opts.libs.is_empty() {
        return Err(Failure::tool(
            "library search paths (-L) and native library flags (-l) are forbidden during capture",
        ));
    }
    let allowed_ids = collect_sysroot_lib_identities(sysroot, target)?;
    let declared_by_id = index_declared_externs(declared_externs, &allowed_ids)?;
    let mut declared_cnums = BTreeSet::new();
    let mut sysroot_crates = Vec::new();
    for &cnum in tcx.crates(()) {
        let crate_name = tcx.crate_name(cnum);
        let dep_kind = tcx.crate_dep_kind(cnum);
        let source = tcx.used_crate_source(cnum);
        let extern_paths = tcx.crate_extern_paths(cnum);
        let mut paths: Vec<&Path> = source.paths().map(PathBuf::as_path).collect();
        for path in extern_paths {
            if !paths.contains(&path.as_path()) {
                paths.push(path.as_path());
            }
        }
        let external = ExternalCrate {
            name: crate_name.as_str(),
            macros_only: dep_kind.macros_only(),
            has_rlib: source.rlib.is_some(),
            has_dylib: source.dylib.is_some(),
            has_sdylib: source.sdylib_interface.is_some(),
            paths: &paths,
        };
        let declared = paths
            .first()
            .and_then(|path| identity::regular_file_dev_ino(path).ok())
            .and_then(|id| declared_by_id.get(&id));
        if let Some(ext) = declared {
            let is_runtime = tcx.is_compiler_builtins(cnum)
                || tcx.is_panic_runtime(cnum)
                || tcx.is_profiler_runtime(cnum);
            admit_declared_extern(
                &external,
                is_runtime,
                ext.dev_ino,
                identity::regular_file_dev_ino,
            )?;
            declared_cnums.insert(cnum);
        } else {
            admit_external_crate(
                &external,
                expected_crate_type == ir::CrateType::Bin,
                &allowed_ids,
                identity::regular_file_dev_ino,
            )?;
            sysroot_crates.push((cnum, crate_name));
        }
    }
    let sysroot_crates: Vec<(CrateNum, &str)> =
        sysroot_crates.iter().map(|(cnum, name)| (*cnum, name.as_str())).collect();
    check_extern_crate_graph(
        declared_externs.len(),
        &declared_cnums,
        &sysroot_crates,
        tcx.lang_items().iter().map(|(lang_item, def_id)| (lang_item, def_id.krate)),
    )?;
    Ok(declared_cnums)
}

/// Map each declared `--extern` by its staged inode, refusing one whose
/// caller-supplied path is itself a target sysroot artifact.
pub(super) fn index_declared_externs<'a>(
    declared_externs: &'a BTreeMap<String, DeclaredExtern>,
    allowed_sysroot_ids: &BTreeSet<identity::DevIno>,
) -> Result<BTreeMap<identity::DevIno, &'a DeclaredExtern>, Failure> {
    let mut by_id = BTreeMap::new();
    for (name, ext) in declared_externs {
        if allowed_sysroot_ids.contains(&ext.source_dev_ino) {
            return Err(Failure::unsupported(format!(
                "--extern `{name}` cannot name a target sysroot artifact"
            )));
        }
        by_id.insert(ext.dev_ino, ext);
    }
    Ok(by_id)
}

/// Admission for a crate loaded from a declared `--extern` artifact: the
/// checks [`admit_external_crate`] applies to sysroot crates, against its
/// staged inode, plus a non-reserved metadata crate name and no runtime role.
pub(super) fn admit_declared_extern<F>(
    krate: &ExternalCrate<'_>,
    is_runtime: bool,
    staged_id: identity::DevIno,
    stat_dev_ino: F,
) -> Result<(), Failure>
where
    F: Fn(&Path) -> io::Result<identity::DevIno>,
{
    if crate::RESERVED_OR_SYSROOT_CRATE_NAMES.contains(&krate.name) {
        return Err(Failure::unsupported(format!(
            "--extern crate cannot use reserved or sysroot crate name `{}`",
            krate.name
        )));
    }
    if is_runtime {
        return Err(Failure::unsupported(format!(
            "--extern crate `{}` cannot be a compiler, panic, or profiler runtime",
            krate.name
        )));
    }
    admit_external_crate(krate, false, &BTreeSet::from([staged_id]), stat_dev_ino)
}

/// Sysroot crates whose dependencies all have reserved names (`core` has
/// none; `compiler_builtins` depends on `core`; `alloc` on `core` and
/// `compiler_builtins`), so none of them can depend on an `--extern` crate.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/Cargo.toml
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/Cargo.toml#L17-L19
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/compiler-builtins/compiler-builtins/Cargo.toml#L30-L31
const SYSROOT_CRATES_WITH_RESERVED_DEPS: &[&str] = &["core", "compiler_builtins", "alloc"];

/// Crate-graph checks once every loaded crate is admitted: each declared
/// `--extern` loaded as its own crate, none defines a language item, and no
/// sysroot crate can have bound one of its dependencies to an `--extern`
/// crate (which would let an `--extern` artifact replace a sysroot crate's
/// private dependency, such as `libc`).
///
/// `rustc` resolves a dependency of a crate being loaded either to an
/// already-registered crate with the same name and SVH (`existing_match`, or
/// the same check in `load`) or by searching library paths, which never
/// include `--extern` artifacts for dependencies (`exact_paths` is filled
/// only when `hash.is_none()`) and, with `-L` forbidden, cover only the
/// sysroot. Crate numbers are allocated in registration order, and a crate's
/// number is allocated immediately before its dependencies are resolved. So
/// a sysroot crate can depend on an `--extern` crate only if its number is
/// larger. Crates `rustc` loads with the standard library precede every
/// `--extern`; a later sysroot crate is admitted only if all its
/// dependencies have reserved names, which no `--extern` crate may have.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_metadata/src/creader.rs#L206-L227
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_metadata/src/creader.rs#L557-L575
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_metadata/src/creader.rs#L597-L645
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_metadata/src/creader.rs#L867-L892
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_metadata/src/locator.rs#L323-L333
pub(super) fn check_extern_crate_graph(
    declared_count: usize,
    extern_cnums: &BTreeSet<CrateNum>,
    sysroot_crates: &[(CrateNum, &str)],
    lang_items: impl IntoIterator<Item = (LangItem, CrateNum)>,
) -> Result<(), Failure> {
    if extern_cnums.len() != declared_count {
        return Err(Failure::unsupported(
            "a declared --extern artifact was not loaded as its own crate (it duplicates another \
             loaded crate) and cannot be checked",
        ));
    }
    if let Some((lang_item, _)) =
        lang_items.into_iter().find(|(_, krate)| extern_cnums.contains(krate))
    {
        return Err(Failure::unsupported(format!(
            "--extern crate defines language item {lang_item:?}"
        )));
    }
    let Some(&first_extern) = extern_cnums.first() else {
        return Ok(());
    };
    for &(cnum, name) in sysroot_crates {
        if cnum > first_extern && !SYSROOT_CRATES_WITH_RESERVED_DEPS.contains(&name) {
            return Err(Failure::unsupported(format!(
                "sysroot crate `{name}` was loaded after an --extern crate and could depend on \
                 it; load the sysroot crates that use it before any --extern crate"
            )));
        }
    }
    Ok(())
}

/// Policy for the library selected-unit capabilities `--extern` and
/// `--allow-pruned-native-libraries`. Native-library directives (crate-local
/// `#[link]` or `-l`, or those of an `--extern` crate) carry unmodeled
/// link-time obligations, so they need the explicit opt-in. Returns whether
/// such directives were admitted, as recorded in
/// `configuration.pruned_native_libraries`.
pub(super) fn check_extern_capabilities(
    selected_lib: bool,
    has_externs: bool,
    allow_native: bool,
    local_native: bool,
    extern_native: bool,
) -> Result<bool, Failure> {
    if (has_externs || allow_native) && !selected_lib {
        return Err(Failure::unsupported(
            "--extern and --allow-pruned-native-libraries require a library selected-unit capture",
        ));
    }
    if local_native && !allow_native {
        return Err(Failure::unsupported("crate-local native libraries are unsupported"));
    }
    if extern_native && !allow_native {
        return Err(Failure::unsupported(
            "--extern crate native libraries are unsupported without \
             --allow-pruned-native-libraries",
        ));
    }
    Ok(local_native || extern_native)
}

/// Verify that the active compiler session's logical sysroot matches the
/// pre-verified logical path and still resolves to the directory `(st_dev,
/// st_ino)` recorded before `identity::verify_compiler` ran.
pub(super) fn verify_session_sysroot(
    session_sysroot: &Path,
    verified_sysroot: &Path,
    verified_sysroot_id: identity::DevIno,
) -> Result<PathBuf, Failure> {
    let sysroot = identity::normalize_logical_sysroot(session_sysroot)?;
    let session_sysroot_id = identity::dir_dev_ino(&sysroot).map_err(Failure::io)?;
    if sysroot != verified_sysroot || session_sysroot_id != verified_sysroot_id {
        return Err(Failure::tool("compiler session sysroot diverged from verified sysroot"));
    }
    Ok(sysroot)
}

/// Verify that every compile-time environment variable read recorded in
/// `tcx.sess.env_depinfo` matches an explicitly declared `--env KEY=VALUE`
/// binding.
///
/// `rustc` records `(var, value.as_ref().ok().copied())` for both `env!` and
/// `option_env!`, including absent variables (`None`). Requiring every
/// observed key to exist in `declared` with an exact `Some(expected)` match
/// keeps undeclared reads—whether present or absent in the ambient
/// environment—fail-closed while permitting explicitly bound values.
pub(super) fn check_env_depinfo<'a>(
    declared: &BTreeMap<String, String>,
    observed: impl IntoIterator<Item = (&'a str, Option<&'a str>)>,
) -> Result<(), Failure> {
    let mut entries: Vec<(&'a str, Option<&'a str>)> = observed.into_iter().collect();
    entries.sort_unstable();
    for (name, value) in entries {
        let Some(expected) = declared.get(name) else {
            return Err(Failure::unsupported(format!(
                "environment-dependent source inputs are unsupported: undeclared variable {name}"
            )));
        };
        if value != Some(expected.as_str()) {
            return Err(Failure::unsupported(format!(
                "environment-dependent source inputs are unsupported: observed value for {name} \
                 disagreed with declared --env binding"
            )));
        }
    }
    Ok(())
}

pub(super) struct CheckedProfileConfig {
    pub(super) opt_level: u8,
    pub(super) debug_assertions: bool,
    pub(super) overflow_checks: bool,
    pub(super) mir_preserve_ub: bool,
    pub(super) pointer_bits: u64,
    pub(super) endian: &'static str,
}

pub(super) fn checked_target_profile(
    pointer_bits: u64,
    endian: Endian,
) -> Result<(u64, &'static str), Failure> {
    match endian {
        Endian::Little if pointer_bits == 64 => Ok((pointer_bits, "little")),
        Endian::Little | Endian::Big => {
            Err(Failure::unsupported("only 64-bit little-endian targets are modeled"))
        }
    }
}

/// The target ABI alignments, in bytes, that `Trusted.MirSemantics.Layout`
/// hard-codes, as `(data-layout field, required alignment)`.
///
/// `intLayout` gives `i8`..`i128` their natural alignments and `isize` the
/// `i64` alignment (the pointer-sized integer on the checked 64-bit target).
/// `rustc` takes integer alignment from these fields ("I8 => dl.i8_align, ...
/// I128 => dl.i128_align,"); `bool` and `char` are `I8` and `I32` scalars.
/// `layoutOfTyV2` gives thin and wide pointers alignment 8, the
/// `pointer_align()` of the default address space. `overflowPairLayout` and
/// the `RangeTo<usize>`/`RangeFrom<usize>` layouts assume `aggregate_align`
/// raises no alignment (univariant layouts start from "let mut align = if
/// pack.is_some() { dl.i8_align } else { dl.aggregate_align };", and
/// `scalar_pair` applies `.max(dl.aggregate_align)`).
///
/// Profile v2 observes these alignments: reads and writes check them, and
/// entry arguments are assumed to satisfy them. So capture refuses any target
/// whose data layout differs rather than modeling it with the wrong values.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L262-L271
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L714-L719
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1240-L1250
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/layout.rs#L1108
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/layout/simple.rs#L94
pub(super) const MODELED_TARGET_ALIGNMENTS: [(&str, u64); 7] = [
    ("i8_align", 1),
    ("i16_align", 2),
    ("i32_align", 4),
    ("i64_align", 8),
    ("i128_align", 16),
    ("pointer_align", 8),
    ("aggregate_align", 1),
];

/// Check the target's ABI alignments, in [`MODELED_TARGET_ALIGNMENTS`] order,
/// against the alignments the semantics hard-codes.
pub(super) fn checked_target_alignments(actual: [u64; 7]) -> Result<(), Failure> {
    for ((field, required), got) in MODELED_TARGET_ALIGNMENTS.iter().zip(actual) {
        if got != *required {
            return Err(Failure::unsupported(format!(
                "target data layout {field} is {got} bytes; only {required}-byte \
                 alignment is modeled"
            )));
        }
    }
    Ok(())
}

/// Validate and derive the captured target and compiler-flag profile from
/// the active `TyCtxt` rather than hardcoding literals in `ir::Configuration`.
///
/// Check `tcx.sess.overflow_checks()` directly alongside `tcx.sess.opts`
/// because MIR building (`"check_overflow |= tcx.sess.overflow_checks();"`)
/// and `cfg(overflow_checks)` read that resolved session predicate.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_build/src/builder/mod.rs#L759-L760
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/config/cfg.rs#L194-L214
pub(super) fn verified_profile_config(
    tcx: TyCtxt<'_>,
    expected_overflow_checks: bool,
) -> Result<CheckedProfileConfig, Failure> {
    // `pointer_size` is the compiler's "pointer size in the default data
    // address space". `endian` is the "Endianness of the target, which must
    // match cfg(target-endian)", set to `Endian::Little` by the data-layout
    // specification `"e"`. The owned syntax fixes both that width and
    // endianness; neither a host-width guess nor a target-name heuristic
    // supplies them.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L674-L678
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L259-L260
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L444
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L752-L756
    let (pointer_bits, endian) =
        checked_target_profile(tcx.data_layout.pointer_size().bits(), tcx.data_layout.endian)?;
    let dl = &tcx.data_layout;
    checked_target_alignments([
        dl.i8_align.bytes(),
        dl.i16_align.bytes(),
        dl.i32_align.bytes(),
        dl.i64_align.bytes(),
        dl.i128_align.bytes(),
        dl.pointer_align().abi.bytes(),
        dl.aggregate_align.bytes(),
    ])?;
    let opt_level =
        validate_profile_options(&tcx.sess.opts, expected_overflow_checks).map_err(Failure::tool)?;
    let debug_assertions = tcx.sess.opts.debug_assertions;
    let overflow_checks = tcx.sess.overflow_checks();
    if overflow_checks != expected_overflow_checks {
        let expected_flag = if expected_overflow_checks {
            "-Coverflow-checks=yes"
        } else {
            "-Coverflow-checks=no"
        };
        return Err(Failure::tool(format!(
            "{expected_flag} is required during capture"
        )));
    }
    if tcx.sess.ub_checks() {
        return Err(Failure::tool("runtime UB checks (-Zub-checks) must be disabled during capture"));
    }
    if tcx.sess.mir_opt_level() != 0 {
        return Err(Failure::tool(format!(
            "-Zmir-opt-level=0 is required during capture (session mir_opt_level={})",
            tcx.sess.mir_opt_level()
        )));
    }
    let mir_preserve_ub = tcx.sess.opts.unstable_opts.mir_preserve_ub;
    Ok(CheckedProfileConfig {
        opt_level,
        debug_assertions,
        overflow_checks,
        mir_preserve_ub,
        pointer_bits,
        endian,
    })
}

/// Admit the explicit `--stdlib-crate` capability only for the exact crate it
/// names, compiled in the configuration whose language items the extractor
/// can trust.
///
/// Ordinary crates must not define language items: a crate-local `#[lang]`
/// item would change what compiler-generated MIR means. A standard-library
/// crate legitimately defines them, so the capability admits them only when
/// all of the following hold:
///
/// - The local crate is the named crate (`core`), compiled as a library from
///   selected roots (whole-crate scope is unmodeled for it).
/// - No other crate is loaded (`tcx.crates(())` is empty), so every language
///   item the compilation uses is a definition in the captured sources.
///   `core` is `#![no_core]` and links nothing.
/// - `cfg(miri)` is not set. `core::ub_checks::check_language_ub` computes
///   its runtime answer as `!cfg!(miri) && intrinsics::ub_checks()` ("Disable
///   UB checks in Miri"), so `cfg(miri)` would remove the
///   `assert_unsafe_precondition!` checks that standard-library verification
///   relies on, even though the manifest would record the cfg.
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ub_checks.rs#L96-L108
/// - Every language item the extractor gives special meaning has the shape
///   that meaning assumes ([`check_local_ordering`]). Other language items
///   reach the captured program only through compiler-generated MIR, which
///   capture translates 1:1 like any other MIR.
///
/// The last condition holds only because the extractor's admitted subset is
/// narrow: it refuses returning calls, `Drop`, `Assert`, references, and
/// boxes. Before the extractor admits a construct whose meaning depends on a
/// language item (for example the `panic_*` items behind `Assert`,
/// `drop_in_place`, `UnsafeCell`/`Freeze` for retags, or `owned_box`), add a
/// structural check of the local definition here, as for `Ordering`;
/// otherwise a crate named `core` could supply a forged definition.
pub(super) fn check_stdlib_capability(
    tcx: TyCtxt<'_>,
    stdlib_crate: ir::StdlibCrate,
    crate_type: ir::CrateType,
    scope: &ir::Scope,
) -> Result<(), Failure> {
    let crate_name = tcx.crate_name(LOCAL_CRATE);
    if crate_name.as_str() != stdlib_crate.crate_name() {
        return Err(Failure::unsupported(format!(
            "--stdlib-crate {} does not match crate name {crate_name}",
            stdlib_crate.crate_name()
        )));
    }
    if crate_type != ir::CrateType::Lib || !matches!(scope, ir::Scope::SelectedUnit { .. }) {
        return Err(Failure::unsupported(
            "--stdlib-crate requires a library crate and selected roots",
        ));
    }
    if !tcx.crates(()).is_empty() {
        return Err(Failure::unsupported(
            "--stdlib-crate core requires a compilation that loads no other crate",
        ));
    }
    check_no_cfg_miri(tcx.sess.config.iter().map(|(name, _)| name.as_str()))
        .map_err(Failure::unsupported)?;
    check_local_ordering(tcx)
}

/// `extract::ty` maps the `Ordering` language item to
/// `Trusted.MirAst.MirTy.ordering`, whose values are exactly `Less`,
/// `Equal`, and `Greater` at `-1_i8`, `0_i8`, and `1_i8`. A dependency's
/// `Ordering` comes from the authenticated sysroot; a crate-local one is
/// checked against that shape here instead of being trusted by name. The
/// pinned definition reads: "This is a lang item only so that `BinOp::Cmp` in
/// MIR can return it. It has no special behavior, but does require that the
/// three variants `Less`/`Equal`/`Greater` remain `-1_i8`/`0_i8`/`+1_i8`
/// respectively."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L400-L415
pub(super) fn check_local_ordering(tcx: TyCtxt<'_>) -> Result<(), Failure> {
    let Some(def) = tcx.lang_items().get(LangItem::OrderingEnum) else {
        return Ok(());
    };
    if !def.is_local() {
        return Ok(());
    }
    let adt = tcx.adt_def(def);
    let variants: Vec<(String, u128, bool)> = if adt.is_enum() {
        adt.discriminants(tcx)
            .map(|(index, discr)| {
                let variant = adt.variant(index);
                let fieldless = variant.fields.is_empty()
                    && variant.ctor_kind() == Some(rustc_hir::def::CtorKind::Const);
                (variant.name.to_string(), discr.val, fieldless)
            })
            .collect()
    } else {
        Vec::new()
    };
    // Only a plain `#[repr(i8)]` is modeled; `align`, `packed`, `C`,
    // `transparent`, or `simd` would change the layout `MirTy.ordering`
    // assumes.
    let repr = adt.repr();
    let repr_i8 = repr.int == Some(rustc_abi::IntegerType::Fixed(rustc_abi::Integer::I8, true))
        && repr.align.is_none()
        && repr.pack.is_none()
        && !repr.c()
        && !repr.transparent()
        && !repr.simd();
    if ordering_shape_matches(tcx.generics_of(def).count(), repr_i8, &variants) {
        Ok(())
    } else {
        Err(Failure::unsupported(format!(
            "crate-local Ordering language item {} does not have the modeled shape",
            tcx.def_path_str(def)
        )))
    }
}

/// `Discr::val` is the "Bit representation of the discriminant (e.g.,
/// `-1i8` is `0xFF_u128`)", so `Less = -1` under `repr(i8)` is `0xff`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L35-L37
pub(super) fn ordering_shape_matches(
    generic_count: usize,
    repr_i8: bool,
    variants: &[(String, u128, bool)],
) -> bool {
    const EXPECTED: [(&str, u128); 3] = [("Less", 0xff), ("Equal", 0), ("Greater", 1)];
    generic_count == 0
        && repr_i8
        && variants.len() == EXPECTED.len()
        && variants.iter().zip(EXPECTED).all(
            |((name, value, fieldless), (expected_name, expected_value))| {
                *fieldless && name == expected_name && *value == expected_value
            },
        )
}

pub(super) fn builtin_macro_symbol(tcx: TyCtxt<'_>, macro_def_id: DefId) -> Option<Symbol> {
    rustc_hir::find_attr!(
        tcx,
        macro_def_id,
        RustcBuiltinMacro { builtin_name, .. } => builtin_name.unwrap_or_else(|| tcx.item_name(macro_def_id))
    )
}

// RUSTC-WORKAROUND(#4502): HygieneData::local_expn_data is private.
/// Refuse crate-local expansions of built-in source-location and module-path
/// macros (`file!`, `line!`, `column!`, `module_path!`).
///
/// `expand_file`, `expand_line`, and `expand_column` attach the outermost
/// root-context `topmost` span to the emitted literal, and `concat!(file!())`
/// folds the literal eagerly during macro expansion, so HIR spans alone do not
/// retain the built-in macro mark; meanwhile `use core::file as alias;` with
/// `alias!()` records `ExpnKind::Macro(Bang, "alias")` while preserving
/// `expn_data.macro_def_id = Some(core_file_def_id)`. Scanning every crate-
/// local `LocalExpnId` in `HygieneData` and resolving `macro_def_id`'s
/// `#[rustc_builtin_macro]` attribute catches direct, `macro_rules!`-nested,
/// `concat!`-folded, and `use`-aliased invocations without rejecting ordinary
/// user-defined `macro_rules!` of the same name.
///
/// `HygieneData::local_expn_data` is private in `rustc_span`, so after macro
/// expansion and analysis have completed (`after_analysis` in non-incremental
/// capture), allocate one `ExpnKind::Root` sentinel ID to bound
/// `1..sentinel.as_u32()`. `LocalExpnId::fresh_empty` pushes
/// `(None, ExpnHash(Fingerprint::ZERO))` in lockstep with `local_expn_data`,
/// whereas `HygieneData::new` reserves `ExpnHash(Fingerprint::ZERO)`
/// (`is_root()`) exclusively for `LocalExpnId::ROOT` (`0`) and `fresh` /
/// `set_expn_data` assign unique non-root `ExpnHash` values. Checking
/// `expn_hash().is_root()` first rejects any unfilled `fresh_empty()` slot
/// with `Failure::unsupported` without triggering `expn_data()`'s `expect`
/// panic or `rustc`'s ICE hook.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/source_util.rs#L30-L101
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_resolve/src/macros.rs#L321-L334
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_expand/src/base.rs#L940-L951
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/hygiene.rs#L151-L154
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/hygiene.rs#L203-L248
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/hygiene.rs#L371-L400
pub(super) fn check_no_ambient_builtin_macros(tcx: TyCtxt<'_>) -> Result<(), Failure> {
    let sentinel = tcx.with_stable_hashing_context(|hcx| {
        LocalExpnId::fresh(
            ExpnData::default(ExpnKind::Root, DUMMY_SP, tcx.sess.edition(), None, None),
            hcx,
        )
    });
    for raw in 1..sentinel.as_u32() {
        let local_id = LocalExpnId::from_u32(raw);
        if local_id.to_expn_id().expn_hash().is_root() {
            return Err(Failure::unsupported(
                "unfilled macro expansion slot in compiler hygiene table",
            ));
        }
        let expn_data = local_id.expn_data();
        let builtin = match expn_data.macro_def_id {
            Some(def_id) => builtin_macro_symbol(tcx, def_id),
            None => match expn_data.kind {
                ExpnKind::Macro(MacroKind::Bang, name) => Some(name),
                _ => None,
            },
        };
        if let Some(name) = builtin
            && matches!(name, sym::file | sym::line | sym::column | sym::module_path)
        {
            return Err(Failure::unsupported(format!(
                "built-in `{name}!()` macro is unsupported during capture: \
                 source-location and module-path macros depend on build paths \
                 and source layout"
            )));
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) struct ExternalAllocatorCrate<'a> {
    pub(super) name: &'a str,
    pub(super) has_global_allocator: bool,
    pub(super) has_alloc_error_handler: bool,
}

pub(super) struct AllocatorHooks<'a> {
    pub(super) local_has_global_allocator: bool,
    pub(super) local_has_alloc_error_handler: bool,
    pub(super) external_crates: &'a [ExternalAllocatorCrate<'a>],
    pub(super) allocator_kind: Option<AllocatorKind>,
    pub(super) alloc_error_handler_kind: Option<AllocatorKind>,
}

/// Pure policy check for [`check_no_custom_allocator`].
///
/// Precondition: `hooks.external_crates` comes from a compilation that has
/// already passed [`verify_sysroot_only_crates`], so an external crate named
/// `"std"` is the verified target sysroot `std`.
pub(super) fn validate_allocator_hooks(hooks: &AllocatorHooks<'_>) -> Result<(), String> {
    if hooks.local_has_global_allocator {
        return Err("crate-local #[global_allocator] is unsupported during capture".into());
    }
    if hooks.local_has_alloc_error_handler {
        return Err("crate-local #[alloc_error_handler] is unsupported during capture".into());
    }
    let mut std_provides_alloc_error_handler = false;
    for dep in hooks.external_crates {
        if dep.has_global_allocator {
            return Err(format!(
                "custom #[global_allocator] in external crate `{}` is unsupported during capture",
                dep.name
            ));
        }
        if dep.has_alloc_error_handler {
            if dep.name == "std" {
                std_provides_alloc_error_handler = true;
            } else {
                return Err(format!(
                    "custom #[alloc_error_handler] in external crate `{}` is unsupported \
                     during capture",
                    dep.name
                ));
            }
        }
    }
    match hooks.allocator_kind {
        None | Some(AllocatorKind::Default) => {}
        Some(AllocatorKind::Global) => {
            return Err("custom #[global_allocator] is unsupported during capture".into());
        }
    }
    match hooks.alloc_error_handler_kind {
        None | Some(AllocatorKind::Default) => {}
        Some(AllocatorKind::Global) if std_provides_alloc_error_handler => {}
        Some(AllocatorKind::Global) => {
            return Err("custom #[alloc_error_handler] is unsupported during capture".into());
        }
    }
    Ok(())
}

pub(super) fn is_forbidden_allocator_hir_attr(attr: &hir::Attribute, forbid_internal_symbol: bool) -> bool {
    matches!(
        attr,
        hir::Attribute::Parsed(
            AttributeKind::DefaultLibAllocator
                | AttributeKind::NeedsAllocator
                | AttributeKind::RustcAllocator
                | AttributeKind::RustcAllocatorZeroed
                | AttributeKind::RustcAllocatorZeroedVariant { .. }
                | AttributeKind::RustcDeallocator
                | AttributeKind::RustcReallocator
        )
    ) || (forbid_internal_symbol
        && matches!(attr, hir::Attribute::Parsed(AttributeKind::RustcStdInternalSymbol)))
}

/// Reject custom `#[global_allocator]` and `#[alloc_error_handler]` hooks
/// across all crate types and capture scopes.
///
/// Anneal's Profile v2 heap contracts (`Trusted.MirSemantics.AllocContracts`)
/// assume the standard library's default allocator contract
/// (`alloc::alloc::Global` backed by the default system allocator). Neither
/// `#[global_allocator]` nor `#[alloc_error_handler]` is a `LangItem`: both
/// expand as built-in attribute macros into anonymous `const _: ()` items
/// containing `#[rustc_std_internal_symbol]` functions (`__rust_alloc` and
/// `__rust_alloc_error_handler`). `CStore::inject_allocator_crate` records
/// `has_global_allocator` and `has_alloc_error_handler` before returning early
/// on `rlib` crates or crates without `#![needs_allocator]`, catching custom
/// hooks on both `lib` and `bin` crates under both `Crate` and `SelectedUnit`
/// scopes. Because `libstd` itself defines `#[alloc_error_handler]`
/// (`rust_oom`), `alloc_error_handler_kind(())` reports
/// `Some(AllocatorKind::Global)` for normal `std` binaries; only verified
/// sysroot `std` is permitted to supply it.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ast/src/expand/allocator.rs#L4-L10
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/global_allocator.rs#L15-L66
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/alloc_error_handler.rs#L12-L56
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_metadata/src/creader.rs#L1080-L1178
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_metadata/src/creader.rs#L1390-L1410
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std/src/alloc.rs#L419-L455
pub(super) fn check_no_custom_allocator(
    tcx: TyCtxt<'_>,
    stdlib_crate: Option<ir::StdlibCrate>,
) -> Result<(), Failure> {
    let external_names: Vec<Symbol> =
        tcx.crates(()).iter().map(|&cnum| tcx.crate_name(cnum)).collect();
    let external_crates: Vec<ExternalAllocatorCrate<'_>> = tcx
        .crates(())
        .iter()
        .zip(&external_names)
        .map(|(&cnum, name)| ExternalAllocatorCrate {
            name: name.as_str(),
            has_global_allocator: tcx.has_global_allocator(cnum),
            has_alloc_error_handler: tcx.has_alloc_error_handler(cnum),
        })
        .collect();
    validate_allocator_hooks(&AllocatorHooks {
        local_has_global_allocator: tcx.has_global_allocator(LOCAL_CRATE),
        local_has_alloc_error_handler: tcx.has_alloc_error_handler(LOCAL_CRATE),
        external_crates: &external_crates,
        allocator_kind: tcx.allocator_kind(()),
        alloc_error_handler_kind: tcx.alloc_error_handler_kind(()),
    })
    .map_err(Failure::unsupported)?;

    // Defense in depth over post-expansion HIR attributes on the crate root
    // and every local owner (including nested items inside `const _: ()` and
    // function blocks).
    let forbid_internal_symbol = stdlib_crate.is_none();
    if tcx
        .hir_krate_attrs()
        .iter()
        .any(|attr| is_forbidden_allocator_hir_attr(attr, forbid_internal_symbol))
    {
        return Err(Failure::unsupported(
            "crate-local allocator hook attributes are unsupported during capture",
        ));
    }
    for owner in tcx.hir_crate_items(()).owners() {
        let hir_id = hir::HirId::make_owner(owner.def_id);
        if tcx
            .hir_attrs(hir_id)
            .iter()
            .any(|attr| is_forbidden_allocator_hir_attr(attr, forbid_internal_symbol))
        {
            return Err(Failure::unsupported(
                "crate-local allocator hook attributes are unsupported during capture",
            ));
        }
    }
    Ok(())
}

pub(super) fn manifest_source_files(
    reads: &Reads,
    source_root: Option<&Path>,
) -> Result<Vec<ir::SourceFile>, Failure> {
    let mut files: Vec<ir::SourceFile> = reads
        .files
        .values()
        .map(|file| {
            Ok(ir::SourceFile {
                path: crate::manifest_path(&file.path, source_root)?,
                sha256: file.sha256.clone(),
                read_kind: file.read_kind,
            })
        })
        .collect::<Result<_, Failure>>()?;
    files.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(files)
}

// The compiler continues through object emission after analysis. Recheck the
// observed bytes after that work as well as when constructing the manifest.
pub(super) fn check_current_inputs(reads: &Reads) -> Result<(), Failure> {
    for file in reads.files.values() {
        let current = std::fs::read(&file.path).map_err(Failure::io)?;
        if identity::sha256_bytes(&current) != file.sha256 {
            return Err(Failure::unsupported(format!(
                "compiler input changed after reading: {}",
                file.path.display()
            )));
        }
    }
    Ok(())
}

/// Re-read both the caller's and the staged copy of every `--extern` artifact
/// after compilation and require each to keep its inode and SHA-256.
pub(super) fn check_current_externs(
    declared_externs: &BTreeMap<String, DeclaredExtern>,
) -> Result<(), Failure> {
    for (name, ext) in declared_externs {
        for (path, expected_id) in
            [(&ext.path, ext.dev_ino), (&ext.source_path, ext.source_dev_ino)]
        {
            let (bytes, id) =
                identity::read_regular_file_with_dev_ino(path).map_err(Failure::io)?;
            if id != expected_id || identity::sha256_bytes(&bytes) != ext.sha256 {
                return Err(Failure::unsupported(format!(
                    "--extern `{name}` artifact changed during capture: {}",
                    path.display()
                )));
            }
        }
    }
    Ok(())
}

pub(crate) fn run(
    args: &Args,
    declared_env: &BTreeMap<String, String>,
    declared_externs: &BTreeMap<String, DeclaredExtern>,
    verified_sysroot: &Path,
    verified_compiler: &identity::VerifiedCompiler,
) -> Result<CaptureArtifacts, Failure> {
    let scope = args.resolved_scope()?;
    CAPTURE_STARTED
        .set(())
        .map_err(|_| Failure::tool("one capture invocation per process is required"))?;
    ctfe::configure_session(args.stdlib_crate.map(Into::into))?;
    let requested_crate_type: ir::CrateType = args.crate_type.into();
    let requested_panic: ir::PanicStrategy = args.panic.into();
    let emit = if args.stdlib_crate.is_some() {
        "--emit=metadata"
    } else {
        "--emit=metadata,obj"
    };
    let mut compiler_args = vec![
        "anneal-rustc-capture".into(),
        compiler_path(&args.crate_root)?.to_string(),
        format!("--crate-type={}", requested_crate_type.as_str()),
        format!("--crate-name={}", args.crate_name),
        format!("--edition={}", args.edition),
        format!("--target={}", args.target),
        format!("-Cpanic={}", requested_panic.as_str()),
        // RUSTC-WORKAROUND(#4365): only `obj` output monomorphizes generics.
        // Metadata alone skips monomorphization and can miss a failing generic
        // inline constant. rustc skips crate items when `should_codegen` is
        // false: "Skip crate items and just output metadata in -Z no-codegen
        // mode." Request object output to reach normal code generation without
        // a linker; these outputs stay in the private publication staging area.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_interface/src/passes.rs#L1308-L1318
        //
        // The collector says: "Always visit all `required_consts`, so that we
        // evaluate them and abort compilation if any of them errors."
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1347-L1353
        //
        // Under `--stdlib-crate`, request metadata only. Object emission would
        // run code generation over every monomorphic item of the whole
        // standard-library crate, not just the selection. The collector's
        // guarantee still holds for everything that enters the captured
        // program: `extract::body` evaluates every `required_consts` entry of
        // each selected or instantiated body and refuses returning calls, so
        // no other body's constants can reach it, and a diverging call lowers
        // to `TerminatorKind.unsupported`. Adding returning calls must extend
        // this evaluation to the callee closure before the capability admits
        // them.
        emit.into(),
        // This explicit profile belongs to the captured configuration, rather
        // than inheriting Cargo or host defaults. rustc says debug-assertions
        // controls "cfg(debug_assertions)" and overflow-checks controls
        // "runtime integer overflow". This subject disables debug assertions
        // and enables overflow checks only under `--overflow-checks`; explicit
        // MIR checks are still translated or refused, never silently removed.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/src/doc/rustc/src/codegen-options/index.md#L65-L76
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/src/doc/rustc/src/codegen-options/index.md#L463-L474
        "-Copt-level=0".into(),
        "-Cdebug-assertions=no".into(),
        format!(
            "-Coverflow-checks={}",
            if args.overflow_checks { "yes" } else { "no" }
        ),
        // RUSTC-WORKAROUND(#4365): MIR UB checks survive only under this flag.
        // Preserve `StatementKind::PlaceMention` (`RemovePlaceMention` checks
        // `!sess.opts.unstable_opts.mir_preserve_ub`) and `SwitchInt` reads
        // (`SimplifyCfg` checks
        // `|| tcx.sess.opts.unstable_opts.mir_preserve_ub`), matching Miri's
        // UB-preservation flag. Note that despite `options.rs`'s help text
        // ("implies -Zmir-opt-level=0"), `Session::mir_opt_level` inspects
        // only `mir_opt_level` and `optimize`, so `-Zmir-preserve-ub` does not
        // force `-Zmir-opt-level=0` (Miri passes both flags separately; pass
        // `-Zmir-opt-level=0` explicitly alongside `-Zmir-preserve-ub`):
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/remove_place_mention.rs#L10-L12
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/simplify.rs#L128-L130
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/simplify.rs#L304-L312
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/session.rs#L617-L622
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/src/tools/miri/src/lib.rs#L183-L188
        "-Zmir-preserve-ub".into(),
        "-Zmir-opt-level=0".into(),
        // Enforce the closed positive feature allowlist inside `rustc`'s own
        // expansion-time feature collector as defense in depth alongside
        // `validate_active_crate_features` and `check_allowed_features`. For
        // normal crates this passes the operator's validated, sorted
        // `--allow-unstable-feature` identifiers (which contain no comma), or
        // `-Zallow-features=` by default (parsed by `parse_opt_comma_list` to
        // `Some(vec![""])`, matching no unstable feature).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_expand/src/config.rs#L87-L98
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/options.rs#L1059-L1069
        format!("-Zallow-features={}", FeaturePolicy::of(args).allowlist().join(",")),
        format!("--out-dir={}", compiler_path(&args.out_dir)?),
    ];
    compiler_args.push(format!("--sysroot={}", compiler_path(verified_sysroot)?));
    // The pinned driver expands argument files before parsing compiler options:
    // "Replaces any `@file` arguments with the contents of `file`, with each
    // line of `file` as a separate argument." Keep cfg text attached to its
    // option so a leading @ stays literal instead of reading unauthenticated
    // bytes or introducing compiler flags. Expander::arg checks the argv
    // prefix; rustc itself parses the complete cfg grammar.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_driver_impl/src/lib.rs#L171-L187
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_driver_impl/src/args.rs#L14-L32
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_driver_impl/src/args.rs#L94-L108
    for cfg in &args.cfg {
        compiler_args.push(format!("--cfg={cfg}"));
    }
    validate_compiler_args(&compiler_args)?;
    // Added after `validate_compiler_args`, which refuses caller-supplied
    // `--extern`; each binding names the private staged copy.
    for (name, ext) in declared_externs {
        compiler_args.push(format!("--extern={name}={}", compiler_path(&ext.path)?));
    }
    let reads = Arc::new(Mutex::new(Reads::default()));
    let mut callbacks = Callbacks {
        args,
        declared_env,
        declared_externs,
        verified_sysroot,
        verified_compiler,
        scope: &scope,
        reads: reads.clone(),
        result: None,
    };
    let compiler_result = rustc_driver::catch_fatal_errors(|| {
        crate::driver::install_ice_hook();
        rustc_driver::run_compiler(&compiler_args, &mut callbacks);
    });
    let reads = reads.lock().map_err(|_| Failure::tool("input read mutex poisoned"))?;
    if !reads.tool_errors.is_empty() {
        return Err(Failure::tool(reads.tool_errors.join("; ")));
    }
    if !reads.refusals.is_empty() {
        return Err(Failure::unsupported(reads.refusals.join("; ")));
    }
    if compiler_result.is_err() {
        return Err(Failure::compiler("rustc rejected the compilation; see stderr diagnostics"));
    }
    let artifacts = callbacks
        .result
        .unwrap_or_else(|| Err(Failure::compiler("rustc did not reach after_analysis")))?;
    // Continuing after analysis must not leave later compiler reads out of
    // the source binding. Reject a changed read set rather than completing
    // an earlier snapshot with inputs that its compiler census never checked.
    let final_source_files = manifest_source_files(&reads, args.source_root.as_deref())?;
    if artifacts.manifest.source_files.len() != final_source_files.len()
        || !artifacts.manifest.source_files.iter().zip(&final_source_files).all(
            |(captured, final_read)| {
                captured.path == final_read.path
                    && captured.sha256 == final_read.sha256
                    && captured.read_kind == final_read.read_kind
            },
        )
    {
        return Err(Failure::unsupported("compiler inputs changed after the analysis snapshot"));
    }
    check_current_inputs(&reads)?;
    check_current_externs(declared_externs)?;
    ctfe::finalize_and_check(args.stdlib_crate.map(Into::into))?;
    let _ =
        verify_session_sysroot(verified_sysroot, verified_sysroot, verified_compiler.sysroot_id)?;
    Ok(artifacts)
}

pub(super) fn compiler_path(path: &Path) -> Result<&str, Failure> {
    path.to_str().ok_or_else(|| {
        Failure::unsupported("non-UTF-8 paths cannot be passed to the compiler driver")
    })
}
