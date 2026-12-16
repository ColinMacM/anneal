// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use rustc_abi::Endian;
use rustc_ast::expand::allocator::AllocatorKind;
use rustc_feature::{ACCEPTED_LANG_FEATURES, EnabledLangFeature};
use rustc_hir as hir;
use rustc_hir::attrs::{AttributeKind, InlineAttr};
use rustc_middle::mir;
use rustc_session::config::{CrateType, OptLevel, Options};
use rustc_span::source_map::FileLoader;
use rustc_span::{DUMMY_SP, FileName, Symbol, sym};
use rustc_target::spec::PanicStrategy as RustcPanicStrategy;

use crate::{identity, ir, tripwires};

use super::driver::*;
use super::scope::*;

#[test]
fn compiler_args_gate_rejects_extern_search_paths_response_files_and_proc_macro() {
    let valid = vec![
        "anneal-rustc-capture".to_owned(),
        "lib.rs".to_owned(),
        "--crate-type=lib".to_owned(),
        "--crate-type=bin".to_owned(),
        "-Cpanic=unwind".to_owned(),
        "-Cpanic=abort".to_owned(),
        "--crate-name=demo".to_owned(),
    ];
    assert!(validate_compiler_args(&valid).is_ok());

    for bad in [
        vec!["@args.rsp".to_owned()],
        vec!["--extern".to_owned(), "foo=libfoo.rlib".to_owned()],
        vec!["--extern=foo=libfoo.rlib".to_owned()],
        vec!["-L".to_owned(), "/tmp/deps".to_owned()],
        vec!["-L/tmp/deps".to_owned()],
        vec!["--env-set".to_owned(), "FOO=bar".to_owned()],
        vec!["--env-set=FOO=bar".to_owned()],
        vec!["--crate-type=proc-macro".to_owned()],
        vec!["--crate-type=dylib".to_owned()],
        vec!["--crate-type".to_owned(), "proc-macro".to_owned()],
        vec!["-Cpanic=immediate-abort".to_owned()],
        vec!["-Cpanic".to_owned(), "abort".to_owned()],
        vec!["-C".to_owned(), "panic=abort".to_owned()],
    ] {
        assert!(validate_compiler_args(&bad).is_err(), "expected {bad:?} to fail");
    }
}

fn valid_capture_options(crate_type: CrateType) -> Options {
    let mut opts = Options { crate_types: vec![crate_type], ..Options::default() };
    opts.sysroot.explicit = Some(PathBuf::from("/sysroot"));
    opts.optimize = OptLevel::No;
    opts.debug_assertions = false;
    opts.cg.overflow_checks = Some(false);
    opts.unstable_opts.mir_preserve_ub = true;
    opts.unstable_opts.mir_opt_level = Some(0);
    opts.unstable_opts.allow_features = Some(vec![String::new()]);
    opts
}

#[test]
fn compiler_options_gate_requires_mir_preserve_ub_and_matching_crate_type_and_panic() {
    let mut opts = valid_capture_options(CrateType::Rlib);
    opts.unstable_opts.mir_preserve_ub = false;
    let err = validate_compiler_options(
        &opts,
        ir::CrateType::Lib,
        ir::PanicStrategy::Unwind,
        false,
        FeaturePolicy::Normal(&[]),
        &BTreeMap::new(),
    )
    .unwrap_err();
    assert!(err.contains("-Zmir-preserve-ub"), "{err}");

    opts.unstable_opts.mir_preserve_ub = true;
    assert!(
        validate_compiler_options(
            &opts,
            ir::CrateType::Lib,
            ir::PanicStrategy::Unwind,
            false,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .is_ok()
    );
    assert!(
        validate_compiler_options(
            &opts,
            ir::CrateType::Bin,
            ir::PanicStrategy::Unwind,
            false,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .is_err()
    );

    let mut bin_opts = valid_capture_options(CrateType::Executable);
    bin_opts.cg.panic = Some(RustcPanicStrategy::Abort);
    assert!(
        validate_compiler_options(
            &bin_opts,
            ir::CrateType::Bin,
            ir::PanicStrategy::Abort,
            false,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .is_ok()
    );
    assert!(
        validate_compiler_options(
            &bin_opts,
            ir::CrateType::Bin,
            ir::PanicStrategy::Unwind,
            false,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .is_err()
    );

    opts.logical_env.insert("FOO".to_owned(), "bar".to_owned());
    let err = validate_compiler_options(
        &opts,
        ir::CrateType::Lib,
        ir::PanicStrategy::Unwind,
        false,
        FeaturePolicy::Normal(&[]),
        &BTreeMap::new(),
    )
    .unwrap_err();
    assert!(err.contains("--env-set"), "{err}");
}

#[test]
fn compiler_options_gate_enforces_opt_level_debug_assertions_and_overflow_checks() {
    let base = valid_capture_options(CrateType::Rlib);
    assert_eq!(validate_profile_options(&base, false).unwrap(), 0);
    assert!(
        validate_compiler_options(
            &base,
            ir::CrateType::Lib,
            ir::PanicStrategy::Unwind,
            false,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .is_ok()
    );

    for level in [
        OptLevel::Less,
        OptLevel::More,
        OptLevel::Aggressive,
        OptLevel::Size,
        OptLevel::SizeMin,
    ] {
        let mut opts = valid_capture_options(CrateType::Rlib);
        opts.optimize = level;
        let err = validate_compiler_options(
            &opts,
            ir::CrateType::Lib,
            ir::PanicStrategy::Unwind,
            false,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .unwrap_err();
        assert!(err.contains("-Copt-level=0"), "{level:?}: {err}");
    }

    let mut debug_opts = valid_capture_options(CrateType::Rlib);
    debug_opts.debug_assertions = true;
    let err = validate_compiler_options(
        &debug_opts,
        ir::CrateType::Lib,
        ir::PanicStrategy::Unwind,
        false,
        FeaturePolicy::Normal(&[]),
        &BTreeMap::new(),
    )
    .unwrap_err();
    assert!(err.contains("-Cdebug-assertions=no"), "{err}");

    for overflow in [None, Some(true)] {
        let mut overflow_opts = valid_capture_options(CrateType::Rlib);
        overflow_opts.cg.overflow_checks = overflow;
        let err = validate_compiler_options(
            &overflow_opts,
            ir::CrateType::Lib,
            ir::PanicStrategy::Unwind,
            false,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .unwrap_err();
        assert!(err.contains("-Coverflow-checks=no"), "{overflow:?}: {err}");
    }

    let mut overflow_on_opts = valid_capture_options(CrateType::Rlib);
    overflow_on_opts.cg.overflow_checks = Some(true);
    assert!(
        validate_compiler_options(
            &overflow_on_opts,
            ir::CrateType::Lib,
            ir::PanicStrategy::Unwind,
            true,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .is_ok()
    );
    for overflow in [None, Some(false)] {
        let mut mismatch_opts = valid_capture_options(CrateType::Rlib);
        mismatch_opts.cg.overflow_checks = overflow;
        let err = validate_compiler_options(
            &mismatch_opts,
            ir::CrateType::Lib,
            ir::PanicStrategy::Unwind,
            true,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .unwrap_err();
        assert!(err.contains("-Coverflow-checks=yes"), "{overflow:?}: {err}");
    }

    for mir_opt in [None, Some(1), Some(2)] {
        let mut mir_opts = valid_capture_options(CrateType::Rlib);
        mir_opts.unstable_opts.mir_opt_level = mir_opt;
        let err = validate_compiler_options(
            &mir_opts,
            ir::CrateType::Lib,
            ir::PanicStrategy::Unwind,
            false,
            FeaturePolicy::Normal(&[]),
            &BTreeMap::new(),
        )
        .unwrap_err();
        assert!(err.contains("-Zmir-opt-level=0"), "{mir_opt:?}: {err}");
    }

    let mut inc_opts = valid_capture_options(CrateType::Rlib);
    inc_opts.incremental = Some(PathBuf::from("/tmp/anneal-inc"));
    let err = validate_profile_options(&inc_opts, false).unwrap_err();
    assert!(err.contains("-Cincremental"), "{err}");

    let mut pass_opts = valid_capture_options(CrateType::Rlib);
    pass_opts.unstable_opts.mir_enable_passes.push(("RemovePlaceMention".to_owned(), true));
    let err = validate_profile_options(&pass_opts, false).unwrap_err();
    assert!(err.contains("-Zmir-enable-passes"), "{err}");

    let mut inline_opts = valid_capture_options(CrateType::Rlib);
    inline_opts.unstable_opts.inline_mir = Some(true);
    let err = validate_profile_options(&inline_opts, false).unwrap_err();
    assert!(err.contains("-Zinline-mir"), "{err}");

    let mut unsound_opts = valid_capture_options(CrateType::Rlib);
    unsound_opts.unstable_opts.unsound_mir_opts = true;
    let err = validate_profile_options(&unsound_opts, false).unwrap_err();
    assert!(err.contains("-Zunsound-mir-opts"), "{err}");

    let mut ub_opts = valid_capture_options(CrateType::Rlib);
    ub_opts.unstable_opts.ub_checks = Some(true);
    let err = validate_profile_options(&ub_opts, false).unwrap_err();
    assert!(err.contains("-Zub-checks=yes"), "{err}");
}

#[test]
fn target_profile_gate_requires_64_bit_little_endian() {
    assert_eq!(checked_target_profile(64, Endian::Little).unwrap(), (64, "little"));
    for (bits, endian) in [(32, Endian::Little), (64, Endian::Big), (32, Endian::Big)] {
        let err = checked_target_profile(bits, endian).unwrap_err();
        assert_eq!(err.status, "unsupported");
        assert!(
            err.diagnostics[0].contains("64-bit little-endian"),
            "{bits}, {endian:?}: {err:?}"
        );
    }
}

#[test]
fn target_alignment_gate_requires_exactly_the_modeled_alignments() {
    let modeled = MODELED_TARGET_ALIGNMENTS.map(|(_, align)| align);
    assert_eq!(modeled, [1, 2, 4, 8, 16, 8, 1]);
    checked_target_alignments(modeled).unwrap();
    for i in 0..modeled.len() {
        for wrong in [modeled[i] / 2, modeled[i] * 2] {
            if wrong == 0 {
                continue;
            }
            let mut actual = modeled;
            actual[i] = wrong;
            let err = checked_target_alignments(actual).unwrap_err();
            assert_eq!(err.status, "unsupported");
            let field = MODELED_TARGET_ALIGNMENTS[i].0;
            assert!(err.diagnostics[0].contains(field), "{field}: {err:?}");
        }
    }
}

#[test]
fn env_depinfo_gate_requires_exact_declared_bindings() {
    let empty = BTreeMap::new();
    assert!(check_env_depinfo(&empty, []).is_ok());

    let declared = BTreeMap::from([
        ("CARGO_PKG_VERSION".to_owned(), "0.8.64".to_owned()),
        ("UNUSED".to_owned(), "val".to_owned()),
    ]);
    assert!(check_env_depinfo(&declared, []).is_ok());
    assert!(check_env_depinfo(&declared, [("CARGO_PKG_VERSION", Some("0.8.64"))]).is_ok());

    let undeclared_present =
        check_env_depinfo(&declared, [("AMBIENT", Some("secret"))]).unwrap_err();
    assert_eq!(undeclared_present.status, "unsupported");
    assert!(
        undeclared_present.diagnostics[0]
            .contains("environment-dependent source inputs are unsupported")
            && undeclared_present.diagnostics[0].contains("AMBIENT"),
        "{undeclared_present:?}"
    );

    let undeclared_absent = check_env_depinfo(&declared, [("MISSING", None)]).unwrap_err();
    assert_eq!(undeclared_absent.status, "unsupported");
    assert!(
        undeclared_absent.diagnostics[0]
            .contains("environment-dependent source inputs are unsupported")
            && undeclared_absent.diagnostics[0].contains("MISSING"),
        "{undeclared_absent:?}"
    );

    let mismatched =
        check_env_depinfo(&declared, [("CARGO_PKG_VERSION", Some("0.8.65"))]).unwrap_err();
    assert_eq!(mismatched.status, "unsupported");
    assert!(
        mismatched.diagnostics[0].contains("disagreed with declared --env binding"),
        "{mismatched:?}"
    );

    let observed_none =
        check_env_depinfo(&declared, [("CARGO_PKG_VERSION", None)]).unwrap_err();
    assert_eq!(observed_none.status, "unsupported");
    assert!(
        observed_none.diagnostics[0].contains("disagreed with declared --env binding"),
        "{observed_none:?}"
    );
}

#[cfg(unix)]
#[test]
fn sysroot_only_crate_admission_enforces_sysroot_dev_ino_and_no_proc_macro() {
    use std::os::unix::fs::symlink;

    let dir = tempfile::tempdir().unwrap();
    let sysroot = dir.path().join("sysroot");
    let target_lib = sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/lib");
    let host_lib = sysroot.join("lib");
    let cas = dir.path().join("cas");
    let outside = dir.path().join("outside");
    std::fs::create_dir_all(&target_lib).unwrap();
    std::fs::create_dir_all(&host_lib).unwrap();
    std::fs::create_dir_all(&cas).unwrap();
    std::fs::create_dir_all(&outside).unwrap();

    let core_real = cas.join("libcore-123.rmeta");
    std::fs::write(&core_real, b"core").unwrap();
    let core_link = target_lib.join("libcore-123.rmeta");
    symlink(&core_real, &core_link).unwrap();

    let host_only = host_lib.join("libhost_only.rlib");
    std::fs::write(&host_only, b"host").unwrap();

    let outside_rlib = outside.join("libevil.rlib");
    std::fs::write(&outside_rlib, b"evil").unwrap();

    let allowed = collect_sysroot_lib_identities(&sysroot, "x86_64-unknown-linux-gnu").unwrap();
    assert!(
        admit_external_crate(
            &ExternalCrate {
                name: "core",
                macros_only: false,
                has_rlib: true,
                has_dylib: false,
                has_sdylib: false,
                paths: &[core_link.as_path()],
            },
            false,
            &allowed,
            identity::regular_file_dev_ino,
        )
        .is_ok()
    );
    assert!(
        admit_external_crate(
            &ExternalCrate {
                name: "host_only",
                macros_only: false,
                has_rlib: true,
                has_dylib: false,
                has_sdylib: false,
                paths: &[host_only.as_path()],
            },
            false,
            &allowed,
            identity::regular_file_dev_ino,
        )
        .is_err()
    );
    assert!(
        admit_external_crate(
            &ExternalCrate {
                name: "evil",
                macros_only: false,
                has_rlib: true,
                has_dylib: false,
                has_sdylib: false,
                paths: &[outside_rlib.as_path()],
            },
            false,
            &allowed,
            identity::regular_file_dev_ino,
        )
        .is_err()
    );
    assert!(
        admit_external_crate(
            &ExternalCrate {
                name: "my_macro",
                macros_only: true,
                has_rlib: false,
                has_dylib: false,
                has_sdylib: false,
                paths: &[core_link.as_path()],
            },
            false,
            &allowed,
            identity::regular_file_dev_ino,
        )
        .is_err()
    );
    assert!(
        admit_external_crate(
            &ExternalCrate {
                name: "my_macro",
                macros_only: false,
                has_rlib: false,
                has_dylib: true,
                has_sdylib: false,
                paths: &[core_link.as_path()],
            },
            true,
            &allowed,
            identity::regular_file_dev_ino,
        )
        .is_err()
    );
    assert!(
        admit_external_crate(
            &ExternalCrate {
                name: "std",
                macros_only: false,
                has_rlib: true,
                has_dylib: true,
                has_sdylib: false,
                paths: &[core_link.as_path()],
            },
            false,
            &allowed,
            identity::regular_file_dev_ino,
        )
        .is_err()
    );
    assert!(
        admit_external_crate(
            &ExternalCrate {
                name: "std",
                macros_only: false,
                has_rlib: true,
                has_dylib: true,
                has_sdylib: false,
                paths: &[core_link.as_path()],
            },
            true,
            &allowed,
            identity::regular_file_dev_ino,
        )
        .is_ok()
    );
    assert!(
        admit_external_crate(
            &ExternalCrate {
                name: "proc_macro",
                macros_only: false,
                has_rlib: true,
                has_dylib: false,
                has_sdylib: false,
                paths: &[core_link.as_path()],
            },
            true,
            &allowed,
            identity::regular_file_dev_ino,
        )
        .is_err()
    );
    assert!(
        admit_external_crate(
            &ExternalCrate {
                name: "core",
                macros_only: false,
                has_rlib: true,
                has_dylib: false,
                has_sdylib: false,
                paths: &[],
            },
            false,
            &allowed,
            identity::regular_file_dev_ino,
        )
        .is_err()
    );
}

#[cfg(unix)]
#[test]
fn session_sysroot_check_detects_symlink_retargeting_toctou() {
    use std::os::unix::fs::symlink;

    let dir = tempfile::tempdir().unwrap();
    let sysroot_a = dir.path().join("sysroot-a");
    let sysroot_b = dir.path().join("sysroot-b");
    std::fs::create_dir_all(&sysroot_a).unwrap();
    std::fs::create_dir_all(&sysroot_b).unwrap();

    let logical_link = dir.path().join("logical-sysroot");
    symlink(&sysroot_a, &logical_link).unwrap();
    let verified_logical = identity::normalize_logical_sysroot(&logical_link).unwrap();
    let pinned_id = identity::dir_dev_ino(&verified_logical).unwrap();

    assert_eq!(
        verify_session_sysroot(&logical_link, &verified_logical, pinned_id).unwrap(),
        verified_logical
    );

    // Retarget the symlink to a different directory inode while preserving
    // the logical path: checking against `pinned_id` must fail closed.
    std::fs::remove_file(&logical_link).unwrap();
    symlink(&sysroot_b, &logical_link).unwrap();
    let err = verify_session_sysroot(&logical_link, &verified_logical, pinned_id).unwrap_err();
    assert!(
        err.diagnostics[0].contains("compiler session sysroot diverged from verified sysroot"),
        "{err:?}"
    );
}

#[test]
fn snippet_probes_under_sysroot_roots_are_not_found_without_refusal() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let declared = root.join("crate/lib.rs");
    std::fs::create_dir_all(declared.parent().unwrap()).unwrap();
    std::fs::write(&declared, "pub fn f() {}\n").unwrap();
    let rust_src = root.join("sysroot/lib/rustlib/src/rust");
    let rust_src_file = rust_src.join("library/core/src/lib.rs");
    std::fs::create_dir_all(rust_src_file.parent().unwrap()).unwrap();
    std::fs::write(&rust_src_file, "// sysroot source\n").unwrap();
    let undeclared = root.join("crate/other.rs");
    std::fs::write(&undeclared, "pub fn g() {}\n").unwrap();
    let virtual_root = Path::new("/rustc").join(ir::COMPILER_COMMIT);

    let reads = Arc::new(Mutex::new(Reads::default()));
    let loader = RecordingLoader::new(
        reads.clone(),
        BTreeSet::from([declared.clone()]),
        vec![virtual_root.clone(), rust_src.clone()],
    );

    // Text probes under either root: `NotFound`, no refusal, no record.
    for probe in [
        virtual_root.join("library/core/src/mem/mod.rs"),
        rust_src_file.clone(),
    ] {
        let error = loader.read_file(&probe).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::NotFound, "{probe:?}");
    }
    {
        let reads = reads.lock().unwrap();
        assert!(reads.refusals.is_empty(), "{:?}", reads.refusals);
        assert!(reads.files.is_empty());
    }

    // Declared inputs are still read and recorded.
    assert_eq!(loader.read_file(&declared).unwrap(), "pub fn f() {}\n");

    // Binary reads, other compiler commits, `..` escapes out of a root,
    // and ordinary undeclared files all remain hard refusals.
    assert!(loader.read_binary_file(&rust_src_file).is_err());
    let refused = [
        Path::new("/rustc/0000000000000000000000000000000000000000/library/core/src/lib.rs")
            .to_path_buf(),
        virtual_root.join("../../etc/passwd"),
        rust_src.join("../../../../../crate/other.rs"),
        undeclared.clone(),
    ];
    for path in &refused {
        let error = loader.read_file(path).unwrap_err();
        assert_ne!(error.kind(), io::ErrorKind::NotFound, "{path:?}");
    }
    let reads = reads.lock().unwrap();
    assert_eq!(
        reads.refusals.len(),
        refused.len() + 1,
        "{:?}",
        reads.refusals
    );
    assert_eq!(reads.files.keys().collect::<Vec<_>>(), vec![&declared]);
}

#[test]
fn snippet_roots_are_absolute_and_lexically_normalized() {
    let virtual_root = Path::new("/rustc").join(ir::COMPILER_COMMIT);
    assert_eq!(snippet_roots(None), vec![virtual_root.clone()]);
    // Relative values are dropped, never resolved against the working
    // directory; so are absolute values that escape the filesystem root.
    for dropped in ["lib/rustlib/src/rust", "../src/rust", "/..", "/a/../.."] {
        assert_eq!(
            snippet_roots(Some(Path::new(dropped))),
            vec![virtual_root.clone()],
            "{dropped:?}"
        );
    }
    assert_eq!(
        snippet_roots(Some(Path::new("/opt/rust/lib/./rustlib/x/../src/rust"))),
        vec![virtual_root.clone(), PathBuf::from("/opt/rust/lib/rustlib/src/rust")]
    );

    // A probe under an unnormalized `real_rust_source_base_dir` (for
    // example, a `read_link` target with `..`) is still classified.
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let rust_src_file = root.join("sysroot/lib/rustlib/src/rust/library/core/src/lib.rs");
    std::fs::create_dir_all(rust_src_file.parent().unwrap()).unwrap();
    std::fs::write(&rust_src_file, "// sysroot source\n").unwrap();
    let unnormalized = root.join("sysroot/lib/rustlib/x/../src/./rust");
    let reads = Arc::new(Mutex::new(Reads::default()));
    let loader = RecordingLoader::new(
        reads.clone(),
        BTreeSet::new(),
        snippet_roots(Some(&unnormalized)),
    );
    for probe in [
        rust_src_file.clone(),
        unnormalized.join("library/core/src/lib.rs"),
    ] {
        let error = loader.read_file(&probe).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::NotFound, "{probe:?}");
    }
    let reads = reads.lock().unwrap();
    assert!(reads.refusals.is_empty(), "{:?}", reads.refusals);
    assert!(reads.files.is_empty());
}

#[test]
fn relative_reads_are_never_snippet_probes() {
    // Even with the working directory itself as a root, a relative read
    // stays an undeclared-read refusal rather than a silent `NotFound`.
    let cwd = std::env::current_dir().unwrap().canonicalize().unwrap();
    let reads = Arc::new(Mutex::new(Reads::default()));
    let loader = RecordingLoader::new(reads.clone(), BTreeSet::new(), vec![cwd.clone()]);
    assert!(loader.is_snippet_probe(&cwd.join("Cargo.toml")));
    for relative in ["Cargo.toml", "./Cargo.toml", "src/../Cargo.toml"] {
        assert!(!loader.is_snippet_probe(Path::new(relative)), "{relative:?}");
        let error = loader.read_file(Path::new(relative)).unwrap_err();
        assert_ne!(error.kind(), io::ErrorKind::NotFound, "{relative:?}");
    }
    let reads = reads.lock().unwrap();
    assert_eq!(reads.refusals.len(), 3, "{:?}", reads.refusals);
    assert!(reads.files.is_empty());
}

#[test]
fn local_ordering_shape_must_match_the_modeled_lang_item() {
    let shape = |entries: &[(&str, u128, bool)]| -> Vec<(String, u128, bool)> {
        entries
            .iter()
            .map(|&(name, value, fieldless)| (name.to_owned(), value, fieldless))
            .collect()
    };
    let pinned = shape(&[
        ("Less", 0xff, true),
        ("Equal", 0, true),
        ("Greater", 1, true),
    ]);
    assert!(ordering_shape_matches(0, true, &pinned));

    assert!(!ordering_shape_matches(1, true, &pinned), "generic");
    assert!(!ordering_shape_matches(0, false, &pinned), "not repr(i8)");
    for forged in [
        shape(&[("Less", 0, true), ("Equal", 1, true), ("Greater", 2, true)]),
        shape(&[
            ("Greater", 1, true),
            ("Equal", 0, true),
            ("Less", 0xff, true),
        ]),
        shape(&[
            ("Less", 0xff, true),
            ("Equal", 0, false),
            ("Greater", 1, true),
        ]),
        shape(&[("Less", 0xff, true), ("Equal", 0, true)]),
        shape(&[
            ("Less", 0xff, true),
            ("Equal", 0, true),
            ("Greater", 1, true),
            ("Other", 2, true),
        ]),
        Vec::new(),
    ] {
        assert!(!ordering_shape_matches(0, true, &forged), "{forged:?}");
    }
}

#[test]
fn parsed_crate_type_attr_admits_only_rlib_on_rlib_captures() {
    assert!(parsed_crate_type_attr_admitted(&[CrateType::Rlib], CrateType::Rlib));
    assert!(parsed_crate_type_attr_admitted(
        &[CrateType::Rlib, CrateType::Rlib],
        CrateType::Rlib
    ));
    assert!(!parsed_crate_type_attr_admitted(&[], CrateType::Rlib));
    assert!(!parsed_crate_type_attr_admitted(&[CrateType::Rlib], CrateType::Executable));
    for other in [
        CrateType::Executable,
        CrateType::Dylib,
        CrateType::Cdylib,
        CrateType::StaticLib,
        CrateType::ProcMacro,
        CrateType::Sdylib,
    ] {
        assert!(!parsed_crate_type_attr_admitted(&[other], CrateType::Rlib), "{other:?}");
        assert!(
            !parsed_crate_type_attr_admitted(&[CrateType::Rlib, other], CrateType::Rlib),
            "{other:?}"
        );
    }
}

#[test]
fn inline_modes_on_trait_declarations_mirror_codegen_attrs() {
    for admitted in [InlineAttr::None, InlineAttr::Hint, InlineAttr::Always, InlineAttr::Never]
    {
        assert!(inline_mode_admitted(&admitted), "{admitted:?}");
    }
    let forced = InlineAttr::Force { attr_span: rustc_span::DUMMY_SP, reason: None };
    assert!(!inline_mode_admitted(&forced));
}

fn owned(names: &[&str]) -> Vec<String> {
    names.iter().map(|name| (*name).to_owned()).collect()
}

#[test]
fn feature_allowlist_admits_operator_features_and_pinned_stdlib_core() {
    // The pinned list must be strictly sorted and free of duplicates so
    // binary search and `-Zallow-features` comparisons stay sound.
    assert!(!STDLIB_CORE_ALLOWED_FEATURES.is_empty());
    for pair in STDLIB_CORE_ALLOWED_FEATURES.windows(2) {
        assert!(
            pair[0] < pair[1],
            "STDLIB_CORE_ALLOWED_FEATURES not strictly sorted: {pair:?}"
        );
    }
    for banned_everywhere in [
        "ergonomic_clones",
        "rustc_private",
        "custom_mir",
        "specialization",
        "generic_const_exprs",
        "c_variadic",
        "linkage",
        "ptr_metadata",
        "trivial_clone",
        "unsafe_binders",
    ] {
        assert!(
            STDLIB_CORE_ALLOWED_FEATURES.binary_search(&banned_everywhere).is_err(),
            "{banned_everywhere} must stay outside STDLIB_CORE_ALLOWED_FEATURES"
        );
    }

    // By default, normal crates admit zero features through the
    // allowlist itself (already-stabilized language features are
    // filtered out before this check; see
    // `stabilized_language_features_are_admitted_only_on_normal_crates`).
    let default = FeaturePolicy::Normal(&[]);
    assert!(default.allowlist().is_empty());
    assert!(check_feature_allowlist(std::iter::empty::<&str>(), default).is_ok());
    for rejected in [
        "doc_cfg",
        "ergonomic_clones",
        "rustc_private",
        "core_intrinsics",
        "ptr_metadata",
        "specialization",
        "generic_const_exprs",
        "adt_const_params",
        "const_eval_select",
        "rustc_attrs",
        "intrinsics",
        "custom_mir",
    ] {
        let err = check_feature_allowlist([rejected], default).unwrap_err();
        assert!(err.contains(rejected), "{rejected}: {err}");
        assert!(err.contains("positive allowlist"), "{rejected}: {err}");
        assert!(err.contains("--allow-unstable-feature"), "{rejected}: {err}");
    }
    let ergonomic_err = check_feature_allowlist(["ergonomic_clones"], default).unwrap_err();
    assert!(ergonomic_err.contains("optimize_use_clone"), "{ergonomic_err}");

    // Multiple disallowed features are reported deterministically sorted.
    let multi_err =
        check_feature_allowlist(["specialization", "core_intrinsics", "doc_cfg"], default)
            .unwrap_err();
    assert!(
        multi_err.contains("#![feature(core_intrinsics, doc_cfg, specialization)]"),
        "{multi_err}"
    );

    // Operator-allowed features are admitted exactly; nothing else is.
    let operator = owned(&["allocator_api", "doc_cfg"]);
    let allowed = FeaturePolicy::Normal(&operator);
    assert_eq!(allowed.allowlist(), ["allocator_api", "doc_cfg"]);
    assert!(check_feature_allowlist(["doc_cfg", "allocator_api", "doc_cfg"], allowed).is_ok());
    let err = check_feature_allowlist(["doc_cfg", "specialization"], allowed).unwrap_err();
    assert!(err.contains("#![feature(specialization)] is unsupported"), "{err}");

    // `--stdlib-crate core` admits its exact pinned set and refuses all
    // others (including `ergonomic_clones` and `custom_mir`).
    let core = FeaturePolicy::Stdlib(ir::StdlibCrate::Core);
    assert_eq!(core.allowlist(), STDLIB_CORE_ALLOWED_FEATURES);
    assert!(
        check_feature_allowlist(STDLIB_CORE_ALLOWED_FEATURES.iter().copied(), core).is_ok()
    );
    for rejected in ["ergonomic_clones", "rustc_private", "custom_mir", "doc_alias"] {
        let err = check_feature_allowlist([rejected], core).unwrap_err();
        assert!(err.contains(rejected), "{rejected}: {err}");
        assert!(err.contains("--stdlib-crate core"), "{rejected}: {err}");
    }
}

#[test]
fn stabilized_language_features_are_admitted_only_on_normal_crates() {
    let operator = owned(&["doc_cfg"]);
    assert!(FeaturePolicy::Normal(&[]).admits_stabilized_lang_features());
    assert!(FeaturePolicy::Normal(&operator).admits_stabilized_lang_features());
    assert!(!FeaturePolicy::Stdlib(ir::StdlibCrate::Core).admits_stabilized_lang_features());
}

#[test]
fn hard_ban_floor_tracks_rustc_internal_features() {
    rustc_span::create_default_session_globals_then(|| {
        for banned in [
            // Not classified as internal by `rustc`; banned explicitly.
            "rustc_private",
            "ergonomic_clones",
            // Internal language features.
            "abi_unadjusted",
            "allow_internal_unsafe",
            "allow_internal_unstable",
            "custom_mir",
            "intrinsics",
            "lang_items",
            "link_llvm_intrinsics",
            "prelude_import",
            "rustc_attrs",
            "staged_api",
            "unsized_fn_params",
            // Internal library features (`core_intrinsics` and the
            // `_internal`/`_internals` suffixes).
            "core_intrinsics",
            "fmt_internals",
            "panic_internals",
        ] {
            let err = check_operator_features(&owned(&["doc_cfg", banned])).unwrap_err();
            assert!(err.contains(&format!("#![feature({banned})]")), "{banned}: {err}");
            assert!(err.contains("--allow-unstable-feature"), "{banned}: {err}");
        }
        let err =
            check_operator_features(&owned(&["rustc_attrs", "rustc_private"])).unwrap_err();
        assert!(err.contains("#![feature(rustc_attrs, rustc_private)]"), "{err}");

        // Ordinary, incomplete, already-stabilized, and unknown names stay
        // available to the operator; `rustc` rejects unknown ones later.
        let admitted = owned(&[
            "allocator_api",
            "arbitrary_self_types",
            "doc_alias",
            "doc_cfg",
            "generic_const_exprs",
            "min_specialization",
            "not_a_real_feature",
            "specialization",
        ]);
        assert!(check_operator_features(&admitted).is_ok());

        // `incomplete_observed` relies on `rustc`'s own classification.
        let (probe, names) = enabled_probe(&admitted);
        let incomplete: Vec<&str> = names
            .iter()
            .filter(|&&name| probe.incomplete(name))
            .map(|name| name.as_str())
            .collect();
        assert_eq!(incomplete, ["generic_const_exprs", "specialization"]);
    });
}

#[test]
fn operator_feature_names_are_strict_identifiers() {
    for valid in ["doc_cfg", "f16", "a", "x86_amx_intrinsics"] {
        assert_eq!(crate::parse_feature_name(valid).unwrap(), valid);
    }
    for invalid in
        ["", "*", "all*", "Doc_cfg", "_doc", "1abc", "doc-cfg", "doc cfg", "a,b", "a=b", "a\0"]
    {
        assert!(crate::parse_feature_name(invalid).is_err(), "{invalid:?}");
    }
}

#[test]
fn allow_features_option_gate_enforces_exact_allowlist() {
    let default = FeaturePolicy::Normal(&[]);
    let core = FeaturePolicy::Stdlib(ir::StdlibCrate::Core);
    let mut opts = valid_capture_options(CrateType::Rlib);
    opts.unstable_opts.allow_features = None;
    let err = validate_allow_features_option(&opts, default).unwrap_err();
    assert!(err.contains("-Zallow-features"), "{err}");

    // `-Zallow-features=` parses to `Some(vec![""])`; `Some(vec![])` is
    // also an empty allowlist. Any non-empty feature entry is rejected.
    opts.unstable_opts.allow_features = Some(vec![String::new()]);
    assert!(validate_allow_features_option(&opts, default).is_ok());
    assert!(validate_allow_features_option(&opts, core).is_err());

    opts.unstable_opts.allow_features = Some(Vec::new());
    assert!(validate_allow_features_option(&opts, default).is_ok());

    opts.unstable_opts.allow_features = Some(vec!["doc_cfg".to_owned()]);
    assert!(validate_allow_features_option(&opts, default).is_err());

    // Operator allowlists must match element for element.
    let operator = owned(&["allocator_api", "doc_cfg"]);
    let allowed = FeaturePolicy::Normal(&operator);
    assert!(validate_allow_features_option(&opts, allowed).is_err());
    opts.unstable_opts.allow_features = Some(operator.clone());
    assert!(validate_allow_features_option(&opts, allowed).is_ok());
    assert!(validate_allow_features_option(&opts, default).is_err());
    opts.unstable_opts.allow_features = Some(owned(&["allocator_api", "doc_cfg", "f16"]));
    assert!(validate_allow_features_option(&opts, allowed).is_err());
    opts.unstable_opts.allow_features = Some(vec![String::new()]);
    assert!(validate_allow_features_option(&opts, allowed).is_err());

    let core_list: Vec<String> =
        STDLIB_CORE_ALLOWED_FEATURES.iter().map(|s| (*s).to_owned()).collect();
    opts.unstable_opts.allow_features = Some(core_list.clone());
    assert!(validate_allow_features_option(&opts, core).is_ok());
    assert!(validate_allow_features_option(&opts, default).is_err());

    let mut widened = core_list;
    widened.push("ergonomic_clones".to_owned());
    widened.sort_unstable();
    opts.unstable_opts.allow_features = Some(widened);
    assert!(validate_allow_features_option(&opts, core).is_err());
}

#[test]
fn cfg_miri_gate_refuses_miri_on_all_captures() {
    assert!(check_no_cfg_miri(std::iter::empty::<&str>()).is_ok());
    assert!(check_no_cfg_miri(["no_zerocopy_allocator_api_1_100_0", "doc_cfg"]).is_ok());

    for cfgs in [vec!["miri"], vec!["doc_cfg", "miri"]] {
        let err = check_no_cfg_miri(cfgs).unwrap_err();
        assert!(err.contains("cfg(miri)"), "{err}");
    }
}

#[test]
fn stdlib_core_features_populate_tripwire_facts_without_manifest_taint() {
    fn has_adt_const_params(facts: &tripwires::CrateFacts<'_>) -> bool {
        facts.observed_unstable_features.iter().any(|feat| feat == "adt_const_params")
    }

    fn has_const_closures(facts: &tripwires::CrateFacts<'_>) -> bool {
        facts.observed_unstable_features.iter().any(|feat| feat == "const_closures")
    }

    fn has_specialization(facts: &tripwires::CrateFacts<'_>) -> bool {
        facts.observed_unstable_features.iter().any(|feat| feat == "specialization")
    }

    fn has_doc_alias(facts: &tripwires::CrateFacts<'_>) -> bool {
        facts.observed_unstable_features.iter().any(|feat| feat == "doc_alias")
    }

    rustc_span::create_default_session_globals_then(|| {
        // Under `--stdlib-crate core`, all enabled gated features populate
        // `tripwire_unstable` (sorted) while manifest taint fields remain
        // empty.
        let stdlib_names = owned(&["no_core", "lang_items", "f16", "adt_const_params"]);
        let (stdlib_probe, _) = enabled_probe(&stdlib_names);
        let stdlib_observed = check_allowed_features_table(
            &stdlib_probe,
            FeaturePolicy::Stdlib(ir::StdlibCrate::Core),
        )
        .expect("pinned core features admitted");
        assert_eq!(
            stdlib_observed.tripwire_unstable,
            owned(&["adt_const_params", "f16", "lang_items", "no_core"])
        );
        assert!(stdlib_observed.manifest_unstable.is_empty());
        assert!(stdlib_observed.manifest_incomplete.is_empty());
        assert!(stdlib_observed.manifest_stabilized.is_empty());

        let empty_env = BTreeMap::new();
        let stdlib_facts = tripwires::CrateFacts {
            crate_name: "core",
            crate_type: ir::CrateType::Lib,
            panic: ir::PanicStrategy::Unwind,
            overflow_checks: false,
            observed_unstable_features: &stdlib_observed.tripwire_unstable,
            declared_env: &empty_env,
        };
        let matching_rule = tripwires::Phase0Tripwire {
            bug_id: "DIFF-STDLIB-0123456789ab",
            issue: "https://github.com/google/zerocopy/issues/4415",
            owner: "anneal-maintainers",
            added_date: "2026-11-27",
            scope: "Refuse adt_const_params across normal and stdlib captures",
            rationale: "Regression check for stdlib CrateFacts unstable features",
            regression_test: "tests/rustc-capture/tests/phase0_tripwires.rs::stdlib_core_crate_tripwire_observes_unstable_features_without_manifest_taint",
            activation: tripwires::TripwireActivation::Always,
            predicate: tripwires::TripwirePredicate::Crate(has_adt_const_params),
        };
        let err =
            tripwires::evaluate_crate_tripwires(&stdlib_facts, &[matching_rule]).unwrap_err();
        assert!(err.contains("[PHASE0_TRIPWIRE:DIFF-STDLIB-0123456789ab]"), "{err}");

        let non_matching_rule = tripwires::Phase0Tripwire {
            predicate: tripwires::TripwirePredicate::Crate(has_const_closures),
            ..matching_rule
        };
        assert!(
            tripwires::evaluate_crate_tripwires(&stdlib_facts, &[non_matching_rule]).is_ok()
        );

        // Under normal crates, `tripwire_unstable` mirrors
        // `manifest_unstable` while stabilized language features stay out
        // of both unstable lists.
        let operator = owned(&["doc_cfg", "specialization"]);
        let (mut normal_probe, _) = enabled_probe(&owned(&["specialization", "doc_cfg"]));
        let doc_alias = ACCEPTED_LANG_FEATURES
            .iter()
            .find(|feat| feat.name.as_str() == "doc_alias")
            .expect("doc_alias is an accepted lang feature");
        normal_probe.set_enabled_lang_feature(EnabledLangFeature {
            gate_name: doc_alias.name,
            attr_sp: DUMMY_SP,
            stable_since: Some(Symbol::intern(doc_alias.since)),
        });
        let normal_observed =
            check_allowed_features_table(&normal_probe, FeaturePolicy::Normal(&operator))
                .expect("operator-allowed normal features admitted");
        assert_eq!(normal_observed.tripwire_unstable, owned(&["doc_cfg", "specialization"]));
        assert_eq!(normal_observed.manifest_unstable, owned(&["doc_cfg", "specialization"]));
        assert_eq!(normal_observed.manifest_incomplete, owned(&["specialization"]));
        assert_eq!(normal_observed.manifest_stabilized, owned(&["doc_alias"]));

        let normal_facts = tripwires::CrateFacts {
            crate_name: "demo",
            observed_unstable_features: &normal_observed.tripwire_unstable,
            ..stdlib_facts
        };
        let spec_rule = tripwires::Phase0Tripwire {
            predicate: tripwires::TripwirePredicate::Crate(has_specialization),
            ..matching_rule
        };
        assert!(tripwires::evaluate_crate_tripwires(&normal_facts, &[spec_rule]).is_err());

        let stabilized_rule = tripwires::Phase0Tripwire {
            predicate: tripwires::TripwirePredicate::Crate(has_doc_alias),
            ..matching_rule
        };
        assert!(tripwires::evaluate_crate_tripwires(&normal_facts, &[stabilized_rule]).is_ok());
    });
}

#[test]
fn body_tripwire_predicate_matches_mir_body_def_path_and_returns_refusal() {
    fn has_two_or_more_args(
        _facts: &tripwires::CrateFacts<'_>,
        def_path: &str,
        body: &mir::Body<'_>,
    ) -> bool {
        def_path.ends_with("tripped_pair") && body.arg_count >= 2
    }

    static USING_INTERNAL_FEATURES: std::sync::atomic::AtomicBool =
        std::sync::atomic::AtomicBool::new(false);
    let mut opts = Options {
        unstable_features: rustc_feature::UnstableFeatures::Allow,
        ..Options::default()
    };
    opts.unstable_opts.allow_features =
        Some(vec!["no_core".to_owned(), "lang_items".to_owned()]);
    let config = rustc_interface::Config {
        opts,
        crate_cfg: Vec::new(),
        crate_check_cfg: Vec::new(),
        input: rustc_session::config::Input::Str {
            name: FileName::Custom("body_tripwire_test.rs".into()),
            input: concat!(
                "#![feature(no_core, lang_items)]\n",
                "#![allow(internal_features)]\n",
                "#![no_core]\n",
                "#[lang = \"pointee_sized\"] pub trait PointeeSized {}\n",
                "#[lang = \"meta_sized\"] pub trait MetaSized: PointeeSized {}\n",
                "#[lang = \"sized\"] pub trait Sized: MetaSized {}\n",
                "pub fn tripped_pair(_a: (), _b: ()) {}\n",
                "pub fn clean_single(_a: ()) {}\n",
            )
            .to_owned(),
        },
        output_dir: None,
        output_file: None,
        ice_file: None,
        file_loader: None,
        lint_caps: Default::default(),
        psess_created: None,
        track_state: None,
        register_lints: None,
        override_queries: None,
        extra_symbols: Vec::new(),
        make_codegen_backend: None,
        using_internal_features: &USING_INTERNAL_FEATURES,
    };
    rustc_interface::run_compiler(config, |compiler| {
        let krate = rustc_interface::passes::parse(&compiler.sess);
        rustc_interface::passes::create_and_enter_global_ctxt(compiler, krate, |tcx| {
            let empty_env = BTreeMap::new();
            let features = Vec::new();
            let facts = tripwires::CrateFacts {
                crate_name: "demo",
                crate_type: ir::CrateType::Lib,
                panic: ir::PanicStrategy::Unwind,
                overflow_checks: false,
                observed_unstable_features: &features,
                declared_env: &empty_env,
            };
            let multi_env = BTreeMap::from([(
                tripwires::SYNTHETIC_DEMO_ENV_KEY.to_owned(),
                tripwires::SYNTHETIC_DEMO_ENV_VALUE.to_owned(),
            )]);
            let multi_facts = tripwires::CrateFacts {
                crate_name: "demo",
                crate_type: ir::CrateType::Lib,
                panic: ir::PanicStrategy::Unwind,
                overflow_checks: false,
                observed_unstable_features: &features,
                declared_env: &multi_env,
            };
            let rule = tripwires::Phase0Tripwire {
                bug_id: "ITREE-BODY_TEST-0123456789ab",
                issue: "https://github.com/google/zerocopy/issues/4415",
                owner: "anneal-maintainers",
                added_date: "2026-11-28",
                scope: "Refuse matching body signature",
                rationale: "Exercise TripwirePredicate::Body dispatch against MIR",
                regression_test: "tests/rustc-capture/tests/phase0_tripwires.rs::synthetic_demo_tripwire_refuses_only_when_explicitly_enabled",
                activation: tripwires::TripwireActivation::Always,
                predicate: tripwires::TripwirePredicate::Body(has_two_or_more_args),
            };

            let mut seen = BTreeSet::new();
            for def in tcx.hir_body_owners() {
                let path = tcx.def_path_str(def);
                if !matches!(path.as_str(), "tripped_pair" | "clean_single") {
                    continue;
                }
                seen.insert(path.clone());
                let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
                let res = tripwires::evaluate_body_tripwires(
                    &facts,
                    &path,
                    &body,
                    std::slice::from_ref(&rule),
                );
                if path == "tripped_pair" {
                    let err = res.expect_err("tripped_pair must match Body predicate");
                    assert!(err.contains("[PHASE0_TRIPWIRE:ITREE-BODY_TEST-0123456789ab]"));
                    let multi_err = tripwires::evaluate_body_tripwires(
                        &multi_facts,
                        &path,
                        &body,
                        &[rule, tripwires::SYNTHETIC_DEMO_TRIPWIRE],
                    )
                    .expect_err("overlapping Body and AnyBody rules must both refuse");
                    assert!(
                        multi_err.contains("[PHASE0_TRIPWIRE:ITREE-BODY_TEST-0123456789ab]")
                    );
                    assert!(
                        multi_err.contains("[PHASE0_TRIPWIRE:ITREE-DEMO-000000000001]"),
                        "{multi_err}"
                    );
                } else {
                    assert!(res.is_ok(), "clean_single must pass: {res:?}");
                }
            }
            assert_eq!(seen.len(), 2, "expected both functions in MIR census: {seen:?}");
        });
    });
}

#[test]
fn allocator_hooks_gate_refuses_custom_local_and_external_hooks_and_admits_defaults() {
    let std_dep = ExternalAllocatorCrate {
        name: "std",
        has_global_allocator: false,
        has_alloc_error_handler: true,
    };
    let core_dep = ExternalAllocatorCrate {
        name: "core",
        has_global_allocator: false,
        has_alloc_error_handler: false,
    };
    let alloc_dep = ExternalAllocatorCrate {
        name: "alloc",
        has_global_allocator: false,
        has_alloc_error_handler: false,
    };

    // Positive controls: default `std` lib/bin and `#![no_std]` crates.
    assert!(
        validate_allocator_hooks(&AllocatorHooks {
            local_has_global_allocator: false,
            local_has_alloc_error_handler: false,
            external_crates: &[core_dep, alloc_dep, std_dep],
            allocator_kind: None,
            alloc_error_handler_kind: None,
        })
        .is_ok()
    );
    assert!(
        validate_allocator_hooks(&AllocatorHooks {
            local_has_global_allocator: false,
            local_has_alloc_error_handler: false,
            external_crates: &[core_dep, alloc_dep, std_dep],
            allocator_kind: Some(AllocatorKind::Default),
            alloc_error_handler_kind: Some(AllocatorKind::Global),
        })
        .is_ok()
    );
    assert!(
        validate_allocator_hooks(&AllocatorHooks {
            local_has_global_allocator: false,
            local_has_alloc_error_handler: false,
            external_crates: &[core_dep, alloc_dep],
            allocator_kind: Some(AllocatorKind::Default),
            alloc_error_handler_kind: Some(AllocatorKind::Default),
        })
        .is_ok()
    );
    assert!(
        validate_allocator_hooks(&AllocatorHooks {
            local_has_global_allocator: false,
            local_has_alloc_error_handler: false,
            external_crates: &[core_dep],
            allocator_kind: None,
            alloc_error_handler_kind: None,
        })
        .is_ok()
    );

    // Local `#[global_allocator]` refused even on `rlib` (`None` kind).
    let local_global = validate_allocator_hooks(&AllocatorHooks {
        local_has_global_allocator: true,
        local_has_alloc_error_handler: false,
        external_crates: &[core_dep, alloc_dep, std_dep],
        allocator_kind: None,
        alloc_error_handler_kind: None,
    })
    .expect_err("local #[global_allocator] must be refused");
    assert!(local_global.contains("#[global_allocator]"), "{local_global}");

    // Local `#[alloc_error_handler]` refused even when `std` is loaded.
    let local_oom = validate_allocator_hooks(&AllocatorHooks {
        local_has_global_allocator: false,
        local_has_alloc_error_handler: true,
        external_crates: &[core_dep, alloc_dep, std_dep],
        allocator_kind: Some(AllocatorKind::Default),
        alloc_error_handler_kind: Some(AllocatorKind::Global),
    })
    .expect_err("local #[alloc_error_handler] must be refused");
    assert!(local_oom.contains("#[alloc_error_handler]"), "{local_oom}");

    // External dependency defining `#[global_allocator]` stays refused
    // even on `rlib`.
    let ext_global_dep = ExternalAllocatorCrate {
        name: "custom_alloc_dep",
        has_global_allocator: true,
        has_alloc_error_handler: false,
    };
    let ext_global = validate_allocator_hooks(&AllocatorHooks {
        local_has_global_allocator: false,
        local_has_alloc_error_handler: false,
        external_crates: &[core_dep, ext_global_dep],
        allocator_kind: None,
        alloc_error_handler_kind: None,
    })
    .expect_err("external #[global_allocator] must be refused");
    assert!(ext_global.contains("custom_alloc_dep"), "{ext_global}");
    assert!(ext_global.contains("#[global_allocator]"), "{ext_global}");

    // Non-`std` external crate defining `#[alloc_error_handler]` refused.
    let ext_oom_dep = ExternalAllocatorCrate {
        name: "custom_oom_dep",
        has_global_allocator: false,
        has_alloc_error_handler: true,
    };
    let ext_oom = validate_allocator_hooks(&AllocatorHooks {
        local_has_global_allocator: false,
        local_has_alloc_error_handler: false,
        external_crates: &[core_dep, std_dep, ext_oom_dep],
        allocator_kind: Some(AllocatorKind::Default),
        alloc_error_handler_kind: Some(AllocatorKind::Global),
    })
    .expect_err("non-std external #[alloc_error_handler] must be refused");
    assert!(ext_oom.contains("custom_oom_dep"), "{ext_oom}");
    assert!(ext_oom.contains("#[alloc_error_handler]"), "{ext_oom}");

    // Resolved `AllocatorKind::Global` refused even without `has_*` flags.
    let kind_global = validate_allocator_hooks(&AllocatorHooks {
        local_has_global_allocator: false,
        local_has_alloc_error_handler: false,
        external_crates: &[core_dep],
        allocator_kind: Some(AllocatorKind::Global),
        alloc_error_handler_kind: None,
    })
    .expect_err("AllocatorKind::Global must be refused");
    assert!(kind_global.contains("#[global_allocator]"), "{kind_global}");

    // Resolved `alloc_error_handler_kind == Global` refused without `std`.
    let kind_oom = validate_allocator_hooks(&AllocatorHooks {
        local_has_global_allocator: false,
        local_has_alloc_error_handler: false,
        external_crates: &[core_dep, alloc_dep],
        allocator_kind: Some(AllocatorKind::Default),
        alloc_error_handler_kind: Some(AllocatorKind::Global),
    })
    .expect_err("non-std Global alloc_error_handler_kind must be refused");
    assert!(kind_oom.contains("#[alloc_error_handler]"), "{kind_oom}");
}

#[test]
fn allocator_hir_attr_gate_flags_allocator_and_internal_symbol_attributes() {
    let always_forbidden = [
        AttributeKind::DefaultLibAllocator,
        AttributeKind::NeedsAllocator,
        AttributeKind::RustcAllocator,
        AttributeKind::RustcAllocatorZeroed,
        AttributeKind::RustcAllocatorZeroedVariant { name: sym::alloc },
        AttributeKind::RustcDeallocator,
        AttributeKind::RustcReallocator,
    ];
    for kind in always_forbidden {
        let attr = hir::Attribute::Parsed(kind);
        assert!(is_forbidden_allocator_hir_attr(&attr, true));
        assert!(is_forbidden_allocator_hir_attr(&attr, false));
    }
    let internal_sym = hir::Attribute::Parsed(AttributeKind::RustcStdInternalSymbol);
    assert!(is_forbidden_allocator_hir_attr(&internal_sym, true));
    assert!(!is_forbidden_allocator_hir_attr(&internal_sym, false));

    let benign = hir::Attribute::Parsed(AttributeKind::Cold);
    assert!(!is_forbidden_allocator_hir_attr(&benign, true));
    assert!(!is_forbidden_allocator_hir_attr(&benign, false));
}

#[test]
fn callable_path_collision_check_refuses_distinct_defs_and_allows_unreferenced_collisions() {
    let mut all_paths: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    all_paths.insert("clean_fn".to_owned(), BTreeSet::from([1]));
    all_paths.insert("_::macro_helper".to_owned(), BTreeSet::from([2, 3]));
    all_paths.insert("<Foo as core::cmp::PartialEq>::eq".to_owned(), BTreeSet::from([4, 5]));
    all_paths.insert("tri_dup".to_owned(), BTreeSet::from([6, 7, 8]));

    // Positive control: unique checked path passes even when unrelated
    // local callables elsewhere in the crate collide.
    assert!(
        check_callable_path_collisions(&all_paths, &BTreeSet::from(["clean_fn".to_owned()]))
            .is_ok()
    );
    // Unknown checked path is not a collision (reported separately as not
    // found).
    assert!(
        check_callable_path_collisions(&all_paths, &BTreeSet::from(["missing".to_owned()]))
            .is_ok()
    );

    // Negative controls: two-way and three-way colliding checked paths fail
    // closed.
    let err = check_callable_path_collisions(
        &all_paths,
        &BTreeSet::from(["<Foo as core::cmp::PartialEq>::eq".to_owned()]),
    )
    .expect_err("two distinct local defs sharing a canonical path must fail closed");
    let val = serde_json::to_value(&err).unwrap();
    assert_eq!(val["status"], "unsupported", "{val}");
    let msg = val.to_string();
    assert!(msg.contains("canonical path collision"), "{msg}");
    assert!(msg.contains("[4, 5]"), "{msg}");
    assert!(msg.contains("<Foo as core::cmp::PartialEq>::eq"), "{msg}");

    let tri_err =
        check_callable_path_collisions(&all_paths, &BTreeSet::from(["tri_dup".to_owned()]))
            .expect_err("three distinct local defs sharing a canonical path must fail closed");
    let tri_val = serde_json::to_value(&tri_err).unwrap();
    assert_eq!(tri_val["status"], "unsupported", "{tri_val}");
    let tri_msg = tri_val.to_string();
    assert!(tri_msg.contains("canonical path collision"), "{tri_msg}");
    assert!(tri_msg.contains("[6, 7, 8]"), "{tri_msg}");

    // Distinct trait DefIds sharing a canonical path fail closed only when
    // checked.
    let mut trait_paths: BTreeMap<String, BTreeSet<(u32, u32)>> = BTreeMap::new();
    trait_paths.insert("MyTrait".to_owned(), BTreeSet::from([(0, 10)]));
    trait_paths
        .insert("core::cmp::PartialEq".to_owned(), BTreeSet::from([(0, 20), (1, 30)]));
    assert!(
        check_trait_path_collisions(&trait_paths, &BTreeSet::from(["MyTrait".to_owned()]))
            .is_ok()
    );
    let trait_err = check_trait_path_collisions(
        &trait_paths,
        &BTreeSet::from(["core::cmp::PartialEq".to_owned()]),
    )
    .expect_err("distinct traits sharing a canonical path must fail closed");
    let trait_val = serde_json::to_value(&trait_err).unwrap();
    assert_eq!(trait_val["status"], "unsupported", "{trait_val}");
    assert!(
        trait_val.to_string().contains("distinct traits share canonical path"),
        "{trait_val}"
    );
}

fn extern_message(err: &crate::Failure) -> String {
    serde_json::to_value(err).unwrap().to_string()
}

fn staged_extern(dir: &Path, name: &str, bytes: &[u8]) -> crate::DeclaredExtern {
    let path = dir.join(format!("lib{name}.rlib"));
    std::fs::write(&path, bytes).unwrap();
    let id = identity::regular_file_dev_ino(&path).unwrap();
    crate::DeclaredExtern {
        source_path: path.clone(),
        source_dev_ino: id,
        path,
        dev_ino: id,
        sha256: identity::sha256_bytes(bytes),
    }
}

#[test]
fn extern_bindings_require_unreserved_crate_identifiers() {
    let (name, path) = crate::parse_extern_binding("dep_1=/deps/libdep_1.rlib").unwrap();
    assert_eq!((name.as_str(), path.as_path()), ("dep_1", Path::new("/deps/libdep_1.rlib")));
    for bad in [
        "core=/deps/libcore.rlib",
        "std=/deps/libstd.rlib",
        "compiler_builtins=/deps/x.rlib",
        "self=/deps/x.rlib",
        "bad-name=/deps/x.rlib",
        "1dep=/deps/x.rlib",
        "_=/deps/x.rlib",
        "=/deps/x.rlib",
        "dep=",
        "dep",
    ] {
        assert!(crate::parse_extern_binding(bad).is_err(), "{bad:?} must be refused");
    }
}

#[test]
fn extern_staging_requires_library_rlib_artifacts_and_pins_their_digest() {
    use std::os::unix::fs::PermissionsExt;

    use clap::Parser as _;

    let dir = tempfile::tempdir().unwrap();
    let rlib = dir.path().join("libdep.rlib");
    std::fs::write(&rlib, b"dependency bytes").unwrap();
    let dylib = dir.path().join("libdep.so");
    std::fs::write(&dylib, b"dependency bytes").unwrap();
    let parse = |extra: &[String]| {
        let base = [
            "anneal-rustc-capture capture",
            "--crate-root=lib.rs",
            "--crate-name=demo",
            "--target=x86_64-unknown-linux-gnu",
            "--out-dir=out",
            "--select=f",
            "--source-file=lib.rs",
        ];
        crate::Args::try_parse_from(base.iter().map(|s| (*s).to_owned()).chain(extra.to_vec()))
            .unwrap()
    };
    let bind = |path: &Path| format!("--extern=dep={}", path.display());

    let (declared, staging) = parse(&[bind(&rlib)]).resolved_externs().unwrap();
    let staging = staging.expect("staging directory");
    let ext = &declared["dep"];
    assert_eq!(ext.sha256, identity::sha256_bytes(b"dependency bytes"));
    assert_eq!(ext.source_path, rlib);
    assert!(ext.path.starts_with(staging.path().canonicalize().unwrap()), "{ext:?}");
    assert_eq!(std::fs::metadata(&ext.path).unwrap().permissions().mode() & 0o777, 0o444);
    assert_eq!(std::fs::metadata(staging.path()).unwrap().permissions().mode() & 0o777, 0o700);
    assert_eq!(std::fs::read(&ext.path).unwrap(), b"dependency bytes");

    let (none, no_staging) = parse(&[]).resolved_externs().unwrap();
    assert!(none.is_empty() && no_staging.is_none());

    for (extra, needle) in [
        (vec![bind(&dylib)], "`.rlib` or `.rmeta`"),
        (vec![bind(&rlib), "--crate-type=bin".to_owned()], "require --crate-type=lib"),
        (
            vec!["--allow-pruned-native-libraries".to_owned(), "--crate-type=bin".to_owned()],
            "require --crate-type=lib",
        ),
        (vec![bind(&dir.path().join("missing.rlib"))], "cannot read --extern"),
        (vec![bind(&rlib), bind(&rlib)], "duplicate --extern binding for `dep`"),
        (
            vec![bind(&rlib), "--allow-foreign-exports".to_owned()],
            "cannot be combined with --allow-foreign-exports",
        ),
    ] {
        let err = parse(&extra).resolved_externs().unwrap_err();
        assert!(extern_message(&err).contains(needle), "{extra:?}: {err:?}");
    }
}

#[test]
fn extern_artifacts_must_keep_their_digest_and_inode_through_capture() {
    let dir = tempfile::tempdir().unwrap();
    let ext = staged_extern(dir.path(), "dep", b"v1");
    let declared = BTreeMap::from([("dep".to_owned(), ext.clone())]);
    assert!(check_current_externs(&declared).is_ok());

    std::fs::write(&ext.path, b"v2").unwrap();
    let err = check_current_externs(&declared).unwrap_err();
    assert!(extern_message(&err).contains("changed during capture"), "{err:?}");

    // Same bytes under a new inode: write a sibling, then rename it over.
    let replacement = dir.path().join("replacement.rlib");
    std::fs::write(&replacement, b"v1").unwrap();
    std::fs::rename(&replacement, &ext.path).unwrap();
    let err = check_current_externs(&declared).unwrap_err();
    assert!(extern_message(&err).contains("changed during capture"), "{err:?}");
}

#[test]
fn session_externs_must_be_exactly_the_staged_artifacts() {
    use rustc_session::config::{ExternEntry, ExternLocation, Externs};
    use rustc_session::utils::CanonicalizedPath;

    let dir = tempfile::tempdir().unwrap();
    let ext = staged_extern(dir.path(), "dep", b"dep");
    let other = staged_extern(dir.path(), "other", b"other");
    let declared = BTreeMap::from([("dep".to_owned(), ext.clone())]);
    let with = |entries: &[(&str, Vec<&Path>)]| {
        let mut opts = valid_capture_options(CrateType::Rlib);
        opts.externs = Externs::new(
            entries
                .iter()
                .map(|(name, paths)| {
                    let paths = paths.iter().map(|p| CanonicalizedPath::new(p.to_path_buf()));
                    let entry = ExternEntry {
                        location: ExternLocation::ExactPaths(paths.collect()),
                        is_private_dep: false,
                        add_prelude: true,
                        nounused_dep: false,
                        force: false,
                    };
                    ((*name).to_owned(), entry)
                })
                .collect(),
        );
        opts
    };
    let check = |opts: &Options, declared| {
        validate_compiler_options(
            opts,
            ir::CrateType::Lib,
            ir::PanicStrategy::Unwind,
            false,
            FeaturePolicy::Normal(&[]),
            declared,
        )
    };
    assert!(check(&with(&[("dep", vec![&ext.path])]), &declared).is_ok());
    let empty = BTreeMap::new();
    for (opts, decl, needle) in [
        (with(&[("dep", vec![&ext.path])]), &empty, "undeclared"),
        (with(&[("dep", vec![&ext.path]), ("x", vec![&ext.path])]), &declared, "undeclared"),
        (with(&[("dep", vec![&other.path])]), &declared, "not the staged artifact"),
        (with(&[("dep", vec![&ext.path, &other.path])]), &declared, "exactly one"),
        (with(&[]), &declared, "dropped a declared"),
    ] {
        let err = check(&opts, decl).unwrap_err();
        assert!(err.contains(needle), "{needle}: {err}");
    }
    let mut search = with(&[]);
    search.externs = Externs::new(BTreeMap::from([(
        "dep".to_owned(),
        ExternEntry {
            location: ExternLocation::FoundInLibrarySearchDirectories,
            is_private_dep: false,
            add_prelude: true,
            nounused_dep: false,
            force: false,
        },
    )]));
    assert!(check(&search, &declared).unwrap_err().contains("exact artifact path"));
    let mut native = valid_capture_options(CrateType::Rlib);
    native.libs = vec![rustc_session::utils::NativeLib {
        name: "c".to_owned(),
        new_name: None,
        kind: rustc_hir::attrs::NativeLibKind::Unspecified,
        verbatim: None,
    }];
    assert!(check(&native, &BTreeMap::new()).unwrap_err().contains("(-l)"));
}

#[test]
fn declared_extern_admission_refuses_sysroot_aliases_reserved_names_and_runtimes() {
    let dir = tempfile::tempdir().unwrap();
    let ext = staged_extern(dir.path(), "dep", b"dep");
    let declared = BTreeMap::from([("dep".to_owned(), ext.clone())]);
    let indexed = index_declared_externs(&declared, &BTreeSet::new()).unwrap();
    assert_eq!(indexed.get(&ext.dev_ino), Some(&&ext));
    let err = index_declared_externs(&declared, &BTreeSet::from([ext.source_dev_ino]))
        .expect_err("an --extern naming a sysroot artifact must be refused");
    assert!(extern_message(&err).contains("target sysroot artifact"), "{err:?}");

    let paths = [ext.path.as_path()];
    let krate = |name| ExternalCrate {
        name,
        macros_only: false,
        has_rlib: true,
        has_dylib: false,
        has_sdylib: false,
        paths: &paths,
    };
    let admit = |krate: &ExternalCrate<'_>, is_runtime, id| {
        admit_declared_extern(krate, is_runtime, id, identity::regular_file_dev_ino)
    };
    assert!(admit(&krate("dep"), false, ext.dev_ino).is_ok());
    for (name, is_runtime, id, needle) in [
        ("core", false, ext.dev_ino, "reserved or sysroot crate name"),
        ("rustc_std_workspace_core", false, ext.dev_ino, "reserved or sysroot crate name"),
        ("dep", true, ext.dev_ino, "runtime"),
        ("dep", false, (0, 0), "resolved outside target sysroot"),
    ] {
        let err = admit(&krate(name), is_runtime, id).unwrap_err();
        assert!(extern_message(&err).contains(needle), "{name}: {err:?}");
    }
    let proc_macro = ExternalCrate { macros_only: true, ..krate("dep") };
    assert!(admit(&proc_macro, false, ext.dev_ino).is_err());
    let dylib = ExternalCrate { has_dylib: true, ..krate("dep") };
    assert!(admit(&dylib, false, ext.dev_ino).is_err());
    let sdylib = ExternalCrate { has_sdylib: true, ..krate("dep") };
    assert!(admit(&sdylib, false, ext.dev_ino).is_err());
}

#[test]
fn extern_crate_graph_refuses_unloaded_externs_lang_items_and_later_sysroot_crates() {
    use rustc_hir::LangItem;
    use rustc_span::def_id::CrateNum;

    let cnum = CrateNum::from_u32;
    let externs = BTreeSet::from([cnum(5)]);
    let early = [(cnum(1), "std"), (cnum(2), "libc"), (cnum(3), "hashbrown")];
    let no_items = || std::iter::empty::<(LangItem, CrateNum)>();
    assert!(check_extern_crate_graph(1, &externs, &early, no_items()).is_ok());
    assert!(check_extern_crate_graph(0, &BTreeSet::new(), &early, no_items()).is_ok());
    let late_reserved_deps = [(cnum(6), "compiler_builtins"), (cnum(7), "alloc")];
    assert!(check_extern_crate_graph(1, &externs, &late_reserved_deps, no_items()).is_ok());
    let core_items = [(LangItem::Sized, cnum(1))];
    assert!(check_extern_crate_graph(1, &externs, &early, core_items).is_ok());

    for (declared, sysroot, items, needle) in [
        (2, &early[..], vec![], "not loaded as its own crate"),
        (1, &early[..], vec![(LangItem::PanicImpl, cnum(5))], "language item"),
        (1, &[(cnum(6), "std")][..], vec![], "loaded after an --extern crate"),
        (1, &[(cnum(9), "libc")][..], vec![], "loaded after an --extern crate"),
    ] {
        let err = check_extern_crate_graph(declared, &externs, sysroot, items).unwrap_err();
        assert!(extern_message(&err).contains(needle), "{needle}: {err:?}");
    }
}

#[test]
fn extern_capabilities_require_selected_library_and_native_library_opt_in() {
    // (selected_lib, has_externs, allow_native, local_native, extern_native)
    assert!(!check_extern_capabilities(false, false, false, false, false).unwrap());
    assert!(!check_extern_capabilities(true, true, false, false, false).unwrap());
    assert!(!check_extern_capabilities(true, true, true, false, false).unwrap());
    assert!(check_extern_capabilities(true, false, true, true, false).unwrap());
    assert!(check_extern_capabilities(true, true, true, false, true).unwrap());
    for (args, needle) in [
        ((false, true, false, false, false), "library selected-unit capture"),
        ((false, false, true, false, false), "library selected-unit capture"),
        ((true, false, false, true, false), "crate-local native libraries are unsupported"),
        ((false, false, false, true, false), "crate-local native libraries are unsupported"),
        ((true, true, false, false, true), "--extern crate native libraries"),
    ] {
        let (selected_lib, has_externs, allow, local, ext) = args;
        let err =
            check_extern_capabilities(selected_lib, has_externs, allow, local, ext).unwrap_err();
        assert!(extern_message(&err).contains(needle), "{args:?}: {err:?}");
    }
}

#[test]
fn extern_mode_answers_every_undeclared_text_read_as_a_snippet_probe() {
    let dir = tempfile::tempdir().unwrap();
    let declared = dir.path().canonicalize().unwrap().join("lib.rs");
    std::fs::write(&declared, "pub fn f() {}\n").unwrap();
    let dep_source = dir.path().canonicalize().unwrap().join("dep.rs");
    std::fs::write(&dep_source, "pub fn helper() {}\n").unwrap();
    let reads = Arc::new(Mutex::new(Reads::default()));
    let mut loader =
        RecordingLoader::new(reads.clone(), BTreeSet::from([declared.clone()]), Vec::new());
    loader.all_text_probes = true;
    for probe in [dep_source.as_path(), Path::new("crates/dep/src/lib.rs")] {
        let error = loader.read_file(probe).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::NotFound, "{probe:?}");
    }
    // Declared inputs are still read and recorded; binary reads still refuse.
    assert_eq!(loader.read_file(&declared).unwrap(), "pub fn f() {}\n");
    assert!(loader.read_binary_file(&dep_source).is_err());
    let reads = reads.lock().unwrap();
    assert_eq!(reads.refusals.len(), 1, "{:?}", reads.refusals);
    assert_eq!(reads.files.len(), 1);
}

#[test]
fn validate_constant_admits_plain_struct_slices_and_only_zero_sized_mut_refs() {
    use ir::{ConstLit, IntTy, IntWidth, Mutability, RodataByte, StructTy, Ty};

    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let u16_ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
    // `struct Value { a: u16, b: u16 }`, as in zlib-rs's `&'static [Value]`.
    let value_ty = Ty::Struct(
        StructTy::try_new(9301, 4, 1, vec![0, 2], vec![u16_ty.clone(), u16_ty]).unwrap(),
    );
    let rodata = |bytes: Vec<u8>, align_log2, offset_bytes, slice_len| ConstLit::RodataRef {
        bytes: bytes.into_iter().map(|byte| RodataByte::Init { byte }).collect(),
        align_log2,
        offset_bytes,
        slice_len,
    };
    let reference = |mutability, pointee| Ty::Ref { mutability, pointee: Box::new(pointee) };
    let slice_of = |elem: &Ty| Ty::Slice { elem: Box::new(elem.clone()) };
    let empty_array_of = |elem: &Ty| Ty::Array { elem: Box::new(elem.clone()), len: 0 };

    // Shared `&[Value]`: in-bounds, empty, and dangling-empty slices pass;
    // out-of-range and misaligned slices fail closed.
    let values = reference(Mutability::Shared, slice_of(&value_ty));
    ir::validate_constant(&values, &rodata(vec![1, 0, 2, 0, 3, 0, 4, 0], 1, 0, Some(2))).unwrap();
    ir::validate_constant(&values, &rodata(vec![1, 0, 2, 0], 1, 4, Some(0))).unwrap();
    ir::validate_constant(&values, &rodata(vec![], 1, 0, Some(0))).unwrap();
    assert!(ir::validate_constant(&values, &rodata(vec![1, 0, 2, 0], 1, 0, Some(2))).is_err());
    assert!(ir::validate_constant(&values, &rodata(vec![0; 8], 1, 1, Some(1))).is_err());
    assert!(ir::validate_constant(&values, &rodata(vec![0; 8], 0, 0, Some(1))).is_err());
    // A slice of references stays refused.
    let ref_elem = reference(Mutability::Shared, u8_ty.clone());
    let refs = reference(Mutability::Shared, slice_of(&ref_elem));
    assert!(ir::validate_constant(&refs, &rodata(vec![], 3, 0, Some(0))).is_err());

    // The promoted `&mut []`: `&mut [T; 0]` and length-zero `&mut [T]` pass.
    for elem in [&u8_ty, &value_ty] {
        let mut_array = reference(Mutability::Mut, empty_array_of(elem));
        ir::validate_constant(&mut_array, &rodata(vec![], 1, 0, None)).unwrap();
        let mut_slice = reference(Mutability::Mut, slice_of(elem));
        ir::validate_constant(&mut_slice, &rodata(vec![], 1, 0, Some(0))).unwrap();
        // Zero bytes past the end of the allocation are out of range.
        assert!(ir::validate_constant(&mut_slice, &rodata(vec![], 1, 2, Some(0))).is_err());
        // A non-empty `&mut [T]` constant is refused.
        assert!(ir::validate_constant(&mut_slice, &rodata(vec![0; 4], 1, 0, Some(1))).is_err());
    }
    // Every non-zero-sized `&mut` constant stays refused: `&mut [u8; 1]`,
    // `&mut u8`, and `&mut str`, as are `*mut [u8; 0]` and `*mut [u8]`.
    let refused = [
        (reference(Mutability::Mut, Ty::Array { elem: Box::new(u8_ty.clone()), len: 1 }), None),
        (reference(Mutability::Mut, u8_ty.clone()), None),
        (reference(Mutability::Mut, Ty::Str), Some(0)),
        (
            Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(empty_array_of(&u8_ty)) },
            None,
        ),
        (Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(slice_of(&u8_ty)) }, Some(0)),
    ];
    for (ty, slice_len) in refused {
        assert!(ir::validate_constant(&ty, &rodata(vec![7], 0, 0, slice_len)).is_err(), "{ty:?}");
    }
}
