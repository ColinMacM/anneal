// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI entrypoint for `cargo-anneal`.

#[cfg(feature = "setup")]
use crate::setup;
use crate::{
    init, inspect, report_upstream,
    unstable::{
        UnstableFlagResolution, format_graduated_warning, render_unstable_help,
        resolve_unstable_flag,
    },
    verify,
};

/// Package version of `cargo-anneal` for CLI version output and external test
/// assertions.
#[doc(hidden)]
pub const PKG_VERSION: &str = env!("CARGO_PKG_VERSION");

#[cfg(feature = "setup")]
use std::path::PathBuf;
use std::{env, ffi::OsString, process::ExitCode};

use clap::{CommandFactory, Parser, Subcommand, ValueEnum, error::ErrorKind};

use crate::output::{ColorChoice, OutputSession, VerifyFormat, finish_with_writers};

#[derive(Parser)]
#[command(
    name = "cargo-anneal",
    bin_name = "cargo anneal",
    version,
    about = "Formally verify Rust programs in Lean 4",
    after_help = "Also accepts direct invocation as cargo-anneal <COMMAND>."
)]
struct Cli {
    /// Control ANSI color output on human-formatted streams.
    #[arg(
        long,
        global = true,
        value_enum,
        default_value_t = ColorChoice::Auto,
        value_name = "WHEN"
    )]
    color: ColorChoice,
    /// Reduce human output to verdicts and mandatory security caveats.
    #[arg(short = 'q', long, global = true, conflicts_with = "verbose")]
    quiet: bool,
    /// Show expanded details (untruncated lists, timing, and phase progress;
    /// `inspect` keeps 12-char digests unless `--full-digests` is passed).
    #[arg(short = 'v', long, global = true, conflicts_with = "quiet")]
    verbose: bool,
    /// Enable an opt-in Anneal unstable feature (repeatable; pass `-Z help`
    /// to list registered features).
    #[arg(
        short = 'Z',
        long = "anneal-unstable",
        global = true,
        action = clap::ArgAction::Append,
        value_name = "FEATURE"
    )]
    anneal_unstable: Vec<String>,
    #[command(subcommand)]
    command: Option<Command>,
}

#[derive(Subcommand)]
enum Command {
    /// Install or reuse the versioned Anneal toolchain archive.
    ///
    /// Without `--local-archive`, reuses an existing cached installation for
    /// this version or installs the pinned remote archive. With
    /// `--local-archive`, replaces any existing cached installation for this
    /// version while coordinating with concurrent `verify` runs via the cache
    /// lock. Pass `--clear-old` to remove older cached toolchain directories
    /// without prompting; on an interactive terminal without `--clear-old`,
    /// prompts before removing them.
    #[cfg(feature = "setup")]
    Setup {
        /// Install a local archive, replacing any existing cached version.
        #[arg(long, value_name = "path")]
        local_archive: Option<PathBuf>,
        /// Remove older cached toolchain directories without prompting.
        #[arg(long)]
        clear_old: bool,
    },
    /// Scaffold starter Spec.lean and Proof.lean proof files.
    Init(init::InitArgs),
    /// Print the bundled agent skill or a named companion skill.
    Skill {
        /// Skill to print, or `list` to list the bundled skills.
        #[arg(value_enum)]
        topic: Option<SkillTopic>,
        /// Print a complete Rust, request, and Lean example.
        #[arg(long, conflicts_with = "topic")]
        example: bool,
        /// MIR profile for `--example` (v2: references, raw pointers, slices).
        #[arg(long, value_enum, requires = "example", conflicts_with = "topic")]
        profile: Option<init::InitProfile>,
    },
    /// Capture a configured compilation and check its authored source proof.
    #[command(after_help = "Run `cargo anneal skill` to print the bundled agent skill.")]
    Verify(Box<verify::VerifyArgs>),
    /// Offline inspection and comparison of Receipt Schema v3 JSON envelopes.
    Inspect(Box<inspect::InspectArgs>),
    /// Compute, write, or check a static-DAG `anneal-shards.json` plan.
    ShardPlan(Box<verify::ShardPlanArgs>),
    /// Evaluate reporting policy, audit drafts, stage outside git repos, and
    /// build handoff links.
    ReportUpstream(Box<report_upstream::ReportUpstreamArgs>),
}

/// Names a `cargo anneal skill` topic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
enum SkillTopic {
    /// List the bundled skills.
    List,
    /// Run Anneal verification with `cargo anneal`.
    CargoAnneal,
    /// Author and audit Anneal specifications.
    SpecAuthoring,
    /// Scale Anneal Lean proofs.
    ProofScaling,
    /// Audit the boundary between an Anneal proof and the shipped crate.
    BoundaryAudit,
    /// Prepare privacy-scrubbed, user-approved upstream reports.
    ReportUpstream,
}

/// Lists each bundled skill topic with its contents.
///
/// The companion skills are checked-in copies of `skills/*/SKILL.md`
/// so that a packaged `.crate` builds without files outside the package; a
/// unit test keeps the copies byte-identical in repository checkouts.
const SKILLS: &[(SkillTopic, &str, &str)] = &[
    (SkillTopic::CargoAnneal, "cargo-anneal", include_str!("../skills/cargo-anneal/SKILL.md")),
    (
        SkillTopic::SpecAuthoring,
        "spec-authoring",
        include_str!("../assets/skills/spec-authoring/SKILL.md"),
    ),
    (
        SkillTopic::ProofScaling,
        "proof-scaling",
        include_str!("../assets/skills/proof-scaling/SKILL.md"),
    ),
    (
        SkillTopic::BoundaryAudit,
        "boundary-audit",
        include_str!("../assets/skills/boundary-audit/SKILL.md"),
    ),
    (
        SkillTopic::ReportUpstream,
        "report-upstream",
        include_str!("../assets/skills/report-upstream/SKILL.md"),
    ),
];

fn skill_output(
    topic: Option<SkillTopic>,
    example: bool,
    profile: Option<init::InitProfile>,
) -> String {
    if example {
        return match profile.unwrap_or(init::InitProfile::V1) {
            init::InitProfile::V1 => scalar_example(),
            init::InitProfile::V2 => profile_v2_example(),
        };
    }
    match topic.unwrap_or(SkillTopic::CargoAnneal) {
        SkillTopic::List => {
            let mut out =
                String::from("Bundled skills (print one with `cargo anneal skill <TOPIC>`):\n");
            for (_, name, contents) in SKILLS {
                let about = skill_summary(contents);
                out.push_str(&format!("  {name:<16}{about}\n"));
            }
            out
        }
        topic => SKILLS
            .iter()
            .find(|(t, _, _)| *t == topic)
            .map(|(_, _, contents)| (*contents).to_owned())
            .expect("every printable topic is bundled"),
    }
}

/// Return the skill's title (its first `# ` heading), or an empty string.
fn skill_summary(contents: &str) -> &str {
    contents.lines().find_map(|line| line.strip_prefix("# ")).unwrap_or("").trim()
}

enum Action {
    Print { output: String, color: ColorChoice, quiet: bool, verbose: bool },
    Verify { args: Box<verify::VerifyArgs>, color: ColorChoice, quiet: bool, verbose: bool },
    Inspect { args: Box<inspect::InspectArgs>, color: ColorChoice, quiet: bool, verbose: bool },
    ShardPlan(Box<verify::ShardPlanArgs>),
    ReportUpstream(Box<report_upstream::ReportUpstreamArgs>),
}

#[derive(Debug)]
enum Failure {
    Arguments(clap::Error),
    Operation { error: String, color: ColorChoice },
}

fn subcommand_for_error(name: &str) -> clap::Command {
    let mut root = Cli::command();
    root.build();
    root.find_subcommand(name).cloned().unwrap_or(root)
}

fn parse(mut args: Vec<OsString>) -> Result<Cli, clap::Error> {
    // Cargo passes its subcommand name as the first argument. Both invocation
    // routes use the same parser after removing that one Cargo-owned argument.
    if args.get(1).is_some_and(|arg| arg == "anneal") {
        args.remove(1);
    }
    let cli = Cli::try_parse_from(args)?;
    let mut help_requested = false;
    let mut graduated_warnings = Vec::new();
    for flag in &cli.anneal_unstable {
        match resolve_unstable_flag(flag) {
            Ok(UnstableFlagResolution::Help) => help_requested = true,
            Ok(UnstableFlagResolution::Active(_)) => {}
            Ok(UnstableFlagResolution::Graduated(grad)) => {
                graduated_warnings.push(format_graduated_warning(grad));
            }
            Err(msg) => {
                return Err(Cli::command().error(ErrorKind::InvalidValue, msg));
            }
        }
    }
    if !help_requested {
        match cli.command {
            Some(Command::Verify(ref verify_args)) => {
                verify_args.validate(subcommand_for_error("verify"))?;
            }
            Some(Command::Inspect(ref inspect_args)) => {
                inspect_args.validate(subcommand_for_error("inspect"))?;
            }
            Some(Command::ShardPlan(ref shard_args)) => {
                shard_args.validate(subcommand_for_error("shard-plan"))?;
            }
            _ => {}
        }
        for warn in graduated_warnings {
            eprintln!("{warn}");
        }
    }
    Ok(cli)
}

fn scalar_example() -> String {
    format!(
        "# Verify that `zero()` always returns 0\n\n\
         Save these four files together in a scratch directory. Run \
         `cargo anneal verify --request request.json` there after toolchain setup.\n\n\
         ## `lib.rs`\n\n```rust\n{rust}```\n\n\
         ## `request.json`\n\n```json\n{request}```\n\n\
         ## `Spec.lean`\n\n```lean\n{spec}```\n\n\
         ## `Proof.lean`\n\n```lean\n{proof}```\n",
        rust = include_str!("../assets/scalar/lib.rs"),
        request = include_str!("../assets/scalar/request.json"),
        spec = include_str!("../assets/scalar/Spec.lean"),
        proof = include_str!("../assets/scalar/Proof.lean"),
    )
}

fn profile_v2_example() -> String {
    format!(
        "# Verify an `unsafe` pointer load (`load_u32`) under MIR Profile v2\n\n\
         Save these four files together in a scratch directory. Run \
         `cargo anneal verify --request request.json` there after toolchain setup.\n\n\
         ## `lib.rs`\n\n```rust\n{rust}```\n\n\
         ## `request.json`\n\n```json\n{request}```\n\n\
         ## `Spec.lean`\n\n```lean\n{spec}```\n\n\
         ## `Proof.lean`\n\n```lean\n{proof}```\n",
        rust = include_str!("../assets/profile_v2/lib.rs"),
        request = include_str!("../assets/profile_v2/request.json"),
        spec = include_str!("../assets/profile_v2/Spec.lean"),
        proof = include_str!("../assets/profile_v2/Proof.lean"),
    )
}

#[cfg(feature = "setup")]
fn dispatch(
    cli: Cli,
    install: impl FnOnce(Option<PathBuf>, bool, bool) -> Result<PathBuf, String>,
) -> Result<Action, Failure> {
    let Cli { color, quiet, verbose, anneal_unstable, command } = cli;
    if anneal_unstable.iter().any(|f| f == "help") {
        return Ok(Action::Print { output: render_unstable_help(), color, quiet, verbose });
    }
    match command {
        None => Ok(Action::Print {
            output: format!("{}\n", Cli::command().render_help()),
            color,
            quiet,
            verbose,
        }),
        Some(Command::Setup { local_archive, clear_old }) => {
            let root = install(local_archive, clear_old, quiet)
                .map_err(|error| Failure::Operation { error, color })?;
            Ok(Action::Print {
                output: format!("Installed Anneal toolchain at {}\n", root.display()),
                color,
                quiet,
                verbose,
            })
        }
        Some(Command::Init(args)) => init::run(args)
            .map(|output| Action::Print { output, color, quiet, verbose })
            .map_err(|error| Failure::Operation { error, color }),
        Some(Command::Skill { topic, example, profile }) => Ok(Action::Print {
            output: skill_output(topic, example, profile),
            color,
            quiet,
            verbose,
        }),
        Some(Command::Verify(args)) => Ok(Action::Verify { args, color, quiet, verbose }),
        Some(Command::Inspect(args)) => Ok(Action::Inspect { args, color, quiet, verbose }),
        Some(Command::ShardPlan(args)) => Ok(Action::ShardPlan(args)),
        Some(Command::ReportUpstream(args)) => Ok(Action::ReportUpstream(args)),
    }
}

#[cfg(not(feature = "setup"))]
fn dispatch(cli: Cli) -> Result<Action, Failure> {
    let Cli { color, quiet, verbose, anneal_unstable, command } = cli;
    if anneal_unstable.iter().any(|f| f == "help") {
        return Ok(Action::Print { output: render_unstable_help(), color, quiet, verbose });
    }
    match command {
        None => Ok(Action::Print {
            output: format!("{}\n", Cli::command().render_help()),
            color,
            quiet,
            verbose,
        }),
        Some(Command::Init(args)) => init::run(args)
            .map(|output| Action::Print { output, color, quiet, verbose })
            .map_err(|error| Failure::Operation { error, color }),
        Some(Command::Skill { topic, example, profile }) => Ok(Action::Print {
            output: skill_output(topic, example, profile),
            color,
            quiet,
            verbose,
        }),
        Some(Command::Verify(args)) => Ok(Action::Verify { args, color, quiet, verbose }),
        Some(Command::Inspect(args)) => Ok(Action::Inspect { args, color, quiet, verbose }),
        Some(Command::ShardPlan(args)) => Ok(Action::ShardPlan(args)),
        Some(Command::ReportUpstream(args)) => Ok(Action::ReportUpstream(args)),
    }
}

fn parse_action(args: Vec<OsString>) -> Result<Result<Cli, Action>, Failure> {
    match parse(args) {
        Ok(cli) => Ok(Ok(cli)),
        Err(error)
            if matches!(error.kind(), ErrorKind::DisplayHelp | ErrorKind::DisplayVersion) =>
        {
            Ok(Err(Action::Print {
                output: error.to_string(),
                color: ColorChoice::Auto,
                quiet: false,
                verbose: false,
            }))
        }
        Err(error) => Err(Failure::Arguments(error)),
    }
}

#[cfg(feature = "setup")]
fn run(
    args: Vec<OsString>,
    install: impl FnOnce(Option<PathBuf>, bool, bool) -> Result<PathBuf, String>,
) -> Result<Action, Failure> {
    match parse_action(args)? {
        Ok(cli) => dispatch(cli, install),
        Err(action) => Ok(action),
    }
}

#[cfg(not(feature = "setup"))]
fn run(args: Vec<OsString>) -> Result<Action, Failure> {
    match parse_action(args)? {
        Ok(cli) => dispatch(cli),
        Err(action) => Ok(action),
    }
}

pub fn main() -> ExitCode {
    #[cfg(feature = "setup")]
    let outcome = run(env::args_os().collect(), setup::install_with_quiet);
    #[cfg(not(feature = "setup"))]
    let outcome = run(env::args_os().collect());

    match outcome {
        Ok(Action::Print { output, color, quiet, verbose }) => {
            let (mut session, _) = OutputSession::live(color, quiet, verbose, VerifyFormat::Human);
            finish_with_writers(&mut session, output.as_bytes(), 0)
        }
        Ok(Action::Verify { args, color, quiet, verbose }) => {
            verify::main(*args, color, quiet, verbose)
        }
        Ok(Action::Inspect { args, color, quiet, verbose }) => {
            inspect::main(*args, color, quiet, verbose)
        }
        Ok(Action::ShardPlan(args)) => verify::main_shard_plan(*args),
        Ok(Action::ReportUpstream(args)) => report_upstream::main(*args),
        Err(Failure::Arguments(error)) => {
            let (mut session, _) =
                OutputSession::live(ColorChoice::Auto, false, false, VerifyFormat::Human);
            session.write_clap_error(&error);
            ExitCode::from(2)
        }
        Err(Failure::Operation { error, color }) => {
            let (mut session, _) = OutputSession::live(color, false, false, VerifyFormat::Human);
            let _ = session.write_stderr_error(&error);
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    fn args(values: &[&str]) -> Vec<OsString> {
        values.iter().map(OsString::from).collect()
    }

    #[cfg(feature = "setup")]
    fn must_not_install(_: Option<PathBuf>, _: bool, _: bool) -> Result<PathBuf, String> {
        panic!("argument handling must not install a toolchain")
    }

    fn run_without_install(args: Vec<OsString>) -> Result<Action, Failure> {
        #[cfg(feature = "setup")]
        {
            run(args, must_not_install)
        }
        #[cfg(not(feature = "setup"))]
        {
            run(args)
        }
    }

    fn output(action: Action) -> String {
        match action {
            Action::Print { output, .. } => output,
            Action::Verify { .. }
            | Action::Inspect { .. }
            | Action::ShardPlan(_)
            | Action::ReportUpstream(_) => {
                panic!("expected printable output")
            }
        }
    }

    #[test]
    fn help_and_version_do_not_install() {
        for prefix in [&["cargo-anneal"][..], &["cargo-anneal", "anneal"]] {
            for suffix in [
                &[][..],
                &["help"],
                &["-h"],
                &["--help"],
                #[cfg(feature = "setup")]
                &["setup", "-h"],
                #[cfg(feature = "setup")]
                &["setup", "--help"],
                #[cfg(feature = "setup")]
                &["help", "setup"],
                &["verify", "-h"],
                &["verify", "--help"],
                &["help", "verify"],
                &["inspect", "-h"],
                &["inspect", "--help"],
                &["help", "inspect"],
                &["shard-plan", "-h"],
                &["shard-plan", "--help"],
                &["help", "shard-plan"],
                &["report-upstream", "-h"],
                &["report-upstream", "--help"],
                &["help", "report-upstream"],
            ] {
                let output = output(
                    run_without_install(args(&[prefix, suffix].concat()))
                        .expect("help must succeed"),
                );
                assert!(output.contains("Usage:"), "{output}");
                if suffix == ["verify", "--help"] {
                    assert!(output.contains("--max-inspector-output-bytes"), "{output}");
                    assert!(output.contains("--child-timeout-secs"), "{output}");
                }
                if suffix == ["inspect", "--help"] {
                    assert!(output.contains("--max-receipt-bytes"), "{output}");
                }
                if suffix.is_empty() {
                    #[cfg(feature = "setup")]
                    assert!(output.contains("setup"), "{output}");
                    #[cfg(not(feature = "setup"))]
                    assert!(!output.contains("setup"), "{output}");
                    assert!(output.contains("verify"), "{output}");
                    assert!(output.contains("inspect"), "{output}");
                    assert!(output.contains("shard-plan"), "{output}");
                    assert!(output.contains("report-upstream"), "{output}");
                }
            }
            for suffix in ["-V", "--version"] {
                let output = output(
                    run_without_install(args(&[prefix, &[suffix]].concat()))
                        .expect("version must succeed"),
                );
                assert_eq!(output, format!("cargo-anneal {}\n", env!("CARGO_PKG_VERSION")));
            }
        }
    }

    #[test]
    fn malformed_arguments_are_argument_failures() {
        for suffix in [
            &["unknown"][..],
            &["--unknown"],
            #[cfg(not(feature = "setup"))]
            &["setup"],
            #[cfg(feature = "setup")]
            &["setup", "--unknown"],
            #[cfg(feature = "setup")]
            &["setup", "--local-archive"],
            #[cfg(feature = "setup")]
            &["setup", "--local-archive", "--unknown"],
            &["verify"],
            &["verify", "--request"],
            &["verify", "--request", "request.json", "--unknown"],
            &["verify", "--request", "request.json", "--manifest-path", "Cargo.toml"],
            &[
                "verify",
                "--request",
                "request.json",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &[
                "verify",
                "--manifest-path",
                "Cargo.toml",
                "--proof-dir",
                "proof",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &[
                "verify",
                "--proof-dir",
                "proof",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &["verify", "--request", "request.json", "--select", "subject::function"],
            &["verify", "--request", "request.json", "--features", "std"],
            &["verify", "--request", "request.json", "--all-features"],
            &["verify", "--request", "request.json", "--no-default-features"],
            &[
                "verify",
                "--features",
                "std",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &["verify", "--request", "request.json", "--export-lean-lib"],
            &["verify", "--request", "request.json", "--overwrite-artifacts"],
            &["verify", "--request", "request.json", "--capture", "cap"],
            &["verify", "--request", "request.json", "--sysroot", "sys"],
            &["verify", "--request", "request.json", "--allow-unpinned-lean"],
            &[
                "verify",
                "--request",
                "request.json",
                "--allow-stdlib-crate",
                "--allow-unstable-feature",
                "doc_cfg",
            ],
            &[
                "verify",
                "rustc",
                "lib.rs",
                "--crate-name",
                "core",
                "--stdlib-crate",
                "core",
                "--select",
                "f",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &["verify", "--request", "request.json", "--lean-memory-mb", "0"],
            &["verify", "--request", "request.json", "--max-inspector-output-bytes", "0"],
            &["verify", "--request", "request.json", "--max-inspector-output-bytes", "1073741825"],
            &["verify", "--request", "request.json", "--max-inspector-output-bytes", "-1"],
            &["verify", "--request", "request.json", "--max-inspector-output-bytes", "abc"],
            &["verify", "--request", "request.json", "--child-timeout-secs", "0"],
            &["verify", "--request", "request.json", "--child-timeout-secs", "86401"],
            &["verify", "--request", "request.json", "--child-timeout-secs", "abc"],
            &["inspect", "receipt.json", "--max-receipt-bytes", "0"],
            &["inspect", "receipt.json", "--max-receipt-bytes", "1073741825"],
            &["inspect", "receipt.json", "--max-receipt-bytes", "-1"],
            &["inspect", "receipt.json", "--max-receipt-bytes", "abc"],
            &[
                "verify",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--env",
                "MISSING_EQUALS",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
            &[
                "verify",
                "rustc",
                "lib.rs",
                "--crate-name",
                "c",
                "--env",
                "CARGO_PKG_VERSION=0.1.0",
                "--env",
                "CARGO_PKG_VERSION=0.2.0",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ],
        ] {
            let failure = run_without_install(args(&[&["cargo-anneal"], suffix].concat()))
                .err()
                .expect("malformed arguments must fail");
            let error = match failure {
                Failure::Arguments(error) => error,
                other => panic!("expected an argument failure, got {other:?}"),
            };
            assert_eq!(error.exit_code(), 2);
            assert!(error.to_string().contains("error:"));
        }
    }

    #[cfg(feature = "setup")]
    #[test]
    fn setup_dispatch_preserves_archive_and_operation_result() {
        for archive in [None, Some(PathBuf::from("local archive.tar.zst"))] {
            for clear_old in [false, true] {
                let mut input = args(&["cargo-anneal", "setup"]);
                if let Some(path) = &archive {
                    input.push("--local-archive".into());
                    input.push(path.as_os_str().into());
                }
                if clear_old {
                    input.push("--clear-old".into());
                }
                let output = output(
                    run(input.clone(), |actual_archive, actual_clear_old, actual_quiet| {
                        assert_eq!(actual_archive, archive);
                        assert_eq!(actual_clear_old, clear_old);
                        assert!(!actual_quiet);
                        Ok(PathBuf::from("installed toolchain"))
                    })
                    .expect("setup must return the operation's success"),
                );
                assert_eq!(output, "Installed Anneal toolchain at installed toolchain\n");

                let failure = run(input, |_, _, _| Err("archive unavailable".into()))
                    .err()
                    .expect("setup must return the operation's failure");
                assert!(matches!(
                    failure,
                    Failure::Operation { error: message, .. } if message == "archive unavailable"
                ));
            }
        }
    }

    #[test]
    fn verify_dispatch_preserves_both_invocation_routes() {
        for prefix in [&["cargo-anneal"][..], &["cargo-anneal", "anneal"]] {
            #[cfg(feature = "setup")]
            let cases: &[&[&str]] = &[
                &["verify", "--request", "request.json"],
                &["verify", "--request", "request.json", "--allow-stdlib-crate"],
                &[
                    "verify",
                    "--allow-stdlib-crate",
                    "rustc",
                    "src/lib.rs",
                    "--crate-name",
                    "core",
                    "--stdlib-crate",
                    "core",
                    "--select",
                    "f",
                    "--spec-file",
                    "Spec=Spec.lean",
                    "--proof-file",
                    "Proof=Proof.lean",
                ],
                &[
                    "verify",
                    "--manifest-path",
                    "Cargo.toml",
                    "--proof-dir",
                    "proof",
                    "--no-default-features",
                    "--features",
                    "std,i128",
                    "--select",
                    "subject::function",
                ],
                &[
                    "verify",
                    "--lean",
                    "lean",
                    "rustc",
                    "src/lib.rs",
                    "--crate-name",
                    "foo",
                    "--env",
                    "CARGO_PKG_VERSION=0.8.64",
                    "--spec-file",
                    "Spec=Spec.lean",
                    "--proof-file",
                    "Proof=Proof.lean",
                ],
                &[
                    "verify",
                    "rustc",
                    "src/lib.rs",
                    "--crate-name",
                    "foo",
                    "--env",
                    "CARGO_PKG_VERSION=0.8.64",
                    "--spec-file",
                    "Spec=Spec.lean",
                    "--proof-file",
                    "Proof=Proof.lean",
                    "--lean",
                    "lean",
                    "--allow-unpinned-lean",
                    "--artifacts",
                    "out",
                    "--export-lean-lib",
                    "--overwrite-artifacts",
                    "--lean-memory-mb",
                    "4096",
                    "--max-inspector-output-bytes",
                    "268435456",
                ],
            ];
            #[cfg(not(feature = "setup"))]
            let cases: &[&[&str]] = &[
                &[
                    "verify",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "--lean",
                    "lean",
                    "--request",
                    "request.json",
                ],
                &[
                    "verify",
                    "--manifest-path",
                    "Cargo.toml",
                    "--proof-dir",
                    "proof",
                    "--select",
                    "subject::function",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "--lean",
                    "lean",
                ],
                &[
                    "verify",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "rustc",
                    "src/lib.rs",
                    "--crate-name",
                    "foo",
                    "--env",
                    "CARGO_PKG_VERSION=0.8.64",
                    "--spec-file",
                    "Spec=Spec.lean",
                    "--proof-file",
                    "Proof=Proof.lean",
                    "--lean",
                    "lean",
                ],
            ];
            for suffix in cases {
                let action = run_without_install(args(&[prefix, suffix].concat()))
                    .expect("verify arguments must parse and dispatch");
                assert!(matches!(action, Action::Verify { .. }));
            }
        }

        // Global `--color`, `-q`/`--quiet`, `-v`/`--verbose`, `--format`, and
        // `--receipt-out` parse cleanly before and after subcommands, while
        // `-q -v` and invalid enum values fail argument parsing.
        let valid_action = run_without_install(args(&[
            "cargo-anneal",
            "--color",
            "always",
            "-v",
            "verify",
            "--format",
            "json",
            "--receipt-out",
            "out/receipt.json",
            "--capture",
            "cap",
            "--sysroot",
            "sys",
            "--lean",
            "lean",
            "--request",
            "request.json",
        ]))
        .expect("global output flags must parse");
        assert!(matches!(
            valid_action,
            Action::Verify { color: ColorChoice::Always, quiet: false, verbose: true, .. }
        ));

        for bad in [
            &["cargo-anneal", "-q", "-v", "skill"][..],
            &["cargo-anneal", "--color", "bogus", "skill"],
            &[
                "cargo-anneal",
                "verify",
                "--format",
                "yaml",
                "--capture",
                "cap",
                "--sysroot",
                "sys",
                "--lean",
                "lean",
                "--request",
                "request.json",
            ],
        ] {
            assert!(
                matches!(run_without_install(args(bad)), Err(Failure::Arguments(_))),
                "{bad:?} must fail argument parsing"
            );
        }
    }

    #[test]
    fn skill_topics_print_bundled_skills_and_preserve_defaults() {
        let print = |suffix: &[&str]| {
            output(
                run_without_install(args(&[&["cargo-anneal", "skill"], suffix].concat()))
                    .expect("skill must print"),
            )
        };
        let cargo_anneal = include_str!("../skills/cargo-anneal/SKILL.md");
        assert_eq!(print(&[]), cargo_anneal);
        assert_eq!(print(&["cargo-anneal"]), cargo_anneal);
        assert_eq!(print(&["--example"]), scalar_example());
        assert_eq!(print(&["--example", "--profile", "v1"]), scalar_example());
        let v2 = print(&["--example", "--profile", "v2"]);
        assert_eq!(v2, profile_v2_example());
        assert!(v2.contains("load_u32") && v2.contains("SpecsV2"), "{v2}");
        assert_eq!(
            print(&["spec-authoring"]),
            include_str!("../assets/skills/spec-authoring/SKILL.md")
        );
        assert_eq!(
            print(&["proof-scaling"]),
            include_str!("../assets/skills/proof-scaling/SKILL.md")
        );
        assert_eq!(
            print(&["boundary-audit"]),
            include_str!("../assets/skills/boundary-audit/SKILL.md")
        );
        assert_eq!(
            print(&["report-upstream"]),
            include_str!("../assets/skills/report-upstream/SKILL.md")
        );
        assert!(cargo_anneal.contains("cargo anneal skill spec-authoring"));
        assert!(cargo_anneal.contains("cargo anneal skill proof-scaling"));
        assert!(cargo_anneal.contains("cargo anneal skill boundary-audit"));
        assert!(cargo_anneal.contains("cargo anneal skill report-upstream"));

        let list = print(&["list"]);
        for name in
            ["cargo-anneal", "spec-authoring", "proof-scaling", "boundary-audit", "report-upstream"]
        {
            assert!(list.lines().any(|l| l.trim_start().starts_with(name)), "{list}");
        }
        assert!(list.contains("Author and audit Anneal specifications"), "{list}");
        assert!(
            list.contains("Audit the boundary between an Anneal proof and the shipped crate"),
            "{list}"
        );
        assert!(list.contains("Prepare user-approved upstream reports"), "{list}");

        for bad in [
            &["unknown"][..],
            &["list", "--example"],
            &["spec-authoring", "--example"],
            &["--profile", "v2"],
            &["list", "--profile", "v2"],
        ] {
            let Err(Failure::Arguments(error)) =
                run_without_install(args(&[&["cargo-anneal", "skill"], bad].concat()))
            else {
                panic!("`skill {bad:?}` must be an argument failure");
            };
            assert_eq!(error.exit_code(), 2);
        }
    }

    /// Keeps the packaged companion skill copies identical to their canonical
    /// sources whenever the repository checkout is available.
    #[test]
    fn bundled_companion_skills_match_repository_sources() {
        let skills = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../skills");
        if !skills.join("README.md").is_file() {
            // A standalone unpacked `.crate` has no repository checkout.
            return;
        }
        for (_, name, contents) in &SKILLS[1..] {
            let canonical = std::fs::read_to_string(skills.join(name).join("SKILL.md")).unwrap();
            assert!(
                canonical == *contents,
                "trusted/cargo-anneal/assets/skills/{name}/SKILL.md is stale; copy \
                 skills/{name}/SKILL.md over it"
            );
        }
    }

    #[cfg(all(unix, feature = "setup"))]
    #[test]
    fn archive_paths_do_not_require_utf8() {
        use std::os::unix::ffi::OsStringExt as _;

        let path = OsString::from_vec(b"archive-\xff.tar.zst".to_vec());
        let cli = parse(vec![
            "cargo-anneal".into(),
            "setup".into(),
            "--local-archive".into(),
            path.clone(),
        ])
        .expect("OS-native archive path must parse");
        assert!(matches!(
            cli.command,
            Some(Command::Setup { local_archive: Some(actual), clear_old: false })
                if actual.as_os_str() == path
        ));
    }
    #[test]
    fn inspect_dispatch_and_validation_work() {
        for route in [vec!["cargo-anneal", "inspect"], vec!["cargo-anneal", "anneal", "inspect"]] {
            let mut argv = route;
            argv.push("receipt.json");
            let action = run_without_install(args(&argv)).expect("parse inspect");
            assert!(matches!(
                action,
                Action::Inspect { ref args, .. }
                    if args.receipt.as_deref() == Some(std::path::Path::new("receipt.json"))
                        && args.max_receipt_bytes
                            == crate::core::inspect::DEFAULT_MAX_RECEIPT_JSON_BYTES as u64
            ));
        }

        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "receipt.json",
                "--max-receipt-bytes",
                "268435456",
            ])),
            Ok(Action::Inspect { ref args, .. }) if args.max_receipt_bytes == 268_435_456
        ));

        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "--diff",
                "a.json",
                "b.json",
                "--max-receipt-bytes",
                "1073741824",
            ])),
            Ok(Action::Inspect { ref args, .. }) if args.max_receipt_bytes == 1_073_741_824
        ));

        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "receipt.json",
                "--color",
                "always",
                "-v",
            ])),
            Ok(Action::Inspect { color: ColorChoice::Always, quiet: false, verbose: true, .. })
        ));
        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "--color",
                "never",
                "-q",
                "inspect",
                "receipt.json",
            ])),
            Ok(Action::Inspect { color: ColorChoice::Never, quiet: true, verbose: false, .. })
        ));

        assert!(matches!(
            run_without_install(args(&["cargo-anneal", "inspect", "--diff", "-", "-"])),
            Err(Failure::Arguments(_))
        ));

        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "--diff",
                "a.json",
                "b.json",
                "--check",
            ])),
            Err(Failure::Arguments(_))
        ));
    }

    #[test]
    fn shard_plan_dispatch_and_validation() {
        for prefix in [&["cargo-anneal"][..], &["cargo-anneal", "anneal"]] {
            #[cfg(feature = "setup")]
            let ok_cases: &[&[&str]] = &[
                &["shard-plan", "--request", "request.json", "--write", "anneal-shards.json"],
                &["shard-plan", "--manifest-path", "Cargo.toml", "--check", "anneal-shards.json"],
            ];
            #[cfg(not(feature = "setup"))]
            let ok_cases: &[&[&str]] = &[
                &[
                    "shard-plan",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "--request",
                    "request.json",
                    "--write",
                    "anneal-shards.json",
                ],
                &[
                    "shard-plan",
                    "--capture",
                    "cap",
                    "--sysroot",
                    "sys",
                    "--manifest-path",
                    "Cargo.toml",
                    "--check",
                    "anneal-shards.json",
                ],
            ];
            for suffix in ok_cases {
                let action = run_without_install(args(&[prefix, suffix].concat()))
                    .expect("shard-plan arguments must parse and dispatch");
                assert!(matches!(action, Action::ShardPlan(_)));
            }
        }
        assert!(run_without_install(args(&["cargo-anneal", "shard-plan"])).is_err());
        assert!(
            run_without_install(args(&[
                "cargo-anneal",
                "shard-plan",
                "--request",
                "request.json",
                "--write",
                "a.json",
                "--check",
                "b.json",
            ]))
            .is_err()
        );
    }

    #[test]
    fn anneal_unstable_flag_and_rust_feature_alias() {
        let help_action = run_without_install(args(&["cargo-anneal", "-Z", "help"]))
            .expect("-Z help must print live unstable feature list");
        match help_action {
            Action::Print { output, .. } => {
                assert!(output.contains("Opt-in unstable features"), "{output}");
            }
            _ => panic!("expected Action::Print for -Z help"),
        }
        assert!(matches!(
            run_without_install(args(&["cargo-anneal", "-Z", "unknown_feature"])),
            Err(Failure::Arguments(_))
        ));
        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "receipt.json",
                "--allow-anneal-unstable=mir_alloc",
            ])),
            Ok(Action::Inspect { .. })
        ));
        assert!(matches!(
            run_without_install(args(&[
                "cargo-anneal",
                "inspect",
                "receipt.json",
                "--passive",
                "--allow-anneal-unstable=mir_alloc",
            ])),
            Err(Failure::Arguments(_))
        ));
        for flag in ["--allow-unmodeled-rust-feature=fn_align", "--allow-unstable-feature=fn_align"]
        {
            #[cfg(feature = "setup")]
            let argv = &["cargo-anneal", "verify", "--request", "request.json", flag][..];
            #[cfg(not(feature = "setup"))]
            let argv = &[
                "cargo-anneal",
                "verify",
                "--capture",
                "cap",
                "--sysroot",
                "sys",
                "--lean",
                "lean",
                "--request",
                "request.json",
                flag,
            ][..];
            assert!(matches!(run_without_install(args(argv)), Ok(Action::Verify { .. })), "{flag}");
        }
    }

    // Zero-dependency hand-written skill-hygiene matcher kept in semantic
    // lockstep with `skill_hygiene_line_findings` in `ci/check_pr_hygiene.py`.
    mod skill_hygiene {
        fn is_word(b: u8) -> bool {
            b.is_ascii_alphanumeric() || b == b'_'
        }

        fn is_theory_char(b: u8) -> bool {
            b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-')
        }

        fn find_positions<'a>(line: &'a str, needle: &'a str) -> impl Iterator<Item = usize> + 'a {
            let mut start = 0;
            std::iter::from_fn(move || {
                let rel = line[start..].find(needle)?;
                let pos = start + rel;
                start = pos + 1;
                while start < line.len() && !line.is_char_boundary(start) {
                    start += 1;
                }
                Some(pos)
            })
        }

        fn has_word(line: &str, needle: &str) -> bool {
            let b = line.as_bytes();
            find_positions(line, needle).any(|p| {
                (p == 0 || !is_word(b[p - 1]))
                    && (p + needle.len() == b.len() || !is_word(b[p + needle.len()]))
            })
        }

        fn has_ascii_ci(line: &str, needle: &str) -> bool {
            let (lb, nb) = (line.as_bytes(), needle.as_bytes());
            nb.len() <= lb.len()
                && (0..=lb.len() - nb.len()).any(|p| lb[p..p + nb.len()].eq_ignore_ascii_case(nb))
        }

        fn shortlink_prefix_ok(b: &[u8], pos: usize) -> bool {
            pos == 0
                || !(b[pos - 1].is_ascii_alphanumeric()
                    || matches!(b[pos - 1], b'_' | b'.' | b'/' | b'-'))
                || (pos >= 3 && &b[pos - 3..pos] == b"://")
        }

        fn has_shortlink(line: &str) -> bool {
            let b = line.as_bytes();
            ["b/", "cl/", "yaqs/", "xid/", "fxr/"].iter().any(|&pfx| {
                find_positions(line, pfx).any(|p| {
                    if !shortlink_prefix_ok(b, p) {
                        return false;
                    }
                    let d0 = p + pfx.len();
                    let d1 = d0 + b[d0..].iter().take_while(|c| c.is_ascii_digit()).count();
                    d1 - d0 >= 4 && (d1 == b.len() || !is_word(b[d1]))
                })
            })
        }

        fn has_go_shortlink(line: &str) -> bool {
            const EXTS: &[&str] = &[
                "rs", "py", "go", "lean", "md", "toml", "json", "yaml", "yml", "sh", "c", "h",
                "cc", "cpp", "hpp", "txt", "lock",
            ];
            let b = line.as_bytes();
            find_positions(line, "go/").any(|p| {
                let s0 = p + 3;
                if !shortlink_prefix_ok(b, p) || s0 >= b.len() || !b[s0].is_ascii_alphanumeric() {
                    return false;
                }
                let s1 = s0
                    + 1
                    + b[s0 + 1..]
                        .iter()
                        .take_while(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'))
                        .count();
                if s1 - s0 < 3 {
                    return false;
                }
                if s1 < b.len() && b[s1] == b'.' {
                    let e0 = s1 + 1;
                    let e1 = e0 + b[e0..].iter().take_while(|c| is_word(**c)).count();
                    if EXTS.contains(&&line[e0..e1]) {
                        return false;
                    }
                }
                true
            })
        }

        fn token_prefix(line: &str, pos: usize) -> &str {
            let s = &line[..pos];
            let i = s
                .rfind(|c: char| matches!(c, ' ' | '\t' | '(' | '`' | '[' | '"' | '\'' | '|'))
                .map_or(0, |k| k + 1);
            s[i..].trim_start_matches('<')
        }

        fn is_tag_delim(b: u8) -> bool {
            b == b'/'
                || b.is_ascii_whitespace()
                || b == b'\x0b'
                || matches!(b, b'`' | b')' | b']' | b'|' | b'"' | b'\'')
        }

        fn valid_tag(seg: &str) -> bool {
            !seg.is_empty() && !seg.bytes().any(is_tag_delim)
        }

        fn is_pinned_zc_anneal(pfx: &str) -> bool {
            [
                "https://github.com/google/zerocopy/blob/anneal-v",
                "https://github.com/google/zerocopy/tree/anneal-v",
            ]
            .iter()
            .filter_map(|base| pfx.strip_prefix(base))
            .any(|rest| rest.strip_suffix('/').is_some_and(valid_tag))
        }

        fn is_pinned_repo_root(pfx: &str) -> bool {
            [
                "https://github.com/google/anneal/blob/anneal-v",
                "https://github.com/google/anneal/tree/anneal-v",
            ]
            .iter()
            .filter_map(|base| pfx.strip_prefix(base))
            .any(|rest| rest.strip_suffix('/').is_some_and(valid_tag))
                || [
                    "https://github.com/google/zerocopy/blob/anneal-v",
                    "https://github.com/google/zerocopy/tree/anneal-v",
                ]
                .iter()
                .filter_map(|base| pfx.strip_prefix(base))
                .any(|rest| rest.strip_suffix("/anneal/").is_some_and(valid_tag))
        }

        fn is_pinned_doc(pfx: &str) -> bool {
            pfx.strip_prefix("https://github.com/google/anneal/blob/anneal-v")
                .and_then(|r| r.strip_suffix('/'))
                .is_some_and(valid_tag)
                || pfx
                    .strip_prefix("https://github.com/google/zerocopy/blob/anneal-v")
                    .and_then(|r| r.strip_suffix("/anneal/"))
                    .is_some_and(valid_tag)
        }

        fn has_unbundled_anneal_path(line: &str) -> bool {
            ["anneal/docs/", "anneal/trusted/", "anneal/ci/", "anneal/theory/"].iter().any(|&n| {
                find_positions(line, n).any(|p| {
                    !line[..p].ends_with("share/") && !is_pinned_zc_anneal(token_prefix(line, p))
                })
            })
        }

        fn has_unpinned_anneal_repo_url(line: &str) -> bool {
            ["https://github.com/google/anneal/blob/", "https://github.com/google/anneal/tree/"]
                .iter()
                .any(|&base| {
                    find_positions(line, base).any(|p| {
                        let rest = &line[p + base.len()..];
                        let end = rest.bytes().position(is_tag_delim).unwrap_or(rest.len());
                        let mut seg = &rest[..end];
                        if !seg.contains('<') {
                            seg = seg.trim_end_matches('>');
                        }
                        !seg.is_empty()
                            && !seg.strip_prefix("anneal-v").is_some_and(|t| !t.is_empty())
                    })
                })
        }

        fn count_unpinned_docs(line: &str) -> usize {
            ["docs/alpha.md", "THREAT_MODEL.md"]
                .iter()
                .map(|&n| {
                    find_positions(line, n)
                        .filter(|&p| {
                            !(n == "THREAT_MODEL.md" && line[..p].ends_with("../../"))
                                && !is_pinned_doc(token_prefix(line, p))
                        })
                        .count()
                })
                .sum()
        }

        pub(super) fn line_findings(line: &str, scope2: bool) -> Vec<&'static str> {
            let mut out = Vec::new();
            if has_word(line, "DisclosedGap") {
                out.push("s1:lexicon:DisclosedGap");
            }
            if ["Ring-0", "Ring 0", "Ring-1", "Ring 1"].iter().any(|w| has_word(line, w)) {
                out.push("s1:lexicon:Ring-N");
            }
            if has_shortlink(line) {
                out.push("s1:leak:shortlink");
            }
            if has_go_shortlink(line) {
                out.push("s1:leak:go");
            }
            if has_ascii_ci(line, concat!("conversation", "://")) {
                out.push("s1:leak:conversation_uri");
            }
            if scope2 {
                if has_word(line, "Pass 1") || has_word(line, "Pass 2") {
                    out.push("s2:lexicon:bare-Pass-N");
                }
                if has_unbundled_anneal_path(line) {
                    out.push("s2:path:anneal/{docs,trusted,ci,theory}");
                }
                if has_unpinned_anneal_repo_url(line) {
                    out.push("s2:path:unpinned-repo-url");
                }
                if find_positions(line, "theory/bundle-manifest.json").any(|p| {
                    !line[..p].ends_with("share/anneal/")
                        && !is_pinned_repo_root(token_prefix(line, p))
                }) {
                    out.push("s2:path:theory/bundle-manifest");
                }
                let b = line.as_bytes();
                if find_positions(line, "theory/").any(|p| {
                    (p == 0 || !is_theory_char(b[p - 1]))
                        && !line[..p].ends_with("anneal/")
                        && !is_pinned_repo_root(token_prefix(line, p))
                }) {
                    out.push("s2:path:theory/");
                }
                if line.contains("../../skills") {
                    out.push("s2:path:../../skills");
                }
                if line.contains("../../THREAT_MODEL.md") {
                    out.push("s2:path:../../THREAT_MODEL.md");
                }
                for _ in 0..count_unpinned_docs(line) {
                    out.push("s2:path:unpinned-local-doc");
                }
            }
            out
        }
    }

    #[test]
    fn bundled_skills_public_and_lexicon_hygiene() {
        let mut violations = Vec::new();
        for (_, name, contents) in SKILLS {
            for (idx, line) in contents.lines().enumerate() {
                let labels = skill_hygiene::line_findings(line, true);
                let has_leak = labels.iter().any(|l| l.starts_with("s1:leak:"));
                for label in labels {
                    let detail = if has_leak { "(line redacted)" } else { line.trim() };
                    violations.push(format!("{name}:{}: [{label}] {detail}", idx + 1));
                }
            }
        }
        assert!(
            violations.is_empty(),
            "bundled skill hygiene violations:\n{}",
            violations.join("\n")
        );

        // Synthetic matrix exercising Scope 1, Scope 2, UTF-8 boundaries, and
        // benign carve-outs without embedding literal internal shortlinks.
        let cases: &[(&str, bool, &[&str])] = &[
            ("Run the audit after verification succeeds.", true, &[]),
            ("The UnitTheorem banner names the claim.", true, &[]),
            (concat!("Use cargo/go/bin paths; see ", "go/", "main.go."), true, &[]),
            ("Read `<toolchain_prefix>/share/anneal/trusted/lean/Trusted/M.lean`.", true, &[]),
            (
                "See https://github.com/google/anneal/blob/anneal-v<version>/docs/alpha.md",
                true,
                &[],
            ),
            (
                "See <https://github.com/google/anneal/blob/anneal-v<version>/THREAT_MODEL.md>",
                true,
                &[],
            ),
            (
                "See https://github.com/google/zerocopy/blob/anneal-v0.2.0-alpha.14/anneal/docs/alpha.md",
                true,
                &[],
            ),
            (
                "See https://github.com/google/zerocopy/tree/anneal-v<version>/anneal/trusted/lean/",
                true,
                &[],
            ),
            (
                "See https://github.com/google/anneal/blob/anneal-v<version>/theory/bundle-manifest.json",
                true,
                &[],
            ),
            (
                "See https://github.com/google/anneal/blob/anneal-v<version>/theory/Anneal/PureLift.lean",
                true,
                &[],
            ),
            ("|https://github.com/google/anneal/blob/anneal-v0.2.0/docs/alpha.md|", true, &[]),
            ("<https://github.com/google/anneal/tree/anneal-v0.2.0>", true, &[]),
            (
                "See https://github.com/google/zerocopy/blob/anneal-v<version>/anneal/theory/bundle-manifest.json",
                true,
                &[],
            ),
            (
                "See https://github.com/google/anneal/blob/anneal-v\u{2014}abcd/docs/alpha.md",
                true,
                &[],
            ),
            ("`<toolchain_prefix>/share/anneal/theory/bundle-manifest.json`", true, &[]),
            ("Check each DisclosedGap before shipping.", true, &["s1:lexicon:DisclosedGap"]),
            ("\u{00e9}DisclosedGap", true, &["s1:lexicon:DisclosedGap"]),
            ("The Ring-0 and Ring 1 layers.", true, &["s1:lexicon:Ring-N"]),
            (concat!("File at ", "go/", "example-bug."), true, &["s1:leak:go"]),
            (
                concat!("See ", "b/", "123456 and https://", "cl/", "123456."),
                true,
                &["s1:leak:shortlink"],
            ),
            (concat!("See ", "b/", "\u{0661}\u{0662}\u{0663}\u{0664}."), true, &[]),
            (concat!("Link ", "conversation", "://abc-123"), true, &["s1:leak:conversation_uri"]),
            ("Pass 1 containment applies.", true, &["s2:lexicon:bare-Pass-N"]),
            ("Pass 2 audit runs.", false, &[]),
            (
                "Read anneal/docs/alpha.md on disk.",
                true,
                &["s2:path:anneal/{docs,trusted,ci,theory}", "s2:path:unpinned-local-doc"],
            ),
            ("Run anneal/ci/anneal-lean-run.", true, &["s2:path:anneal/{docs,trusted,ci,theory}"]),
            ("Check anneal/theory/ checkout.", true, &["s2:path:anneal/{docs,trusted,ci,theory}"]),
            ("\u{2014} see docs/alpha.md", true, &["s2:path:unpinned-local-doc"]),
            (
                "\u{2014} see anneal/docs/alpha.md",
                true,
                &["s2:path:anneal/{docs,trusted,ci,theory}", "s2:path:unpinned-local-doc"],
            ),
            ("\u{2014} read local theory/Anneal.lean", true, &["s2:path:theory/"]),
            (
                "Check theory/bundle-manifest.json.",
                true,
                &["s2:path:theory/bundle-manifest", "s2:path:theory/"],
            ),
            ("See theory/Anneal/BitVec.lean.", true, &["s2:path:theory/"]),
            ("And PureLift in theory/.", true, &["s2:path:theory/"]),
            (
                "See ../../THREAT_MODEL.md and ../../skills/x.",
                true,
                &["s2:path:../../skills", "s2:path:../../THREAT_MODEL.md"],
            ),
            ("See ../../docs/alpha.md.", true, &["s2:path:unpinned-local-doc"]),
            (
                "See https://github.com/google/anneal/blob/main/trusted/lean/",
                true,
                &["s2:path:unpinned-repo-url"],
            ),
            (
                "See https://github.com/google/anneal/tree/main",
                true,
                &["s2:path:unpinned-repo-url"],
            ),
            ("<https://github.com/google/anneal/tree/main>", true, &["s2:path:unpinned-repo-url"]),
            (
                "<https://github.com/google/anneal/tree/anneal-v>",
                true,
                &["s2:path:unpinned-repo-url"],
            ),
            (
                "|https://github.com/google/anneal/tree/anneal-v0.2.0|https://github.com/google/anneal/blob/main/trusted/lean/|",
                true,
                &["s2:path:unpinned-repo-url"],
            ),
            (
                "See docs/alpha.md and https://github.com/google/anneal/blob/main/docs/alpha.md",
                true,
                &[
                    "s2:path:unpinned-repo-url",
                    "s2:path:unpinned-local-doc",
                    "s2:path:unpinned-local-doc",
                ],
            ),
            (
                "See https://github.com/google/zerocopy/blob/main/anneal/docs/alpha.md",
                true,
                &["s2:path:anneal/{docs,trusted,ci,theory}", "s2:path:unpinned-local-doc"],
            ),
            (
                "Copy share/anneal/trusted/lean/ not anneal/trusted/lean/.",
                true,
                &["s2:path:anneal/{docs,trusted,ci,theory}"],
            ),
            ("See ../../THREAT_MODEL.md.", false, &[]),
        ];
        for &(line, scope2, expected) in cases {
            assert_eq!(
                skill_hygiene::line_findings(line, scope2),
                expected,
                "line={line:?} scope2={scope2}"
            );
        }
    }

    #[test]
    fn verify_batch_and_timing_sidecar_cli_parsing() {
        #[cfg(feature = "setup")]
        let base_tools: &[&str] = &[];
        #[cfg(not(feature = "setup"))]
        let base_tools: &[&str] = &["--capture", "cap", "--sysroot", "sys", "--lean", "lean"];

        let with_tools = |extra: &[&str]| -> Vec<OsString> {
            let mut argv = vec!["cargo-anneal", "anneal", "verify"];
            argv.extend_from_slice(base_tools);
            argv.extend_from_slice(extra);
            args(&argv)
        };

        assert!(matches!(
            run_without_install(with_tools(&["--batch", "batch.json", "--batch-jobs", "2"])),
            Ok(Action::Verify { .. })
        ));
        assert!(matches!(
            run_without_install(with_tools(&[
                "--request",
                "request.json",
                "--timing-sidecar-out",
                "timing.json"
            ])),
            Ok(Action::Verify { .. })
        ));
        for bad in [
            &["--batch", "batch.json", "--batch-jobs", "0"][..],
            &["--batch", "batch.json", "--request", "request.json"][..],
            &["--batch", "batch.json", "--receipt-out", "r.json"][..],
            &["--batch", "batch.json", "--timing-sidecar-out", "t.json"][..],
            &["--batch", "batch.json", "--fast-check"][..],
            &["--batch", "batch.json", "rustc", "src/lib.rs", "--crate-name", "demo"][..],
            &["--request", "request.json", "--batch-jobs", "2"][..],
            &["--request", "request.json", "--timing-sidecar-out", "t.json", "--fast-check"][..],
        ] {
            assert!(
                matches!(run_without_install(with_tools(bad)), Err(Failure::Arguments(_))),
                "must reject {bad:?}"
            );
        }
    }

    #[test]
    fn bare_verify_and_subcommand_validation_errors_show_subcommand_usage() {
        let err = match run_without_install(args(&["cargo-anneal", "anneal", "verify"])) {
            Err(Failure::Arguments(err)) => err.to_string(),
            Ok(_) => panic!("bare `cargo anneal verify` must fail"),
            Err(other) => panic!("expected argument error, got {other:?}"),
        };
        assert!(
            err.contains("Usage: cargo anneal verify"),
            "bare `verify` must print `Usage: cargo anneal verify ...`, got:\n{err}"
        );
        assert!(
            !err.contains("Usage: cargo anneal [OPTIONS] [COMMAND]"),
            "bare `verify` must not print root usage:\n{err}"
        );

        let shard_err = match run_without_install(args(&["cargo-anneal", "anneal", "shard-plan"])) {
            Err(Failure::Arguments(err)) => err.to_string(),
            Ok(_) => panic!("bare `cargo anneal shard-plan` must fail"),
            Err(other) => panic!("expected argument error, got {other:?}"),
        };
        assert!(
            shard_err.contains("Usage: cargo anneal shard-plan"),
            "bare `shard-plan` must print `Usage: cargo anneal shard-plan ...`, got:\n{shard_err}"
        );
    }
}
