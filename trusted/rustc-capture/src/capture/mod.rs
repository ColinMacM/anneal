// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Compiler observation, complete inventory, and exact input reads. The host
//! authenticates the compiler/sysroot distribution and stages declared inputs;
//! these checks do not defend against a compromised execution environment.

mod driver;
mod lowering;
mod scope;

#[cfg(test)]
mod tests;

pub(crate) use driver::{CaptureArtifacts, FeaturePolicy, check_allowed_features, run};
pub(crate) use lowering::{finalize_session_ctfe_audit, verify_session_crate_admission};
pub(crate) use scope::ExclusionIndex;
