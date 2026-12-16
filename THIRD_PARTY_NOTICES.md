<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Third-Party Notices

This repository contains third-party software components and static assets
under their original open source licenses, as well as lockfiles referencing
unvendored build and toolchain dependencies fetched at build time.

## Vendored In-Tree Components

### `vendor/lean-miri/` (`lean-miri`)

- **Upstream repository:** `https://github.com/proofs-rs/lean-miri.git`
- **Pinned upstream commit:** `dfb4ee6dc73190eb2e9f228e69327d1da77af9bd`
- **Original author / contributors:** Yuichi Nishiwaki and the `lean-miri`
  contributors
- **License:** Dual-licensed under Apache License, Version 2.0
  ([`vendor/lean-miri/LICENSE-APACHE`](vendor/lean-miri/LICENSE-APACHE)) or MIT
  License ([`vendor/lean-miri/LICENSE-MIT`](vendor/lean-miri/LICENSE-MIT)), at
  your option
- **Modifications and pin integrity:** 0 local patches (verbatim upstream
  snapshot; `patched_files` is empty) are recorded alongside SHA-256 digests in
  [`vendor/lean-miri/UPSTREAM_PIN.json`](vendor/lean-miri/UPSTREAM_PIN.json).
  `anneal-audit` cryptographically verifies the contents of `vendor/lean-miri/`
  against `UPSTREAM_PIN.json`, so upstream license files and source layout
  inside `vendor/lean-miri/` are preserved verbatim.
- **Provenance lock:**
  [`vendor/lean-miri/upstream/source-lock.json`](vendor/lean-miri/upstream/source-lock.json)
  (documented in
  [`docs/trust/lean-miri-provenance.md`](docs/trust/lean-miri-provenance.md))
  records metadata and hashes for upstream reference revisions of
  `https://github.com/rust-lang/miri`
  (`7fa591d7d4dd9af8154becbc8332f8096f8323b1`),
  `https://github.com/rust-lang/rust`
  (`8144389c895da997dbdecaa635e41d6a50be6ffd`),
  `https://github.com/rust-lang/rustc_apfloat` (`0.2.3+llvm-462a31f5a5ab`,
  `eeaacad81247af65d4043cb3e32d023a652d7951`), and
  `https://github.com/RustCrypto/block-ciphers` `aes` (`0.9.3`,
  `c1534361e7549e29a16c3505f45a04c92d26b62a`). Those upstream Rust/Miri/crate
  source trees are **not** vendored into this repository; only the provenance
  lockfiles and Lean 4 formalization under `vendor/lean-miri/` are included.

### `vendor/minirust/` (`minirust`)

- **Upstream repository:** `https://github.com/minirust/minirust`
- **Pinned upstream commit:** `d821c6e3a3d358fa8a556774dc12b4aa5d0d65ed`
  (`2026-07-27`)
- **Original author / contributors:** Ralf Jung and the MiniRust contributors
- **License:** Dual-licensed under Apache License, Version 2.0
  ([`vendor/minirust/LICENSE-APACHE`](vendor/minirust/LICENSE-APACHE)) or MIT
  License ([`vendor/minirust/LICENSE-MIT`](vendor/minirust/LICENSE-MIT)), at
  your option
- **Integrity verification:** Exact file manifest and SHA-256 digests are
  recorded in
  [`vendor/minirust/UPSTREAM_PIN.json`](vendor/minirust/UPSTREAM_PIN.json)
  and enforced in CI by [`ci/check_minirust_pin.py`](ci/check_minirust_pin.py).

## Bundled Third-Party Static Assets

### `site/static/fonts/baskervville/` (`Baskervville`)

- **Upstream repository:** `https://github.com/anrt-type/ANRT-Baskervville`
- **Copyright / authors:** Copyright 2018 The Baskervville Project Authors
  (ANRT)
- **License:** SIL Open Font License, Version 1.1
  ([`site/static/fonts/baskervville/OFL.txt`](site/static/fonts/baskervville/OFL.txt))
- **Bundled files:** `Baskervville.ttf`, `Baskervville-Italic.ttf`, and
  verbatim `OFL.txt` distributed alongside the font binaries per OFL 1.1
  condition 2.

## Unvendored Package & Toolchain Dependencies

Build, verification, and toolchain dependencies are resolved and fetched when
building and are not committed to this repository. Authoritative pins live in:

- `Cargo.toml` and `Cargo.lock` (Rust crate dependencies)
- `flake.nix` and `flake.lock` (Nixpkgs and sandbox tooling)
- `ci/pins/rust-toolchains.toml` (Rust stable and nightly toolchain pins)
- `trusted/lean/lean-toolchain` and `trusted/lean/foundation-lock.json`
  (Lean 4 host distributions and `Init.*` foundation)
- `.github/actions/install-zola/action.yml` (pinned Zola static site
  generator)
