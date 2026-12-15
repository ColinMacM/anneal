# syntax=docker/dockerfile:1
# Orthogonal zstd-OCI environment: `anneal-verify` (x86_64)
# Provides:
#   - Trimmed Lean v4.35.0 (per-file foundation-lock.json verified, /nix stripped)
#   - Capture nightly (nightly-2026-05-31, rustc-dev, miri, rust-src, llvm-tools,
#     symlink-deduped libLLVM/librustc_driver, /opt/anneal-nix/{runtime-libs,build-rustc})
#   - Explicit stable Rust 1.100.0 at /opt/anneal-rust-stable/bin with
#     RUSTUP_HOME=/opt/anneal-rust-stable-rustup
#   - cargo-nextest 0.9.152, patchelf, jq, bwrap, zstd, python3 (PyYAML)
# Strictly omits: dogfood trees, rustfmt nightly, and baked Cargo vendor trees.

ARG UBUNTU_24_04_DIGEST=sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391

FROM ubuntu:24.04@${UBUNTU_24_04_DIGEST} AS lean-extract

ARG DEBIAN_FRONTEND=noninteractive

RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl python3 tar zstd \
    && rm -rf /var/lib/apt/lists/*

COPY trusted/lean/lean-toolchain /tmp/lean-toolchain
COPY trusted/lean/foundation-lock.json /tmp/foundation-lock.json

RUN <<'EOF'
set -eux
LEAN_SPEC="$(tr -d '[:space:]' < /tmp/lean-toolchain)"
LEAN_VER="${LEAN_SPEC##*:}"
test "${LEAN_VER}" = "v4.35.0"
mkdir -p /opt/anneal-lean
curl -fsSL "https://github.com/leanprover/lean4/releases/download/${LEAN_VER}/lean-${LEAN_VER#v}-linux.tar.zst" \
  -o /tmp/lean.tar.zst
tar --zstd -xf /tmp/lean.tar.zst -C /opt/anneal-lean --strip-components=1
/opt/anneal-lean/bin/lean --version | grep -F "4.35.0"
python3 -I -B - <<'PY'
import hashlib, json, pathlib, subprocess
lock = json.loads(pathlib.Path("/tmp/foundation-lock.json").read_text(encoding="utf-8"))
root = pathlib.Path("/opt/anneal-lean")
ver_line = subprocess.check_output([str(root / "bin/lean"), "--version"], text=True).strip()
dists = lock.get("distributions", {})
assert ver_line in dists, f"lean version not in foundation-lock.json distributions: {ver_line!r}"
lean_sha = hashlib.sha256((root / "bin/lean").read_bytes()).hexdigest()
assert lean_sha == dists[ver_line], f"bin/lean SHA-256 mismatch: {lean_sha} != {dists[ver_line]}"
modules = lock.get("modules", {})
assert modules, "foundation-lock.json must declare non-empty modules"
for mod, info in modules.items():
    rel = mod.replace(".", "/")
    for ext, expected in info.get("parts", {}).items():
        p = root / "lib/lean" / f"{rel}.{ext}"
        assert p.is_file(), f"missing foundation-lock part: {p}"
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == expected, f"SHA-256 mismatch for {p}: {actual} != {expected}"
    if "sourceSha256" in info:
        src_p = root / "src/lean" / f"{rel}.lean"
        assert src_p.is_file(), f"missing foundation-lock source: {src_p}"
        actual = hashlib.sha256(src_p.read_bytes()).hexdigest()
        assert actual == info["sourceSha256"], f"SHA-256 mismatch for {src_p}"
PY
rm -rf /opt/anneal-lean/share/doc /tmp/lean.tar.zst /tmp/lean-toolchain /tmp/foundation-lock.json /nix
chmod -R a+rX /opt/anneal-lean
EOF

FROM ubuntu:24.04@${UBUNTU_24_04_DIGEST}

ARG DEBIAN_FRONTEND=noninteractive
ARG RUSTUP_VERSION=1.28.2
ARG RUSTUP_INIT_SHA256=20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c
ARG CAPTURE_NIGHTLY=nightly-2026-05-31
ARG CAPTURE_RUSTC_COMMIT=f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1
ARG NEXTEST_VERSION=0.9.152
ARG NEXTEST_SHA256=d039b43c3e0958441b6ad0a39c8884d018b3d2e8fb9928f209074b1100b5e17a

ENV RUSTUP_HOME=/opt/rustup \
    CARGO_HOME=/opt/cargo \
    ANNEAL_RUST_STABLE_BIN=/opt/anneal-rust-stable/bin \
    ANNEAL_RUST_STABLE_RUSTUP_HOME=/opt/anneal-rust-stable-rustup \
    LANG=C.UTF-8 \
    LC_ALL=C.UTF-8 \
    PATH="/opt/anneal-lean/bin:/opt/cargo/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

RUN apt-get update && apt-get install -y --no-install-recommends \
      bubblewrap \
      build-essential \
      ca-certificates \
      curl \
      git \
      jq \
      libssl-dev \
      patchelf \
      pkg-config \
      python3 \
      python3-yaml \
      tar \
      xz-utils \
      zlib1g \
      zlib1g-dev \
      zstd \
    && ln -sf "$(basename "$(readlink -f /usr/bin/cc)")" /usr/bin/cc \
    && rm -rf /var/lib/apt/lists/*

COPY --from=lean-extract /opt/anneal-lean /opt/anneal-lean
COPY ci/pins/rust-stable.toml /tmp/rust-stable.toml

# 1) Install SHA-256-verified rustup & capture nightly (rustc-dev, miri, rust-src, llvm-tools),
#    verify commit hash, symlink-dedup libLLVM/librustc_driver, and populate /opt/anneal-nix/.
# 2) Install explicit stable 1.100.0 into isolated /opt/anneal-rust-stable/bin with
#    RUSTUP_HOME=/opt/anneal-rust-stable-rustup so audit-pass1/pass2 avoid nightly shadowing.
# 3) Install SHA-256-verified cargo-nextest 0.9.152.
RUN set -eux; \
    RUST_STABLE="$(python3 -I -B -c 'import tomllib; print(tomllib.load(open("/tmp/rust-stable.toml", "rb"))["stable"])')"; \
    curl -fsSL "https://static.rust-lang.org/rustup/archive/${RUSTUP_VERSION}/x86_64-unknown-linux-gnu/rustup-init" \
      -o /tmp/rustup-init; \
    printf '%s  %s\n' "${RUSTUP_INIT_SHA256}" /tmp/rustup-init | sha256sum -c -; \
    chmod 0755 /tmp/rustup-init; \
    /tmp/rustup-init -y --no-modify-path --profile minimal --default-toolchain "${CAPTURE_NIGHTLY}"; \
    rustup component add --toolchain "${CAPTURE_NIGHTLY}" rustc-dev miri rust-src llvm-tools; \
    rustc --version --verbose | grep -F "commit-hash: ${CAPTURE_RUSTC_COMMIT}"; \
    NIGHTLY_ROOT="$(rustc --print sysroot)"; \
    HOST_LIB="${NIGHTLY_ROOT}/lib"; \
    TARGET_LIB="${NIGHTLY_ROOT}/lib/rustlib/x86_64-unknown-linux-gnu/lib"; \
    for lib in "${TARGET_LIB}"/libLLVM*.so* "${TARGET_LIB}"/librustc_driver*.so*; do \
      [ -e "${lib}" ] || continue; \
      base="$(basename "${lib}")"; \
      if [ -f "${HOST_LIB}/${base}" ] && cmp -s "${lib}" "${HOST_LIB}/${base}"; then \
        ln -sf "../../../${base}" "${lib}"; \
      fi; \
    done; \
    mkdir -p /opt/anneal-nix/runtime-libs; \
    ln -sfn "${NIGHTLY_ROOT}" /opt/anneal-nix/build-rustc; \
    for rt in /lib/x86_64-linux-gnu/libz.so.1 /usr/lib/x86_64-linux-gnu/libstdc++.so.6 /lib/x86_64-linux-gnu/libgcc_s.so.1; do \
      if [ -e "${rt}" ]; then cp -L "${rt}" /opt/anneal-nix/runtime-libs/; fi; \
    done; \
    test -f /opt/anneal-nix/runtime-libs/libz.so.1; \
    RUSTUP_HOME=/opt/anneal-rust-stable-rustup CARGO_HOME=/opt/anneal-rust-stable \
      /tmp/rustup-init -y --no-modify-path --profile minimal --default-toolchain "${RUST_STABLE}"; \
    RUSTUP_HOME=/opt/anneal-rust-stable-rustup /opt/anneal-rust-stable/bin/rustc --version | grep -F "${RUST_STABLE}"; \
    curl -fsSL "https://github.com/nextest-rs/nextest/releases/download/cargo-nextest-${NEXTEST_VERSION}/cargo-nextest-${NEXTEST_VERSION}-x86_64-unknown-linux-gnu.tar.gz" \
      -o /tmp/nextest.tar.gz; \
    printf '%s  %s\n' "${NEXTEST_SHA256}" /tmp/nextest.tar.gz | sha256sum -c -; \
    tar -xzf /tmp/nextest.tar.gz -C /usr/local/bin cargo-nextest; \
    chmod 0755 /usr/local/bin/cargo-nextest; \
    chmod -R a+rX /opt/anneal-lean /opt/rustup /opt/cargo /opt/anneal-rust-stable /opt/anneal-rust-stable-rustup /opt/anneal-nix; \
    rm -rf /tmp/rustup-init /tmp/nextest.tar.gz /tmp/rust-stable.toml \
      /opt/cargo/registry /opt/cargo/git /opt/anneal-rust-stable/registry /opt/anneal-rust-stable/git /nix; \
    jq --version && cargo-nextest --version && patchelf --version && bwrap --version && python3 -I -B -c "import yaml"; \
    test ! -e /nix; \
    test ! -e /opt/anneal-cargo-vendor; \
    test ! -e /opt/zerocopy-dogfood; \
    test ! -e /opt/starnix-ebpf-src

WORKDIR /work
