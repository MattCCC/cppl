# docker/ci/Dockerfile
#
# Linux CI environment for C++L.
#
# One image serves both Linux compilers. GCC and Clang differ only in which
# compiler the preset selects, and the GitHub runner likewise installs LLVM on
# top of the image's GCC. Building one image keeps them from drifting apart and
# halves the local build time.
#
#   docker build -f docker/ci/Dockerfile -t cppl-ci-linux .
#
# The image holds no build policy. It installs a toolchain and nothing else;
# what gets compiled is decided by CMakePresets.json, which is mounted in at
# run time. See tools/ci/linux.sh.

# BuildKit evaluates only the selected target's dependencies. A versioned
# upstream binary image supplies the already compiled Rocq/OCaml switch.
ARG CPPL_FORMAL=0
ARG TARGETARCH
ARG CPPL_ROCQ_IMAGE=docker.io/rocq/rocq-prover:9.3.0-ocaml-4.14.2-flambda
FROM ${CPPL_ROCQ_IMAGE} AS rocq-export
# Refuse a foreign-architecture binary source even if BuildKit pulled it
# with only a warning. This stage is used by the AMD64 model only.
ARG TARGETARCH
RUN actual=$(dpkg --print-architecture) \
    && if [ "$actual" != "$TARGETARCH" ]; then \
        echo "Rocq binary image architecture $actual does not match $TARGETARCH" >&2; \
        exit 1; \
    fi
COPY tools/formal/rocq-versions.sh tools/formal/export-rocq-toolchain.sh /tmp/cppl-rocq-install/
RUN sh /tmp/cppl-rocq-install/export-rocq-toolchain.sh /tmp/cppl-rocq-export

FROM docker.io/library/ubuntu:24.04 AS ci-base

ENV DEBIAN_FRONTEND=noninteractive

RUN apt-get update \
    && apt-get install --no-install-recommends --yes \
        ca-certificates \
        cmake \
        g++ \
        gcc \
        git \
        gnupg \
        lsb-release \
        make \
        ninja-build \
        software-properties-common \
        wget \
        zlib1g-dev \
    && rm -rf /var/lib/apt/lists/*

# Normal builds do not download Rocq. Proof-only builds use the common
# Ubuntu tools plus the binary switch; full formal CI adds LLVM below.
FROM ci-base AS ci-0
FROM ci-base AS rocq-model-amd64
COPY --from=rocq-export /tmp/cppl-rocq-export/ /
ENV PATH="/opt/cppl-rocq/bin:${PATH}"
COPY tools/formal/rocq-versions.sh tools/formal/check-rocq-toolchain.sh /tmp/cppl-rocq-install/
RUN apt-get update \
    && apt-get install --no-install-recommends --yes libgmp-dev \
    && rm -rf /var/lib/apt/lists/* \
    && sh /tmp/cppl-rocq-install/check-rocq-toolchain.sh
WORKDIR /workspace

# The upstream pinned image currently supplies AMD64 only. Compile the exact
# same version pins once on native ARM64; Docker retains this layer across
# proof edits and both proof-only and full formal builds. Never copy x86 code
# into an ARM image. The source installer runs the same extraction smoke.
FROM ci-base AS rocq-model-arm64
ARG TARGETARCH
ARG CPPL_ROCQ_INSTALL_JOBS=8
COPY tools/formal/rocq-versions.sh tools/formal/install-rocq.sh tools/formal/check-rocq-toolchain.sh /tmp/cppl-rocq-install/
RUN test "$(dpkg --print-architecture)" = "$TARGETARCH" \
    && apt-get update \
    && apt-get install --no-install-recommends --yes opam m4 pkg-config libgmp-dev patch unzip \
    && rm -rf /var/lib/apt/lists/* \
    && OPAMROOTISOK=1 CPPL_ROCQ_ISOLATED=1 CPPL_ROCQ_INSTALL_JOBS="$CPPL_ROCQ_INSTALL_JOBS" \
        sh /tmp/cppl-rocq-install/install-rocq.sh /opt/cppl-rocq \
    && OPAMROOTISOK=1 OPAMROOT=/opt/cppl-rocq opam clean --yes \
    && chmod a+rx /opt/cppl-rocq \
    && chmod -R a+rX /opt/cppl-rocq/cppl-rocq
ENV PATH="/opt/cppl-rocq/cppl-rocq/bin:${PATH}"
WORKDIR /workspace

# BuildKit selects one branch using the actual target architecture. The
# other branch is not built or downloaded. All native tools share the base.
FROM rocq-model-${TARGETARCH} AS rocq-model
FROM rocq-model AS ci-1
FROM ci-${CPPL_FORMAL} AS toolchain

# The GitHub runner is ubuntu-24.04, the platform a release claims (docs/STATUS.md,
# "V1 closure: delivery"), which installs LLVM from apt.llvm.org.
# The major version is pinned so that a local run does not silently test a
# different compiler than CI; it is the same value as LibClang_PREFERRED_MAJOR
# in cmake/FindLibClang.cmake.
ARG LLVM_MAJOR=22

# apt.llvm.org, exactly as .github/workflows/ci.yml installs it.
RUN wget -q https://apt.llvm.org/llvm.sh \
    && chmod +x llvm.sh \
    && ./llvm.sh "${LLVM_MAJOR}" \
    && apt-get install --no-install-recommends --yes \
        "clang-format-${LLVM_MAJOR}" \
        "clang-tidy-${LLVM_MAJOR}" \
        "clang-tools-${LLVM_MAJOR}" \
        "libclang-${LLVM_MAJOR}-dev" \
        "libc++-${LLVM_MAJOR}-dev" \
        "libc++abi-${LLVM_MAJOR}-dev" \
        "llvm-${LLVM_MAJOR}-dev" \
    && rm -rf /var/lib/apt/lists/* llvm.sh

# Read by the ci-linux-* presets. The environment supplies the path; no preset
# and no CMake file contains it. Derived from the ARG so the version is stated
# once.
ENV LLVM_ROOT=/usr/lib/llvm-${LLVM_MAJOR}

WORKDIR /workspace

# These are the hosts and headers exercised by the interoperability tests.
# Keep them out of the compiler, quality and formal images.
FROM toolchain AS interop
RUN apt-get update \
    && apt-get install --no-install-recommends --yes \
        "lld-${LLVM_MAJOR}" libobjc4 openjdk-21-jdk-headless nodejs libnode-dev \
    && rm -rf /var/lib/apt/lists/*

FROM toolchain AS ci
