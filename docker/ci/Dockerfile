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
ARG CPPL_ROCQ_IMAGE=rocq/rocq-prover:9.3.0-ocaml-4.14.2-flambda
FROM ${CPPL_ROCQ_IMAGE} AS rocq-export
COPY tools/formal/rocq-versions.sh tools/formal/export-rocq-toolchain.sh /tmp/cppl-rocq-install/
RUN sh /tmp/cppl-rocq-install/export-rocq-toolchain.sh /tmp/cppl-rocq-export

FROM ubuntu:24.04 AS ci-base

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
    && rm -rf /var/lib/apt/lists/*

# Normal builds do not download Rocq. Proof-only builds use the common
# Ubuntu tools plus the binary switch; full formal CI adds LLVM below.
FROM ci-base AS ci-0
FROM ci-base AS rocq-model
COPY --from=rocq-export /tmp/cppl-rocq-export/ /
ENV PATH="/opt/cppl-rocq/bin:${PATH}"
COPY tools/formal/rocq-versions.sh tools/formal/check-rocq-toolchain.sh /tmp/cppl-rocq-install/
RUN apt-get update \
    && apt-get install --no-install-recommends --yes libgmp-dev \
    && rm -rf /var/lib/apt/lists/* \
    && sh /tmp/cppl-rocq-install/check-rocq-toolchain.sh
WORKDIR /workspace

FROM rocq-model AS ci-1
FROM ci-${CPPL_FORMAL} AS ci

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
