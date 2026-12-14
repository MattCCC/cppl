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

FROM ubuntu:24.04

# The GitHub runner is ubuntu-24.04, the platform a release claims (docs/STATUS.md,
# "V1 closure: delivery"), which installs LLVM from apt.llvm.org.
# The major version is pinned so that a local run does not silently test a
# different compiler than CI; it is the same value as LibClang_PREFERRED_MAJOR
# in cmake/FindLibClang.cmake.
ARG LLVM_MAJOR=22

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

# The existing image can also serve formal verification without imposing its
# extra toolchain on normal Linux CI builds. Install pinned Rocq, not Ubuntu Coq.
ARG CPPL_FORMAL=0
COPY tools/formal/rocq-versions.sh tools/formal/install-rocq.sh /tmp/cppl-rocq-install/
RUN case "${CPPL_FORMAL}" in \
      0) ;; \
      1) apt-get update \
         && apt-get install --no-install-recommends --yes \
            opam m4 pkg-config libgmp-dev patch unzip \
         && rm -rf /var/lib/apt/lists/* \
         && OPAMROOTISOK=1 CPPL_ROCQ_ISOLATED=1 sh /tmp/cppl-rocq-install/install-rocq.sh /opt/cppl-rocq \
         && OPAMROOTISOK=1 OPAMROOT=/opt/cppl-rocq opam clean --yes \
         && chmod a+rx /opt/cppl-rocq \
         && chmod -R a+rX /opt/cppl-rocq/cppl-rocq ;; \
      *) exit 2 ;; \
    esac
ENV PATH="/opt/cppl-rocq/cppl-rocq/bin:${PATH}"

# Read by the ci-linux-* presets. The environment supplies the path; no preset
# and no CMake file contains it. Derived from the ARG so the version is stated
# once.
ENV LLVM_ROOT=/usr/lib/llvm-${LLVM_MAJOR}

WORKDIR /workspace
