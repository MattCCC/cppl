#!/bin/sh
# Local opt-in formal CI gates, dispatched by run-preset.sh.
set -eu

mode=${CPPL_FORMAL_MODE:-formal}
jobs=${CPPL_FORMAL_JOBS:-4}
shards=${CPPL_COQ_STRESS_SHARDS:-8}
case "$mode" in formal|formal-full) ;; *) echo 'invalid formal mode' >&2; exit 2 ;; esac
case "$jobs" in ''|0*|*[!0-9]*) echo 'jobs must be a positive integer' >&2; exit 2 ;; esac
case "$shards" in ''|0*|*[!0-9]*) echo 'stress shards must be 1..64' >&2; exit 2 ;; esac
[ "$shards" -le 64 ] || { echo 'stress shards must be 1..64' >&2; exit 2; }

# Fail before configuring if a toolchain dependency is unavailable. Coq's
# version is printed for reproducibility; the audited build decides validity.
coqc --version
ocamlopt -version
ocamlfind query zarith

# CTest counts the parallel cases of one test as slots. A small JOBS value
# must not launch more cases than the caller requested; four is the normal
# CI policy for scripts that fan out.
test_jobs=$jobs
if [ "$test_jobs" -gt 4 ]; then test_jobs=4; fi
cmake --preset ci-formal -DCPPL_COQ_STRESS_SHARDS="$shards" -DCPPL_TEST_JOBS="$test_jobs"
if [ "$mode" = formal-full ]; then
    cmake --build --preset ci-formal --parallel "$jobs"
else
    cmake --build --preset ci-formal --target coq-replay-tests --parallel "$jobs"
fi
ctest --preset ci-formal --parallel "$jobs" --no-tests=error

if [ "$mode" = formal-full ]; then
    bash tools/formal/replay-suite.sh build/ci/formal build/ci/formal-capture "$jobs"
    # The mutation harness has its own disposable build. Use the same LLVM
    # compiler as the formal preset rather than the container's default GCC.
    CXX="${LLVM_ROOT:?LLVM_ROOT is required}/bin/clang++" \
        bash scripts/test-mutations.sh --coq-replay --jobs "$jobs"
fi
printf '%s\n' "Formal CI passed ($mode, $shards stress shards)."
