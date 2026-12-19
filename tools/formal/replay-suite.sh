#!/usr/bin/env bash
# Run the ordinary test suite under an opt-in observation build. Do not select
# only proof_evidence fixtures: compiler CLI, editor and direct automation
# tests all exercise the same verification entry point.
set -euo pipefail
umask 077
[[ $# == 2 || $# == 3 ]] || { echo 'usage: replay-suite.sh <build-dir> <new-capture-dir> [jobs]' >&2; exit 2; }
build=$(cd "$1" && pwd -P)
capture=$2 jobs=${3:-1}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || exit 2
[[ ! -e $capture && ! -L $capture ]] || { echo 'capture directory must not exist' >&2; exit 2; }
mkdir "$capture"; capture=$(cd "$capture" && pwd -P)
mkdir "$capture/records"
root=$(cd "$(dirname "$0")/../.." && pwd -P)
# A dedicated replay build must contain the test instrumentation. A normal
# build silently producing zero observations is an error at the final gate.
grep -q '^CPPL_BUILD_COQ_REPLAY:BOOL=ON$' "$build/CMakeCache.txt" || { echo 'enable CPPL_BUILD_COQ_REPLAY first' >&2; exit 2; }
export CPPL_REPLAY_CAPTURE_DIR="$capture/records"
# Do not run capture smoke inside its own observation directory, or repeat
# the opt-in formal differential suite here; the latter has its own gate.
ctest --test-dir "$build" --parallel "$jobs" --no-tests=error --output-on-failure \
    -E '^formal_coq_' | tee "$capture/ctest.log"
unset CPPL_REPLAY_CAPTURE_DIR
"$root/tools/formal/check-capture.sh" "$capture/records" "$build/bin/cppl-coq-replay" "$build/bin/cppl-coq-checker" "$jobs" | tee "$capture/result"
