#!/usr/bin/env bash
# Build the isolated import tools on demand. A read-only checkout can set
# CPPL_MATH_BUILD to a private, writable directory.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
build=${CPPL_MATH_BUILD:-$here/../../tmp/math-native}
mkdir -p "$build"
build=$(realpath -e "$build")
(
    flock 9
    if [[ ! -f $build/CMakeCache.txt ]]; then
        cmake -S "$here/native" -B "$build" -G Ninja -DCMAKE_BUILD_TYPE=Release >&2
    fi
    cmake --build "$build" --parallel "${CPPL_MATH_BUILD_JOBS:-4}" >&2
) 9>"$build/build.lock"
exec "$build/cppl-math-import" "$here" "$@"
