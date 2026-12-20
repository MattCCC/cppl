#!/usr/bin/env bash
# Build the isolated import tools on demand. A read-only checkout can set
# CPPL_MATH_BUILD to a private, writable directory.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
build=${CPPL_MATH_BUILD:-$here/../../tmp/math-native}
mkdir -p "$build"
build=$(realpath -e "$build")
target=cppl-math-import
if [[ ${1:-} == lower ]]; then target=cppl-math-lower; fi
(
    flock 9
    if [[ ! -f $build/CMakeCache.txt ]]; then
        if [[ -z ${CXX:-} ]] && ! command -v c++ >/dev/null; then
            if command -v clang++-22 >/dev/null; then
                export CXX=clang++-22
            elif command -v clang++ >/dev/null && command -v llvm-config >/dev/null; then
                export CXX=clang++
                lib=$(llvm-config --libdir)
                if [[ -e $lib/libc++.so ]]; then
                    export CXXFLAGS="${CXXFLAGS:-} -stdlib=libc++"
                    export LDFLAGS="${LDFLAGS:-} -L$lib -Wl,-rpath,$lib"
                fi
            fi
        fi
        cmake -S "$here/native" -B "$build" -G Ninja -DCMAKE_BUILD_TYPE=Release > "$build/config.log" 2>&1 ||
            { cat "$build/config.log" >&2; exit 1; }
    fi
    cmake --build "$build" --target "$target" --parallel "${CPPL_MATH_BUILD_JOBS:-4}" > "$build/build.log" 2>&1 ||
        { cat "$build/build.log" >&2; exit 1; }
) 9>"$build/build.lock"
if [[ $target == cppl-math-lower ]]; then
    shift
    exec "$build/$target" "$@"
fi
exec "$build/cppl-math-import" "$here" "$@"
