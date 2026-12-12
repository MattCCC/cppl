#!/usr/bin/env bash
# RFC 0032: CLI-008, CLI-010, CLI-013, CLI-026
#
# An Objective-C++ program with Foundation, compiled by cppl on macOS with ARC
# and without it. In each mode and every supported standard, the program is the
# code plain Clang makes of foundation.reference.mm at -O0 and at -O2, its
# verified functions' contracts are proven, and it links with Foundation and
# prints what the native program prints.
#
# Anywhere but macOS with its SDK this is skipped (exit 77, SKIP_RETURN_CODE),
# never passed. It runs in the macOS CI job and is validated there only.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/objective_cpp/foundation"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/equivalence.sh
source "$(dirname "$0")/../support/equivalence.sh"

fail() {
    echo "$1" >&2
    exit 1
}

skip() {
    echo "SKIPPED: $1" >&2
    exit 77
}

[ "$(uname -s)" = Darwin ] || skip "Foundation is Apple's, so this runs on macOS only"
command -v xcrun > /dev/null || skip "no xcrun to find the macOS SDK with"
sdk=$(xcrun --sdk macosx --show-sdk-path 2> /dev/null) || skip "no macOS SDK here"
[ -d "$sdk" ] || skip "the macOS SDK xcrun names, '$sdk', is not here"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-cpp-foundation.XXXXXX")
expected='tally 220 100 1 1 1'

for mode in -fobjc-arc -fno-objc-arc; do
    for standard in c++17 c++20 c++23; do
        out="$run/${mode#-f}-$standard"
        mkdir -p "$out/cppl" "$out/native"
        cp "$FIXTURES/foundation.mm" "$out/cppl/foundation.mm"
        cp "$FIXTURES/foundation.reference.mm" "$out/native/foundation.mm"
        flags=("-std=$standard" -isysroot "$sdk" "$mode")

        (cd "$out/cppl" && "$CPPL" "${flags[@]}" -c foundation.mm -o foundation.o --cppl-trust-report > report)
        if ! grep -Eq '^Function contracts proven: +2$' "$out/cppl/report" ||
            ! grep -Eq '^Unresolved obligations: +0$' "$out/cppl/report"; then
            cat "$out/cppl/report" >&2
            fail "$mode, $standard: the contracts of foundation.mm were not proven"
        fi
        (cd "$out/native" && "$CLANG" "${flags[@]}" -c foundation.mm -o foundation.o)
        for level in -O0 -O2; do
            (cd "$out/cppl" && assembly "code$level" "$CPPL" "${flags[@]}" "$level" foundation.mm)
            (cd "$out/native" && assembly "code$level" "$CLANG" "${flags[@]}" "$level" foundation.mm)
            same_code "foundation.mm with $mode in $standard at $level" "$out/cppl/code$level" \
                "$out/native/code$level"
        done
        for side in cppl native; do
            "$CLANG" -isysroot "$sdk" "$out/$side/foundation.o" -framework Foundation -lc++ -o "$out/$side/program"
            output=$("$out/$side/program")
            [ "$output" = "$expected" ] ||
                fail "$mode, $standard: the $side program printed '$output', not '$expected'"
        done
    done
done

echo "Objective-C++ with Foundation on macOS, with ARC and without: native code, the same results"
