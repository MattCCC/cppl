#!/usr/bin/env bash
# RFC 0032: CLI-003, CLI-008, CLI-010
#
# An Objective-C++ unit compiled under ARC is the code plain Clang makes of it
# without its C++L. ARC's retains, releases, weak stores and autorelease pools
# around the checked code, in methods, properties and a block, are native
# compilation's, at -O0 and at -O2, in every supported standard, and the
# verified functions' contracts are proven. Off Apple platforms Clang compiles
# for ARC with the GNUstep runtime's ABI, installed or not: nothing here is
# linked or run; e2e/objective_cpp_foundation_macos.sh runs ARC programs on
# macOS.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/objective_cpp/arc"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/equivalence.sh
source "$(dirname "$0")/../support/equivalence.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-cpp-arc.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

arc=(-fobjc-arc -fblocks)
if [ "$(uname -s)" != Darwin ]; then
    arc=(-fobjc-runtime=gnustep-2.0 "${arc[@]}")
fi

for standard in c++17 c++20 c++23 c++26; do
    out="$run/$standard"
    mkdir -p "$out/cppl" "$out/native"
    cp "$FIXTURES/arc.mm" "$out/cppl/arc.mm"
    cp "$FIXTURES/arc.reference.mm" "$out/native/arc.mm"
    flags=("-std=$standard" "${arc[@]}")

    (cd "$out/cppl" && "$CPPL" "${flags[@]}" -c arc.mm -o arc.o --cppl-trust-report > report)
    if ! grep -Eq '^Function contracts proven: +2$' "$out/cppl/report" ||
        ! grep -Eq '^Unresolved obligations: +0$' "$out/cppl/report"; then
        cat "$out/cppl/report" >&2
        fail "$standard: the contracts of arc.mm were not proven"
    fi
    for level in -O0 -O2; do
        (cd "$out/cppl" && assembly "code$level" "$CPPL" "${flags[@]}" "$level" arc.mm)
        (cd "$out/native" && assembly "code$level" "$CLANG" "${flags[@]}" "$level" arc.mm)
        same_code "arc.mm under ARC in $standard at $level" "$out/cppl/code$level" "$out/native/code$level"
    done
    # The comparison is of ARC's code: retains, releases and weak stores.
    grep -Eq 'objc_(retain|release|storeStrong|storeWeak)' "$out/cppl/code-O0" ||
        fail "$standard: arc.mm was not compiled under ARC"

    # The fixture has no SDK includes. Compare Clang's ARC lowering for
    # the deployment targets of the Swift bridge, including the simulator.
    # Only the Apple execution tests exercise the SDK and runtime.
    for target in arm64-apple-macos12.0 x86_64-apple-macos12.0 \
        arm64-apple-ios15.0-simulator x86_64-apple-ios15.0-simulator; do
        # Also check the SDK-independent declaration Swift imports, under
        # the same deployment target as the bridge.
        "$CPPL" "--cppl-emit-erased-header=$out/$target.h" "$FIXTURES/../swift/scale.h" \
            "-std=$standard" -target "$target"
        "$CLANG" -x objective-c -target "$target" -fsyntax-only "$out/$target.h"
        grep -Fq 'int swift_scale(int value)' "$out/$target.h" || fail "$target lost the Swift declaration"
        flags=("-std=$standard" "-target" "$target" -nostdinc++ -fobjc-arc -fblocks)
        for level in -O0 -O2; do
            (cd "$out/cppl" && assembly "$target$level" "$CPPL" "${flags[@]}" "$level" arc.mm)
            (cd "$out/native" && assembly "$target$level" "$CLANG" "${flags[@]}" "$level" arc.mm)
            same_code "arc.mm for $target in $standard at $level" "$out/cppl/$target$level" "$out/native/$target$level"
        done
    done
done

echo "Objective-C++ under ARC: native code, with the verified functions proven"
