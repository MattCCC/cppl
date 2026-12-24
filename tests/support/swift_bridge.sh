#!/usr/bin/env bash
# A Swift program calling verified C++L through an Objective-C++ bridge that
# cppl compiles (RFC 0032 CLI-033), on one Apple platform. Sourced, never run:
# e2e/objective_cpp_swift_macos.sh and e2e/objective_cpp_swift_ios_simulator.sh
# set `platform` to macos or ios-simulator, then source this with their
# arguments.
#
# The fixtures are in fixtures/objective_cpp/swift. In every supported
# standard:
#
#   - `cppl --cppl-emit-erased-header` writes the erased form of scale.h, the
#     shared header that declares a verified function with C linkage. Plain
#     Clang reads it as Objective-C, and no C++L word is left in it (CLI-032);
#   - cppl compiles the bridge, bridge.mm, under ARC for the platform, and
#     proves its two contracts at their definitions. The result is the code
#     plain Clang makes of bridge.reference.mm against the erased header, at
#     -O0 and at -O2;
#   - swiftc compiles main.swift with a bridging header that imports the
#     Objective-C interface and the erased header. It links once with cppl's
#     object and once with the native one. Each program prints what the bridge
#     computes, run on this Mac or on an iOS simulator device. Swift is an
#     unchecked caller (CLI-013).
#
# Exit 77 fails ci-macos-llvm and skips the test in portable builds.
# That covers a host other than macOS, no
# SDK or Swift compiler for the platform, an Xcode that has not installed its
# system components, and no simulator device that boots; the build and link are
# still checked when only the device is missing. This test runs in the macOS CI
# job; it is validated there and nowhere else.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/objective_cpp"
WORK="$3"
CLANG="$4"
SWIFT="$FIXTURES/swift"
# shellcheck source=equivalence.sh
source "$(dirname "${BASH_SOURCE[0]}")/equivalence.sh"

fail() {
    echo "$1" >&2
    exit 1
}

skip() {
    echo "SKIPPED: $1" >&2
    exit 77
}

case "$platform" in
    macos)
        sdk_name=macosx
        minimum=macos12.0
        ;;
    ios-simulator)
        sdk_name=iphonesimulator
        minimum=ios15.0-simulator
        ;;
    *) fail "unknown platform '$platform'" ;;
esac

[ "$(uname -s)" = Darwin ] || skip "a Swift program for $platform is built with an Apple SDK, which needs macOS"
command -v xcrun > /dev/null || skip "no xcrun to find the $sdk_name SDK and the Swift compiler with"
sdk=$(xcrun --sdk "$sdk_name" --show-sdk-path 2> /dev/null) || skip "no $sdk_name SDK here"
[ -d "$sdk" ] || skip "the $sdk_name SDK xcrun names, '$sdk', is not here"
swiftc=$(xcrun --sdk "$sdk_name" --find swiftc 2> /dev/null) || skip "no Swift compiler for the $sdk_name SDK"
target="$(uname -m)-apple-$minimum"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-cpp-swift-$platform.XXXXXX")

# proven <report> <count>: <count> function contracts proven, and nothing
# unresolved or trusted.
proven() {
    if ! grep -Eq "^Function contracts proven: +$2$" "$1" || ! grep -Eq '^Unresolved obligations: +0$' "$1" ||
        ! grep -Eq '^Trusted solvers: +0$' "$1" || ! grep -Eq '^Trusted external axioms: +0$' "$1"; then
        cat "$1" >&2
        fail "expected $2 function contracts proven and nothing unresolved or trusted in $1"
    fi
}

standards=(c++17 c++20 c++23 c++26)
expected='15 0 3000 21'

for standard in "${standards[@]}"; do
    out="$run/$standard"
    mkdir -p "$out/cppl" "$out/native" "$out/swift"

    # The shared header, erased for Swift and for plain Clang (CLI-032).
    if ! "$CPPL" "--cppl-emit-erased-header=$out/swift/scale.h" "$SWIFT/scale.h" "-std=$standard" \
        -isysroot "$sdk" -target "$target" > "$out/erase.out" 2> "$out/erase.err"; then
        cat "$out/erase.err" >&2
        fail "$standard: the erased form of scale.h was refused"
    fi
    "$CLANG" -x objective-c -isysroot "$sdk" -target "$target" -E -P "$out/swift/scale.h" -o "$out/scale.read"
    grep -q 'int swift_scale(int value)' "$out/scale.read" ||
        fail "$standard: the erased header does not declare swift_scale"
    if grep -Ewq 'verified|expects|ensures' "$out/scale.read"; then
        fail "$standard: C++L is left in the erased header"
    fi
    cp "$SWIFT/Bridge.h" "$SWIFT/bridging.h" "$out/swift/"
    cp "$out/swift/scale.h" "$out/native/scale.h"
    cp "$SWIFT/bridge.mm" "$out/cppl/bridge.mm"
    cp "$SWIFT/bridge.reference.mm" "$out/native/bridge.mm"

    # cppl reads scale.h as written, finding it on the include path; native
    # compilation finds the erased header beside the reference first.
    flags=("-std=$standard" -isysroot "$sdk" -target "$target" -fobjc-arc -I "$SWIFT")
    (cd "$out/cppl" && "$CPPL" "${flags[@]}" -c bridge.mm -o bridge.o --cppl-trust-report > report)
    proven "$out/cppl/report" 2
    (cd "$out/native" && "$CLANG" "${flags[@]}" -c bridge.mm -o bridge.o)
    for level in -O0 -O2; do
        (cd "$out/cppl" && assembly "code$level" "$CPPL" "${flags[@]}" "$level" bridge.mm)
        (cd "$out/native" && assembly "code$level" "$CLANG" "${flags[@]}" "$level" bridge.mm)
        same_code "bridge.mm for $platform in $standard at $level" "$out/cppl/code$level" "$out/native/code$level"
    done

    for side in cppl native; do
        "$swiftc" -sdk "$sdk" -target "$target" -import-objc-header "$out/swift/bridging.h" "$SWIFT/main.swift" \
            "$out/$side/bridge.o" -lc++ -module-cache-path "$run/module-cache" -o "$out/$side/program"
    done
done

# run_program <program>: runs a program built for this platform where it runs.
case "$platform" in
    macos)
        run_program() {
            "$1"
        }
        ;;
    ios-simulator)
        # Where Xcode has system components left to install, simctl installs them
        # before it answers, and waits for an administrator to allow it.
        xcodebuild -checkFirstLaunchStatus > /dev/null 2>&1 ||
            skip "built and linked for the iOS simulator in ${standards[*]}, but Xcode has system components left to install ('xcodebuild -runFirstLaunch'), without which simctl lists no device"
        # The last iPhone of the newest iOS runtime xcrun lists as available.
        device_line=$(xcrun simctl list devices available |
            awk '/^-- / { ios = ($2 == "iOS"); next } ios && /iPhone/ { line = $0 } END { print line }')
        [ -n "$device_line" ] ||
            skip "built and linked for the iOS simulator in ${standards[*]}, but no iPhone simulator device is available to run on"
        device=$(printf '%s\n' "$device_line" | sed -E 's/.*\(([0-9A-F-]+)\).*/\1/')
        case "$device_line" in
            *"(Booted)"*) ;;
            *) trap 'xcrun simctl shutdown "$device" > /dev/null 2>&1 || true' EXIT ;;
        esac
        xcrun simctl bootstatus "$device" -b > "$run/boot.log" 2>&1 &
        boot=$!
        waited=0
        while kill -0 "$boot" 2> /dev/null; do
            if [ "$waited" -ge 300 ]; then
                kill "$boot" 2> /dev/null || true
                skip "built and linked for the iOS simulator, but device $device did not boot in 300 seconds"
            fi
            sleep 5
            waited=$((waited + 5))
        done
        if ! wait "$boot"; then
            cat "$run/boot.log" >&2
            skip "built and linked for the iOS simulator, but device $device did not boot"
        fi
        run_program() {
            xcrun simctl spawn "$device" "$1"
        }
        ;;
esac

for standard in "${standards[@]}"; do
    for side in cppl native; do
        output=$(run_program "$run/$standard/$side/program")
        [ "$output" = "$expected" ] ||
            fail "$platform, $standard: the Swift program linked with the $side bridge printed '$output', not '$expected'"
    done
done

echo "Swift through an Objective-C++ bridge on $platform: native code, contracts proven, the same results"
