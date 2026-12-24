#!/usr/bin/env bash
# SPEC: ARITH-014
#
# `-isysroot` names an SDK, and headers are only the first thing Clang takes
# from one. For Apple's systems its driver reads there the version of the SDK a
# program says it was built with and, where no option names them, the system the
# program runs on, the version of that and whether it is a simulator. cppl
# compiles a unit holding C++L from its preprocessed text, and compiles it for
# what Clang compiles the source for under the same command (COMPATIBILITY.md
# COMPAT-ARGS-001):
#
#   - the same code comes out, what the program says of its system and of its
#     SDK included, however the command names the SDK and the target;
#   - so it does where one command compiles and links, whether or not the link
#     is checked against imported records, and for a unit read from a pipe;
#   - for a target whose driver takes only headers from an SDK, the option is
#     left out of that compile, in which -Werror would find it unused.
#
# The SDKs here hold their settings alone, which is all the driver reads of one
# for a unit that includes nothing. No Apple SDK is needed, and every host
# compiles for Apple's systems.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/equivalence.sh
source "$(dirname "$0")/../support/equivalence.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/sdk-options.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

# sdk <directory> <system> <version>: an SDK that holds its settings alone.
sdk() {
    mkdir "$1"
    printf '{"CanonicalName":"%s%s","Version":"%s","MaximumDeploymentTarget":"%s.99"}\n' "$2" "$3" "$3" "$3" \
        > "$1/SDKSettings.json"
}

sdk MacOSX14.2.sdk macosx 14.2
sdk iPhoneOS17.2.sdk iphoneos 17.2
sdk iPhoneSimulator17.2.sdk iphonesimulator 17.2

cat > unit.cpp << 'EOF'
verified int next(int value)
    expects (value >= 0 && value <= 100)
    ensures (result == value + 1)
{
    return value + 1;
}
int main() { return next(41) - 42; }
EOF
cat > reference.cpp << 'EOF'
int next(int value)
{
    return value + 1;
}
int main() { return next(41) - 42; }
EOF

# ---- the same code, for the same system ---------------------------------------

# alike <name> <system> <SDK version> <option...>: under the options cppl and
# Clang compile the unit to the same code, which says it was built for that
# system and with that SDK. What it says is looked for apart, since the two
# would be the same as well if neither said anything.
alike() {
    local name="$1" system="$2" version="$3" level
    shift 3
    for level in -O0 -O2; do
        assembly "$name$level.cppl" "$CPPL" -Werror "$@" "$level" unit.cpp
        assembly "$name$level.clang" "$CLANG" -Werror "$@" "$level" reference.cpp
        same_code "$name at $level" "$name$level.cppl" "$name$level.clang"
        grep -Eq "^[[:space:]]*\.build_version $system[[:space:]]+sdk_version $version\$" "$name$level.cppl" ||
            fail "$name at $level is not built for $system with SDK $version: $(grep build_version "$name$level.cppl")"
    done
}

apple=--target=arm64-apple-darwin
alike version_of_the_sdk 'macos, 12, 0' '14, 2' --target=arm64-apple-macos12.0 -isysroot MacOSX14.2.sdk
alike joined 'macos, 14, 2' '14, 2' "$apple" -isysrootMacOSX14.2.sdk
alike system_of_the_sdk 'ios, 17, 2' '17, 2' "$apple" -isysroot iPhoneOS17.2.sdk
alike simulator_of_the_sdk 'iossimulator, 17, 2' '17, 2' "$apple" -isysroot iPhoneSimulator17.2.sdk
# `-mtargetos=` cannot stand beside a target that names a system, so what the
# unit was analyzed for is no option of its compile.
alike system_by_option 'iossimulator, 16, 0' '17, 2' "$apple" -mtargetos=ios16.0-simulator \
    -isysroot iPhoneSimulator17.2.sdk
alike last_of_two 'ios, 17, 2' '17, 2' "$apple" -isysroot MacOSX14.2.sdk -isysroot iPhoneOS17.2.sdk
# A configuration file may name an SDK of its own, as Homebrew's does. Lost from
# the command line, the option would leave that one in its place.
printf -- '-isysroot %s\n' "$run/MacOSX14.2.sdk" > other.cfg
alike beside_a_configuration 'ios, 17, 2' '17, 2' "$apple" "--config=$run/other.cfg" -isysroot iPhoneOS17.2.sdk

# ---- one command that compiles and links --------------------------------------

# compiled_for_the_phone <name> <argument...>: a command that links compiles its
# one unit for the system of the SDK it names. `true` stands for the linker, and
# the job that makes the object is read from what `-v` prints.
compiled_for_the_phone() {
    local name="$1" job
    shift
    "$CPPL" -v "$apple" -isysroot iPhoneOS17.2.sdk "-fuse-ld=$(type -P true)" "$@" -o "$name.bin" \
        > "$name.out" 2> "$name.err" || {
        tail -n 20 "$name.err" >&2
        fail "$name failed"
    }
    job=$(grep -E -- ' "?-emit-obj"? ' "$name.err") || fail "$name shows no job that makes an object"
    [ "$(wc -l <<< "$job")" -eq 1 ] || fail "$name shows more than one job that makes an object: $job"
    grep -Eq -- ' "?-triple"? "?arm64-apple-ios17\.2\.0"? ' <<< "$job" &&
        grep -Eq -- ' "?-target-sdk-version=17\.2"? ' <<< "$job" ||
        fail "$name compiles its unit for another system than its SDK names: $job"
}

compiled_for_the_phone linked unit.cpp

# A link checked against imported records compiles each unit by itself first.
cat > relay.hpp << 'EOF'
#pragma once
verified int relay(int value)
    expects (value >= 0 && value <= 100)
    ensures (result == value + 1);
EOF
cat > relay.cpp << 'EOF'
#include "relay.hpp"
verified int relay(int value)
    expects (value >= 0 && value <= 100)
    ensures (result == value + 1)
{
    return value + 1;
}
EOF
cat > client.cpp << 'EOF'
#include "relay.hpp"
verified int client(int value)
    expects (value >= 0 && value <= 50)
    ensures (result == value + 1)
{
    return relay(value);
}
int main() { return client(41) - 42; }
EOF
"$CPPL" "$apple" -isysroot iPhoneOS17.2.sdk -c relay.cpp -o relay.o --cppl-emit-interface=relay.cpplpi
compiled_for_the_phone linked_checked client.cpp relay.o --cppl-import-interface=relay.cpplpi

# ---- a unit read from a pipe --------------------------------------------------

# It is read once, so it is compiled from its preprocessed text even where it
# holds nothing to verify, and no analysis has asked for its target.
piped() {
    { cat reference.cpp; } | assembly "$@" -x c++ /dev/stdin
}
piped piped.cppl "$CPPL" -Werror "$apple" -isysroot iPhoneOS17.2.sdk
piped piped.clang "$CLANG" -Werror "$apple" -isysroot iPhoneOS17.2.sdk
same_code "a unit read from a pipe" piped.cppl piped.clang
grep -Eq '\.build_version ios, 17, 2[[:space:]]+sdk_version 17, 2$' piped.cppl ||
    fail "a unit read from a pipe is not built for the system of its SDK"

# ---- targets that take only headers from an SDK --------------------------------

for target in x86_64-unknown-linux-gnu arm64-apple-none-macho wasm32; do
    options=(-Werror "--target=$target" -isysroot MacOSX14.2.sdk)
    assembly "$target.cppl" "$CPPL" "${options[@]}" unit.cpp
    assembly "$target.clang" "$CLANG" "${options[@]}" reference.cpp
    same_code "a unit for $target" "$target.cppl" "$target.clang"
    piped "piped.$target" "$CPPL" "${options[@]}"
done

echo "an SDK named to cppl decides the system, its version and the SDK version of a unit as it does for Clang"
