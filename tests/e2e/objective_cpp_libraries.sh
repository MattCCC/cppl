#!/usr/bin/env bash
# RFC 0032 CLI-020, CLI-029, CLI-030. A native Objective-C caller uses
# both classes. Only the C++ contract used by the second unit is bound.
# SPEC: FFI-009, FFI-010, BIND-002, BIND-004, BIND-007
set -euo pipefail

CPPL="$1"
FIXTURES="$2/objective_cpp"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/objc_runtime.sh
source "$(dirname "$0")/../support/objc_runtime.sh"

if [ "$(uname -s)" != Linux ] || [ "$(uname -m)" != x86_64 ]; then
    echo "Objective-C++ ELF library execution requires Linux x86-64" >&2
    exit 77
fi
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-cpp-libraries.XXXXXX")
objc_runtime "$CLANG" "$FIXTURES" "$run" || exit 77

for standard in c++17 c++20 c++23 c++26; do
    mkdir "$run/$standard"
    cd "$run/$standard"
    "$CLANG" -x objective-c -std=c17 -c "$FIXTURES/interfaces/caller.m" -o caller.o
    "$CPPL" "-std=$standard" -fPIC -c "$FIXTURES/interfaces/twice.mm" -o twice.o \
        --cppl-emit-interface=twice.cppli
    "$CPPL" --emit-static-lib twice.o -o libtwice.a --cppl-import-interface=twice.cppli \
        --cppl-emit-interface=archive.cppli
    "$CPPL" -shared twice.o -o libtwice.so --cppl-import-interface=twice.cppli \
        --cppl-emit-interface=shared.cppli "${OBJC_LIBRARIES[@]}"
    for kind in archive shared; do
        library=libtwice.a
        if [ "$kind" = shared ]; then
            library=libtwice.so
        fi
        "$CPPL" "-std=$standard" -fPIC -c "$FIXTURES/interfaces/client.mm" -o "$kind.o" \
            "--cppl-import-interface=$kind.cppli" "--cppl-emit-interface=client-$kind.cppli" \
            --cppl-trust-report > "$kind.compile"
        grep -Eq '^Function contracts proven: +1$' "$kind.compile"
        grep -Eq '^Implementation binding: +conditional' "$kind.compile"
        "$CPPL" caller.o "$kind.o" "$library" "${OBJC_LIBRARIES[@]}" "-Wl,-rpath,$PWD" -o "$kind.bin" \
            "--cppl-import-interface=client-$kind.cppli" "--cppl-import-interface=$kind.cppli" \
            --cppl-trust-report > "$kind.link"
        grep -Eq '^Interfaces bound to inputs: +2$' "$kind.link"
        grep -Eq '^  bound: +contract of twice ' "$kind.link"
        "./$kind.bin"
    done
    grep -Eq '^Loaded implementation: +none relied on is loaded at run time' archive.link
    grep -Eq '^Loaded implementation: +assumed' shared.link

    # Even the same symbols from the same object cannot replace the bound archive.
    if "$CPPL" caller.o archive.o libtwice.so "${OBJC_LIBRARIES[@]}" -o replaced.bin \
        --cppl-import-interface=client-archive.cppli --cppl-import-interface=archive.cppli \
        > replaced.log 2>&1; then
        echo "$standard: accepted a different library for a bound interface" >&2
        exit 1
    fi
    grep -Fq 'no input of this link is that library: it was rebuilt, replaced or not linked' replaced.log
    test ! -e replaced.bin
done
