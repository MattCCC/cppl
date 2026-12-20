#!/usr/bin/env bash
# Shared driver for the explicit integer policies (SPEC: ARITH-015 to ARITH-017).
set -euo pipefail

integer_client() {
    local mode=$1
    CPPL="$2"
    ROOT=$(cd "$3/../.." && pwd)
    WORK="$4"
    CLANG="$5"
    mkdir -p "$WORK"
    run=$(mktemp -d "$WORK/$mode.XXXXXX")
    includes=("-I$ROOT/stdlib/include" "-I$ROOT/tests/property")
}

verify_integer_client() {
    cat > "$run/client.cpp"
    for std in c++17 c++20 c++23 c++26; do
        "$CPPL" "-std=$std" "${includes[@]}" "$run/client.cpp" -o "$run/client" \
            --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
        grep -Eq '^Function contracts proven: +[1-9]' "$run/report"
        grep -Eq '^Unresolved obligations: +0$' "$run/report"
        grep -Eq '^Trusted external axioms: +0$' "$run/report"
        grep -Eq '^Trusted solvers: +0$' "$run/report"
        "$run/client"
        "$CLANG" "-std=$std" -x c++-cpp-output "$run/runtime.cpp" -o "$run/native"
        "$run/native"
    done
}

refuse() {
    local reason=$1
    local status=0
    cat > "$run/client.cpp"
    "$CPPL" -std=c++20 "-I$ROOT/stdlib/include" "$run/client.cpp" -c -o "$run/client.o" \
        > "$run/report" 2>&1 || status=$?
    if [[ $status != 1 || -e "$run/client.o" ]] || ! grep -Eq "$reason" "$run/report"; then
        cat "$run/report" >&2
        exit 1
    fi
}

reject_non_integers() {
    local mode=$1 type=$2
    for invalid in bool 'const int' 'volatile int' float wchar_t __int128; do
        refuse "$type requires an unqualified machine integer" <<CPP
#include <cppl/$mode.hpp>
cppl::$type<$invalid> invalid;
CPP
    done
}
