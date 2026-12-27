#!/usr/bin/env bash
# SPEC: ARITH-005, CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037, ERASE-003
# Ranges of bitwise operators of two and of three unknowns, verified and run:
# `x | y` and `x ^ y` below a power of two both operands are below, and an
# operand that is itself such an operator bounded by what bounds it. Every claim
# is proven with nothing unresolved in each language mode, the program and its
# erasure compute what was proven, and no check is added. The refused
# counterparts are driven by `negative/bit_ranges.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
RECHECK="$5"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/bit-ranges.XXXXXX")

expect() {
    if ! grep -Eq "$1" "$run/report"; then
        echo "the report does not state: $1" >&2
        cat "$run/report" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/bit_ranges.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    expect '^Function contracts proven: +10$'
    expect '^Unresolved obligations: +0$'
    expect '^Trusted solvers: +0$'
    expect '^Trusted external axioms: +0$'
    "$run/program"

    for written in 'return x | y;' 'return x ^ y;' 'return (high << 8) | low;' 'return x & y & z;' \
        'return x | y | z;' 'return (x | y) & z;'; do
        if ! grep -Fq -e "$written" "$run/runtime.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done
    if grep -Eq '\b(verified|ensures|expects|assert|abort|__builtin_trap)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or a runtime check survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
# Emit the whole translation unit under the ordinary public evidence limits.
# Each of the ten contracts fits on its own even if the proofs lose sharing.
"$CPPL" -std=c++23 -fsyntax-only "$FIXTURES/bit_ranges.cpp" "--cppl-emit-evidence=$run/ranges.ev"
"$RECHECK" "$run/ranges.ev" > "$run/replay"
grep -Fq '11 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 11 obligations' "$run/replay"
echo 'ranges of bitwise operators of two and of three operands verified, with the runtime program unchanged'
