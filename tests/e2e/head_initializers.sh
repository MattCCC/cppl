#!/usr/bin/env bash
# SPEC: STMT-002, STMT-003, CLASS-020, CONSTRUCT-141
#
# Init-statements in the heads of `switch` statements
# (`fixtures/head_initializers.cpp`): each runs once, before the condition, its
# names are in scope through the statement and hide those outside it,
# and an object it declares is destroyed on every path out. In every standard
# each contract is proven with nothing unresolved, the program runs as written,
# and the runtime program keeps each head as its author wrote it: the block the
# analysis reads in its place never reaches it. The refused half is in
# `negative/head_initializers.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/head_initializers.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

expected=$'8 7\n31 41\n0 9\n1 2\n3 8 9\n5 5\n1'
heads=('switch \(y = 7u; x\) \{' 'switch \(const unsigned before = advance\(n\); before % 3u\) \{'
    'switch \(const unsigned y = 3u; x\) \{' 'switch \(Gate gate\(1u\); x\) \{'
    'switch \(const unsigned one = 1u; const unsigned sum = x \+ one\) \{'
    'switch \(const unsigned two = one \+ 1u; x\) \{' 'for \(last = 5u; const unsigned value : values\)'
    'for \(unsigned rounds = 0u; const unsigned value : values\)')

for standard in c++17 c++20 c++23 c++26; do
    base="$run/$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/head_initializers.cpp" -o "$base" \
        --cppl-trust-report "--cppl-emit-projection=$base.runtime.cpp" > "$base.report"
    for line in 'Function contracts proven: +10' '  partial correctness only: +0' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        grep -Eq "^$line\$" "$base.report" ||
            fail "head_initializers ($standard) does not report '$line'" "$base.report"
    done

    output=$("$base")
    [ "$output" = "$expected" ] || fail "head_initializers ($standard) printed '$output', not '$expected'"

    if grep -q '__cppl_' "$base.runtime.cpp"; then
        fail "analysis scaffolding reached the runtime program ($standard)"
    fi
    for head in "${heads[@]}"; do
        grep -Eq "$head" "$base.runtime.cpp" || fail "the runtime program does not keep '$head' ($standard)"
    done
    "$CLANG" "-std=$standard" -x c++-cpp-output "$base.runtime.cpp" -o "$base.erased"
    [ "$("$base.erased")" = "$output" ] || fail "the erased program behaves differently ($standard)"
done
