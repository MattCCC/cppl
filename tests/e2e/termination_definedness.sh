#!/usr/bin/env bash
# SPEC: TERMINATION-005, TERMINATION-007, PURE-008, VERIFIED-028, CLASS-018, CLASS-021
#
# What measures and capability extents owe of their own
# (`fixtures/termination_definedness.cpp`): a precondition of a function they
# apply, a divisor or a shift count, a descent between widths and one through a
# dispatched call. In every supported standard each is proven once, with nothing
# unresolved, and the coverage audit finds exactly those. The refused half is
# `negative/termination_definedness.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/termination_definedness.XXXXXX")

expected=$'0 4 0 0 1 0\n0 0 0'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/termination_definedness.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +15' '  partial correctness only: +0' \
        'Call preconditions proven: +14' 'Defined operations proven: +10' \
        'Loop invariants proven: +2' 'Loop measures proven: +2' \
        'Recursive call measures proven: +7' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "termination_definedness ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    for claim in down_by_twice up_by_twice halves shifts hands_twice_on odd even Pair::size walk; do
        grep -q "contract of $claim (" "$run/report"
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'termination_definedness (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is the source with the contracts blanked.
    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    if [ "$("$run/erased")" != "$output" ]; then
        echo "the erased program behaves differently ($standard)" >&2
        exit 1
    fi
done
