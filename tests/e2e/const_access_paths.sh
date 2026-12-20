#!/usr/bin/env bash
# SPEC: CLASS-009, CLASS-010, CLASS-011, VERIFIED-030, VERIFIED-040, PURE-008
#
# Writes through `const` access paths (`fixtures/const_access_paths.cpp`): a
# `mutable` member, at any depth, written through a `const` reference or a
# `const` member function is an effect the contract states and the caller reads
# back, and a function whose one return statement writes nothing leaves it as it
# was. In every supported standard each contract is proven with nothing
# unresolved and the program runs as written. The refused half is
# `negative/const_access_paths.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/const_access_paths.XXXXXX")

expected=$'14 23 9 5 6\n5 0\n5 9'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/const_access_paths.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +15' '  partial correctness only: +0' \
        'Loop invariants proven: +2' 'Loop measures proven: +1' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' \
        'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "const_access_paths ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    for claim in Cache::get record record_nested record_inherited record_element record_held in_a_loop peeked; do
        grep -q "contract of $claim (" "$run/report"
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'const_access_paths (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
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
