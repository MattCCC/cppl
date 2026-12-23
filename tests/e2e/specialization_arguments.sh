#!/usr/bin/env bash
# SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-027, ERASE-003
#
# Specializations of one verified template that libclang reports with one list
# of template arguments are specializations of their own
# (`fixtures/specialization_arguments.cpp`): of one value at two types, and of
# two local classes of one name in two functions. Each is checked against the
# contract instantiated for it. An explicit specialization the program does not
# mark `verified` is none of them: it is an ordinary function, which states no
# contract, is not checked against the template's and is not counted as proven,
# whether an expression of the program names it or only the body of an
# instantiation does. Every contract is proven with nothing unresolved, the
# program prints what the contracts state and what the ordinary function
# returns, and the runtime program CPPL hands to Clang behaves the same. What
# would be proven if one specialization stood for another is refused by
# `negative/specialization_arguments.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/specialization-arguments.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/specialization_arguments.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +7' '  partial correctness only: +0' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "specialization_arguments ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done

    # `width<'\2'>` and `plain<char>` run the explicit specialization, which
    # returns 7 where the template's contract would have it return 1.
    output=$("$run/program")
    [ "$output" = '5 4 7 7 1 2' ] || fail "specialization_arguments ($standard) printed '$output'"

    if grep -Eq '__cppl_|expects|ensures|[^[:alnum:]_](law|old|verified) ' "$run/runtime.cpp"; then
        fail "formal text reached the runtime program ($standard)"
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    [ "$("$run/erased")" = "$output" ] || fail "the erased program behaves differently ($standard)"
done
echo 'each specialization checked against its own contract'
