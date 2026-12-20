#!/usr/bin/env bash
# SPEC: CLASS-019, CONTRACT-011, CONTRACTCOMP-002, EDGECASE-038, R.16
# Arguments of delegating and base initializers that call functions and read
# constants, written or supplied by a default
# (`fixtures/constructor_argument_calls.cpp`), proven in every supported
# standard and equal at run time to the program with its proof syntax erased.
# The refused counterparts are driven by `negative/constructors.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/constructor-argument-calls.XXXXXX")

expected='9 25 15'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/constructor_argument_calls.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +9' \
        'Unresolved obligations: +0' 'Trusted solvers: +0' 'Trusted external axioms: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "constructor arguments that call functions ($standard) do not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    test "$("$run/program")" = "$expected"

    if grep -Eq '__cppl_|\b(ensures|expects|verified)\b' "$run/runtime.cpp"; then
        echo "analysis scaffolding or a clause reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'constructor arguments that call functions and read constants proven in every language mode'
