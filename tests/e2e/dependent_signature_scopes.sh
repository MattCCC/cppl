#!/usr/bin/env bash
# SPEC: DEP-002, DEP-006, DEP-007, ERASE-003, R.16
# Dependent parameters and results of member functions, beside default
# arguments, over families of equal spelling and past a name a later parameter
# hides (`fixtures/dependent_signature_scopes.cpp`), proven in each language
# mode and erased to ordinary C++. The refused counterparts are driven by
# `negative/dependent_signatures.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/dependent-signature-scopes.XXXXXX")

expected=$'10 10 16\n7 10'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/dependent_signature_scopes.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Laws proven: +2' 'Function contracts proven: +16' \
        'Unresolved obligations: +0' 'Trusted solvers: +0' 'Trusted external axioms: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "dependent signatures in scopes ($standard) do not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    test "$("$run/program")" = "$expected"

    if grep -Eq '__cppl_|\b(ensures|expects|proves)\b' "$run/runtime.cpp"; then
        echo "analysis scaffolding or a clause reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'dependent signatures of members, defaults, equal spellings and hidden names proven in every language mode'
