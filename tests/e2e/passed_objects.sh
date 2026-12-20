#!/usr/bin/env bash
# SPEC: CLASS-020, CLASS-015, CLASS-005, CONTRACT-012, EXCEPT-001
# Objects passed by value whose classes have destructors
# (`fixtures/passed_objects.cpp`): each function owes the precondition of its
# parameter's destructor wherever it ends, and a caller initializes the
# parameter and owes nothing for its end. Each contract is proven in every
# supported standard, and the verified program prints what the same program
# does with the proof syntax erased. The refused counterparts are driven by
# `negative/struct_values.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/passed-objects.XXXXXX")

expected=$'5 6 7 8 4\n1 0 3 10\n1 2 3 11\n2 1 1 9\n6'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/passed_objects.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +28' \
        'Unresolved obligations: +0' 'Trusted solvers: +0' 'Trusted external axioms: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "objects passed by value ($standard) do not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    test "$("$run/program")" = "$expected"

    if grep -Eq '__cppl_|\b(ensures|expects|verified)\b' "$run/runtime.cpp"; then
        echo "analysis scaffolding or a clause reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done
echo 'objects passed by value meet the preconditions of their destructors in every language mode'
