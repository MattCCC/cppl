#!/usr/bin/env bash
# SPEC: CLASS-004, CLASS-005, CLASS-020, EXCEPT-001
# Verify each contract, then exercise the same lifetime and exception paths
# both in the driver's binary and in Clang's build of the erased program.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/object-lifetimes.XXXXXX")

check_program() {
    local name="$1" contracts="$2" unsafe="$3" base="$run/$1-$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/$name.cpp" -o "$base" \
        --cppl-trust-report "--cppl-emit-projection=$base.cpp" > "$base.report"
    for line in "Function contracts proven: +$contracts" 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' "Unsafe regions: +$unsafe"; do
        if ! grep -Eq "^$line$" "$base.report"; then
            echo "Missing '$line' in the report for $name ($standard)" >&2
            cat "$base.report" >&2
            exit 1
        fi
    done
    "$base" > "$base.out"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$base.cpp" -o "$base-erased"
    "$base-erased" > "$base-erased.out"
    cmp "$base.out" "$base-erased.out"
}

for standard in c++17 c++20 c++23 c++26; do
    check_program private_members 8 0
    check_program ghost_objects 6 0
    check_program exception_conditions 7 1
    check_program thrown_objects 5 0
    check_program class_template_storage 2 0
    check_program constructed_temporaries 14 0
done
