#!/usr/bin/env bash
# SPEC: CONSTRUCT-044, COVERAGE-017
# What a three-way comparison cannot let through (C++ [expr.spaceship]): a
# claim about the wrong relation or the wrong side of the 0, and every use of
# an ordering other than a built-in `<=>` on integers, `bool` values or
# enumerations tested against literal 0, a `double` here being a type the
# options do not model. The accepted twin is `fixtures/three_way.cpp`, driven by
# `e2e/three_way.sh`; floating operands are in `fixtures/floating_forms.cpp`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/three-way.XXXXXX")

source "$(dirname "$0")/../support/libcxx.sh"

# refuse <fixture> <standard> <diagnostic>...: refused with each diagnostic,
# writing no program and claiming nothing proven.
refuse() {
    local name="$1" standard="$2"
    shift 2
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted in $standard" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason in $standard: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

body() {
    echo "error [unsupported-semantics]: verified function '$1' has a body this implementation cannot state as a value: $2"
}
operands() {
    echo "a three-way comparison of '$1' values is not modeled: only integers, 'bool' values, enumerations and modeled floating values are (SPEC.md CONSTRUCT-044)"
}

for standard in c++20 c++23 c++26; do
    # The test is the relation it names, with the operands swapped when the 0
    # stands first: a claim of any other relation is false.
    refuse three_way_wrong_direction "$standard" "error [proof-failure]: verified function 'zero_first' does not satisfy its contract"
    refuse three_way_wrong_relation "$standard" "error [proof-failure]: verified function 'at_most' does not satisfy its contract"
    refuse three_way_named_wrong "$standard" "error [proof-failure]: verified function 'named_gteq' does not satisfy its contract"

    # Only a built-in `<=>` of modeled values, tested where it stands against
    # literal 0, is modeled.
    refuse three_way_class "$standard" "$(body before "a three-way comparison is modeled only where a built-in '<=>' is itself tested against literal 0: an ordering a class's 'operator<=>' produces, or one stored, passed or returned first, is not modeled (SPEC.md CONSTRUCT-044)")"
    refuse three_way_floating "$standard" "$(body smaller "$(operands double)")"
    refuse three_way_pointer "$standard" "$(body earlier "$(operands 'int *')")"
    refuse three_way_stored "$standard" "$(body stored "local 'order' has type 'std::strong_ordering'")"
    refuse three_way_orderings "$standard" "$(body same_order "two orderings compared with each other are not modeled: a three-way comparison's result is tested only against literal 0 (SPEC.md CONSTRUCT-044)")"
    # libc++ does not accept the comparison at all.
    if [ -n "$(libcxx_binding "$CLANG" "-std=$standard")" ]; then
        refuse three_way_null "$standard" "error [cpp-semantic]: invalid operands to binary expression"
    else
        refuse three_way_null "$standard" "$(body nulled "a three-way comparison's result is tested only against literal 0 (SPEC.md CONSTRUCT-044)")"
    fi
done
