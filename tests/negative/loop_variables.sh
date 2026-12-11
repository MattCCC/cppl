#!/usr/bin/env bash
# What a `while` or `for` condition declaring a variable cannot let through
# (C++ [stmt.while], [stmt.for]): a claim about where the loop is left, an
# initializer's effect at the head that leaves it skipped, and an invariant or
# a measure naming the variable, which the head reads before declaring it. The
# accepted twin is `fixtures/loop_variables.cpp`, driven by
# `e2e/loop_variables.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/loop-variables.XXXXXX")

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
path() {
    echo "error [kernel-rejection]: return path '$1 path 1' does not satisfy its contract"
}
declared="which is declared at each iteration's head after the invariants and measures are read there (SPEC.md LOOP-001)"

for standard in c++17 c++20; do
    # SPEC: LOOP-001
    # The loop is left where the variable converts to false.
    refuse loop_variable_exit "$standard" "$(path while_late)" "$(path for_late)"
    # SPEC: LOOP-001, EXPR-002
    # The initializer's effect happens at the head that leaves the loop too.
    refuse loop_variable_effect "$standard" "$(path counter_after)"
    # An invariant or a measure naming the variable is refused by name.
    refuse loop_variable_clause "$standard" \
        "$(body invariant_names "an invariant of the loop at")" "names its condition variable 'v', $declared" \
        "$(body measure_names "a measure of the loop at")"
done

echo 'loops whose condition declares a variable that claim another exit, skip an effect at the head, or name the variable in a clause are refused'
