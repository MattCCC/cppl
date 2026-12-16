#!/usr/bin/env bash
# Base subobjects written by calls, assigned and copied, each claimed wrongly
# (SPEC.md CLASS-015, CLASS-021, CONSTRUCT-148, COVERAGE-053).
#
# A callee handed a derived object as a base writes that base's members, where
# they stand in the object, and a copy of a derived object into a base's class
# takes them. Each claim of `fixtures/base_objects.cpp`, made of another base's
# member or of the value a member held before the write, is refused where it is
# written, with no other error, and none may be described as proven. The
# accepted half is driven by `e2e/base_objects.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/base_objects.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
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
        if ! grep -qF "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
    local errors
    errors=$(grep -c ': error \[' "$run/$name.log" || true)
    if [ "$errors" -ne "$#" ]; then
        echo "$name reported $errors errors, not the $# stated" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# SPEC: CLASS-015, CLASS-021, CONSTRUCT-148, CONSTRUCT-150, COVERAGE-053
claims=base_objects_claims.cpp
unmet="does not satisfy its contract"
refuse base_objects_claims \
    "$claims:50:5: error [kernel-rejection]: return path 'wrote_first path 1' $unmet" \
    "$claims:57:5: error [kernel-rejection]: return path 'wrote_next path 1' $unmet" \
    "$claims:64:5: error [kernel-rejection]: return path 'wrote_nothing path 1' $unmet" \
    "$claims:71:5: error [kernel-rejection]: return path 'across path 1' $unmet" \
    "$claims:85:5: error [kernel-rejection]: return path 'unseen_call path 1' $unmet" \
    "$claims:100:5: error [kernel-rejection]: return path 'unseen_assignment path 1' $unmet" \
    "$claims:129:5: error [kernel-rejection]: return path 'shared_root path 1' $unmet" \
    "$claims:137:5: error [kernel-rejection]: return path 'assigned path 1' $unmet" \
    "$claims:144:5: error [kernel-rejection]: return path 'assigned_list path 1' $unmet" \
    "$claims:151:5: error [kernel-rejection]: return path 'assigned_base path 1' $unmet" \
    "$claims:157:5: error [kernel-rejection]: return path 'passed path 1' $unmet" \
    "$claims:163:5: error [kernel-rejection]: return path 'returned path 1' $unmet" \
    "$claims:170:5: error [kernel-rejection]: return path 'copied_twice path 1' $unmet" \
    "$claims:201:5: error [kernel-rejection]: return path 'kept path 1' $unmet"
