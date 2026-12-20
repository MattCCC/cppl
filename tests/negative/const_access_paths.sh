#!/usr/bin/env bash
# SPEC: CLASS-009, CLASS-010, CLASS-011, VERIFIED-030, VERIFIED-040
#
# What `const` on an access path does not say (`fixtures/negative/const_access_paths.cpp`):
# a `mutable` member of the object, of a member, base, element or
# specialization in it, may be written through a `const` reference or a `const`
# member function, so a contract, a caller, a loop and an alias that take it for
# unchanged are refused, each for its own reason in every supported standard.
# The accepted half is `e2e/const_access_paths.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/const_access_paths.XXXXXX")

# A span is C++20.
span="212:15: error [unsupported-semantics]: verified function 'through_span' has a body this implementation cannot state as a value: parameter 'caches' has type 'std::span<const (anonymous namespace)::Cache>', which is not modeled: its element type 'const (anonymous namespace)::Cache' is not modeled: a modeled sequence holds built-in integers, floating values or bool"

for standard in c++17 c++20 c++23 c++26; do
    claims=()
    if [ "$standard" != c++17 ]; then
        claims+=("$span")
    fi
    status=0
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/const_access_paths.cpp" -o "$run/program" \
        > "$run/log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/program" ]; then
        echo "const_access_paths was accepted ($standard)" >&2
        cat "$run/log" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/log"; then
        echo "const_access_paths was described as proven ($standard)" >&2
        cat "$run/log" >&2
        exit 1
    fi
    for expected in \
        "32:9: error [kernel-rejection]: return path 'Cache::beside path 1' does not satisfy its contract" \
        "58:2: error [kernel-rejection]: return path 'record path 1' does not satisfy its contract" \
        "64:2: error [kernel-rejection]: return path 'record_rvalue path 1' does not satisfy its contract" \
        "70:2: error [kernel-rejection]: return path 'record_held path 1' does not satisfy its contract" \
        "102:18: error [kernel-rejection]: return path 'stale_member path 1' does not satisfy its contract" \
        "110:25: error [kernel-rejection]: return path 'stale_nested path 1' does not satisfy its contract" \
        "118:20: error [kernel-rejection]: return path 'stale_inherited path 1' does not satisfy its contract" \
        "126:25: error [kernel-rejection]: return path 'stale_element path 1' does not satisfy its contract" \
        "141:18: error [kernel-rejection]: return path 'stale_below path 1' does not satisfy its contract" \
        "148:5: error [kernel-rejection]: return path 'stale_after_member path 1' does not satisfy its contract" \
        "155:5: error [kernel-rejection]: loop invariant 'stale_in_a_loop loop at line 155 invariant 1' is not preserved by an iteration" \
        "170:5: error [kernel-rejection]: return path 'aliased path 1' does not satisfy its contract" \
        "178:18: error [proof-failure]: verified function 'in_const_local' does not satisfy its contract" \
        "189:19: error [unsupported-semantics]: verified function 'unsequenced' has a body this implementation cannot state as a value: a mutating call requires a sequenced statement, initializer or assignment" \
        "197:15: error [unsupported-semantics]: verified function 'through_pointer' has a body this implementation cannot state as a value: writing through 'cache' requires 'writable(cache)', which was not established; 'p != nullptr' does not imply it" \
        "204:15: error [unsupported-semantics]: verified function 'through_pointer_member' has a body this implementation cannot state as a value: writing through 'cache' requires 'writable(cache)', which was not established; 'p != nullptr' does not imply it" \
        "${claims[@]}"; do
        if ! grep -qF "const_access_paths.cpp:$expected" "$run/log"; then
            echo "const_access_paths ($standard) did not fail for the stated reason: $expected" >&2
            cat "$run/log" >&2
            exit 1
        fi
    done
done

echo 'no access path is taken to leave a mutable member as it was'
