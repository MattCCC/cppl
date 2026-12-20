#!/usr/bin/env bash
# What a loop invariant and a postcondition stating guarded cases cannot let
# through (SPEC.md VERIFIED-008, LOOP-002).
#
# `guarded_cases_false_claims` holds the twins of `fixtures/guarded_cases.cpp`
# (driven by `e2e/guarded_cases.sh`): two halvings claimed to be a factor of 8,
# a limit of 7 that halves past the six cases stated, and a copy claimed
# halved once more than its source. Each is refused where its claim fails, in
# each standard. Every error is pinned: a unit refused for more reasons than
# its cases state is refused for a reason no case checks.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/guarded_cases.XXXXXX")" && pwd)

refuse() {
    local standard="$1"
    local name="$2"
    shift 2
    local status=0
    (cd "$FIXTURES" && "$CPPL" "-std=$standard" --cppl-trust-report "$name.cpp" -o "$run/$name") \
        > "$run/$name.log" 2>&1 || status=$?

    if [ "$status" -ne 1 ]; then
        echo "$name ended with status $status in $standard, not a refusal" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name in $standard" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven in $standard" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic errors=0
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail in $standard for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
        case "$diagnostic" in
        *'error ['*) errors=$((errors + 1)) ;;
        esac
    done
    if [ "$(grep -c 'error \[' "$run/$name.log")" -ne "$errors" ]; then
        echo "$name was refused in $standard for more reasons than its cases state" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: VERIFIED-008, LOOP-002
    refuse "$standard" guarded_cases_false_claims \
        "guarded_cases_false_claims.cpp:27:5: error [kernel-rejection]: loop invariant 'wrong_power loop at line 27 invariant 1' is not preserved by an iteration" \
        "guarded_cases_false_claims.cpp:45:5: error [kernel-rejection]: loop invariant 'past_the_cases loop at line 45 invariant 1' is not preserved by an iteration" \
        "guarded_cases_false_claims.cpp:62:12: error [kernel-rejection]: return path 'copied_once_more path 1' does not satisfy its contract"
done

echo 'guarded cases claiming past what the loop establishes are refused in every standard'
