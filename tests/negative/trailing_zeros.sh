#!/usr/bin/env bash
# What cases of a count bounded only by its last case cannot let through
# (SPEC.md VERIFIED-008, LOOP-002).
#
# `trailing_zeros_false_claims` holds the twins of `fixtures/trailing_zeros.cpp`
# (driven by `e2e/trailing_zeros.sh`): at most eight trailing zeros, which
# 2000000000 has nine of, a last case one power of ten short, the count's
# bound without the precondition that the value is nonzero, which zero
# exceeds, and cases concluded from a nonzero exponent rather than a nonzero
# mantissa, which a zero mantissa exceeds. Each is refused where its claim
# fails, in each standard. Every
# error is pinned: a unit refused for more reasons than its cases state is
# refused for a reason no case checks.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(cd "$(mktemp -d "$WORK/trailing_zeros.XXXXXX")" && pwd)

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
    refuse "$standard" trailing_zeros_false_claims \
        "trailing_zeros_false_claims.cpp:49:5: error [kernel-rejection]: loop invariant 'eight_at_most loop at line 49 invariant 1' is not preserved by an iteration" \
        "trailing_zeros_false_claims.cpp:51:42: error [kernel-rejection]: loop measure 'eight_at_most loop at line 49 measure' is not shown to decrease on every iteration" \
        "trailing_zeros_false_claims.cpp:66:5: error [kernel-rejection]: loop invariant 'short_power loop at line 66 invariant 1' is not preserved by an iteration" \
        "trailing_zeros_false_claims.cpp:68:42: error [kernel-rejection]: loop measure 'short_power loop at line 66 measure' is not shown to decrease on every iteration" \
        "trailing_zeros_false_claims.cpp:83:5: error [kernel-rejection]: loop invariant 'any_value loop at line 83 invariant 1' is not preserved by an iteration" \
        "trailing_zeros_false_claims.cpp:85:42: error [kernel-rejection]: loop measure 'any_value loop at line 83 measure' is not shown to decrease on every iteration" \
        "trailing_zeros_false_claims.cpp:106:5: error [kernel-rejection]: loop invariant 'wrong_guard loop at line 106 invariant 1' is not preserved by an iteration"
    # SPEC: VERIFIED-008 -- a bound that one case of a callee's table is past,
    # the bound of a table stated of a switch that may be off, a bound that one
    # product of a table of products is past, and the argument of a table's
    # greatest result claimed past where it is.
    refuse "$standard" case_tables_false_claims \
        "case_tables_false_claims.cpp:28:12: error [proof-failure]: verified function 'bounded_too_tightly' does not satisfy its contract" \
        "case_tables_false_claims.cpp:49:12: error [proof-failure]: verified function 'bounded_when_off' does not satisfy its contract" \
        "case_tables_false_claims.cpp:66:12: error [proof-failure]: verified function 'scaled_too_tightly' does not satisfy its contract" \
        "case_tables_false_claims.cpp:74:16: error [kernel-rejection]: return path 'greatest_past path 1' does not satisfy its contract"
done

echo 'cases of a count claiming past what the loop establishes are refused in every standard'
