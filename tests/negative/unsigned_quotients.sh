#!/usr/bin/env bash
# Every refused twin must fail on its own obligation.
set -euo pipefail
mkdir -p "$3"
run=$(mktemp -d "$3/unsigned_quotients.XXXXXX")
log="$run/errors"
fail() {
    echo "$1" >&2
    cat "$log" >&2
    exit 1
}
for standard in c++17 c++20 c++23 c++26; do
    if "$1" "-std=$standard" --cppl-trust-report "$2/negative/unsigned_quotients.cpp" \
        -o "$run/program" > "$log" 2>&1; then
        fail "false claim accepted in $standard"
    fi
    [ ! -e "$run/program" ] || fail "a program was produced in $standard"
    ! grep -qE 'PROVEN|C\+\+L Trust Report' "$log" || fail "success reported in $standard"
    for name in missing_remainder one_past wrong_remainder; do
        grep -Eq "error \[(kernel-rejection|proof-failure)\]: (verified function|return path) '$name( path [0-9]+)?' does not satisfy its contract" \
            "$log" || fail "missing contract failure for $name in $standard"
    done
    for name in zero_unsigned zero_signed short_group short_negative; do
        grep -Eq "error .*'$name'.*division by zero" "$log" || fail "missing divisor check for $name"
    done
    grep -Eq "error .*'least_over_minus_one'.*overflow" "$log" || fail "missing division overflow check"
    grep -Eq "error .*'minus_one_group'.*overflow" "$log" || fail "missing nested division overflow check"
    for name in byte_one_past tiny_one_past wide_one_past batch_one_past; do
        grep -Eq "error .*'$name'.*unrepresentable conversion" "$log" || fail "missing conversion check for $name"
    done
    for name in zero_integer zero_natural; do
        grep -Eq "error .*law '$name' is not proven" "$log" || fail "missing refusal for $name"
    done
done
