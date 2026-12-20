#!/usr/bin/env bash
# SPEC: VERIFIED-038, VERIFIED-043, ARITH-013
# Updates through a pointer without both capabilities, past the extent they
# state, or claimed to leave another value.
set -euo pipefail
CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/pointer-updates.XXXXXX")
refuse() {
    local name="$1" standard="$2" log="$run/$1.$2.log" status=0 diagnostic
    shift 2
    "$CPPL" "-std=$standard" --cppl-trust-report "$FIXTURES/$name.cpp" -o "$run/$name" > "$log" 2>&1 || status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/$name" ] || grep -qE 'PROVEN|C\+\+L Trust Report|\[internal\]' "$log"; then
        echo "$name was not refused in $standard" >&2
        cat "$log" >&2
        exit 1
    fi
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$log"; then
            echo "$name did not fail in $standard for the stated reason: $diagnostic" >&2
            cat "$log" >&2
            exit 1
        fi
    done
}
undefined() {
    echo "an operation in verified function '$1' is not shown to have defined behavior: $2"
}
for standard in c++17 c++20 c++23 c++26; do
    refuse pointer_update_claims "$standard" \
        "return path 'bumped path 1' does not satisfy its contract" \
        "return path 'greater path 1' does not satisfy its contract" \
        "law 'past_the_end element index' is not proven" \
        "law 'shorter element index' is not proven" \
        "$(undefined narrow 'unrepresentable conversion')"
    refuse pointer_update_only_writable "$standard" "'readable(p)'"
    refuse pointer_update_only_readable "$standard" "'writable(p)'"
    refuse pointer_offset_permission "$standard" "'readable(p)'"
    refuse pointer_offset_subtract "$standard" "dereferencing this expression requires a pointer"
    refuse pointer_offset_bounds "$standard" \
        "law 'offset_end element index' is not proven" \
        "law 'offset_write element index' is not proven" \
        "law 'negative_offset element index' is not proven" \
        "return path 'redirected path 1' does not satisfy its contract" \
        "return path 'offset_alias path 1' does not satisfy its contract"
done
echo 'updates through a pointer refused past the capabilities and extents stated'
