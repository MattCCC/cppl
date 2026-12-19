#!/usr/bin/env bash
# SPEC: CONTRACT-003, CONTRACT-016, CONTRACT-018, CONTRACT-019, CONTRACT-020, VERIFIED-001
# SPEC: CLASS-018, CLASS-020, DEFINEDBEHAVIOR-017
set -euo pipefail
CPPL=$1
FIXTURES=$2/negative
WORK=$3
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/contract_boundaries_refused.XXXXXX")
refuse() {
    local file=$1
    shift
    if "$CPPL" -std=c++20 --cppl-trust-report "$FIXTURES/$file" -o "$run/program" > "$run/log" 2>&1 ||
        test -e "$run/program" || grep -Eq 'PROVEN|C\+\+L Trust Report' "$run/log"; then
        cat "$run/log" >&2
        exit 1
    fi
    local expected
    for expected in "$@"; do
        if ! grep -Eq "error .*($expected)" "$run/log"; then
            echo "missing diagnostic for $expected" >&2
            cat "$run/log" >&2
            exit 1
        fi
    done
}
refuse contract_boundaries.cpp 'mismatch.*different contract' 'undefined_exit.*does not satisfy' \
    "return path 'bound path 1' does not satisfy" "return path 'handler path 2' does not satisfy" \
    'broken.*does not satisfy' 'invalid_call.*preserved' 'bad_branch.*does not satisfy' 'Meter::raise.*does not satisfy' \
    'missing_grant.*writable' 'stale_base.*does not satisfy' 'unchecked_downcast.*downcast' \
    'Narrow::check.*requires more' \
    'WrongPlace::read.*does not supply' 'WrongCount::read.*does not supply' \
    'Strict::read.*does not supply' \
    'BadEntry::BadEntry.*Lock::Lock' 'BadExit::BadExit.*Lock::~Lock' 'bad_cleanup.*Middle::~Middle' \
    'separate_cleanup.*distinct base-object contract' \
    'wrong_downcast.*does not satisfy' 'wrong_identity.*does not satisfy'
refuse function_invariant_bindings.cpp "undeclared identifier 'result'" "undeclared identifier 'old'"
refuse function_invariant_lifetime.cpp "Lifetime::Lifetime.*reads member" "Lifetime::~Lifetime.*reads member" \
    'function invariant cannot grant a memory capability' "missing_result.*has no ensures clause"
refuse function_invariant_order.cpp "'invariant' must precede the conclusion" "use one 'invariant'" \
    "'expects' must precede 'invariant'"
