#!/usr/bin/env bash
# SPEC: COVERAGE-014
# What an integer cast to an enumeration cannot let through (SPEC.md ARITH-008,
# 20.1).
#
# A cast to a scoped enumeration is the conversion to its underlying type: a
# signed one owes that the value fits, and an unsigned one reduces it. A cast
# to an unscoped enumeration without a fixed underlying type owes that the
# value is one of the enumeration's. The accepted twins are in
# `fixtures/enum_casts.cpp`, driven by `e2e/enum_casts.sh`, and
# `fixtures/unscoped_enumerations.cpp`, driven by
# `e2e/unscoped_enumerations.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/enum-casts.XXXXXX")

refuse() {
    local name="$1"
    shift
    local status=0
    "$CPPL" "-std=$standard" --cppl-trust-report -c "$FIXTURES/$name.cpp" -o "$run/$name.o" > "$run/$name.log" 2>&1 ||
        status=$?
    if [ "$status" -eq 0 ] || [ -e "$run/$name.o" ]; then
        echo "$name was accepted in $standard" >&2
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
}

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: ARITH-008, ARITH-012, DECLCOVER-008
    refuse enum_cast_unfit \
        "note: the destination requires a value in the range -2147483648 to 2147483647" \
        "enum_cast_unfit.cpp:9:12: error [kernel-rejection]: an operation in verified function 'level_of' is not shown to have defined behavior: unrepresentable conversion: 'raw' of type 'long long' is not shown to be a value of 'Level', to which it is cast"
    refuse enum_cast_wrong \
        "enum_cast_wrong.cpp:10:12: error [proof-failure]: verified function 'reduced' does not satisfy its contract"
    # SPEC: ARITH-008
    refuse enum_cast_unscoped \
        "enum_cast_unscoped.cpp:12:12: error [kernel-rejection]: an operation in verified function 'phase_of' is not shown to have defined behavior: unrepresentable enumeration value: 'code' of type 'int' is not shown to be a value of 'Phase', whose values are 0 to 3"
done
echo 'integer casts to enumerations refused at every boundary'
