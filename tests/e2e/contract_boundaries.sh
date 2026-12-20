#!/usr/bin/env bash
# SPEC: CONTRACT-014, CONTRACT-016, CONTRACT-017, CONTRACT-019, CONTRACT-021, CONTRACT-022, CONTRACT-023
# SPEC: VERIFIED-007, VERIFIED-008, CLASS-018, CLASS-020, CLASS-043, ERASE-002
set -euo pipefail
CPPL=$1
FIXTURES=$2
WORK=$3
CLANG=$4
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/contract_boundaries.XXXXXX")
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/contract_boundaries.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for claim in preserve via_call choose normalized quantified specialized exceptional Meter::reset pointers side_of different identical scoped intermediate; do
        grep -Fq "contract of $claim (" "$run/report"
    done
    for line in 'Unresolved obligations' 'Trusted external axioms' 'Unsafe regions'; do
        grep -Eq "^$line: +0$" "$run/report"
    done
    if grep -Eq '__cppl_|(expects|ensures|invariant) *\(' "$run/runtime.cpp"; then
        echo "contract left in erased program" >&2
        exit 1
    fi
    grep -Fq 'unsigned invariant' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    for program in program erased; do
        output=$("$run/$program")
        test "$output" = '0 8 2 3 0 7 4 9 0 1 5 4'
    done
done

# The importing unit uses the explicit expansion and renamed parameters.
units=$FIXTURES/invariant_units
"$CPPL" -std=c++20 -c "$units/provider.cpp" -o "$run/provider.o" "--cppl-emit-interface=$run/provider.cppli"
"$CPPL" -std=c++20 -c "$units/client.cpp" -o "$run/client.o" "--cppl-import-interface=$run/provider.cppli" \
    --cppl-trust-report > "$run/client.report"
grep -Fq 'contract of client (' "$run/client.report"
"$CLANG" "$run/client.o" "$run/provider.o" -o "$run/client"
"$run/client"
if "$CPPL" -std=c++20 -c "$FIXTURES/negative/invariant_unit_conflict.cpp" -o "$run/conflict.o" "--cppl-import-interface=$run/provider.cppli" \
    > "$run/conflict.log" 2>&1 || test -e "$run/conflict.o"; then
    echo "a different invariant reused the interface" >&2
    exit 1
fi
if ! grep -Fq "the contract this translation unit declares for 'adjust' is not the one" "$run/conflict.log"; then
    cat "$run/conflict.log" >&2
    exit 1
fi
