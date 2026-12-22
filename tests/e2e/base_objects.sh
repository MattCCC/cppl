#!/usr/bin/env bash
# SPEC: CLASS-015, CLASS-021, CONSTRUCT-148, CONSTRUCT-150, COVERAGE-053
#
# Base subobjects as objects of their own (`fixtures/base_objects.cpp`): a callee
# handed a derived object as a base writes that base's members and no others, a
# virtual base shared by two bases is written through either, and a copy of a
# derived object into a base's class takes that base's members alone. In every
# standard that has aggregates with bases each contract is proven with nothing
# unresolved, the program runs as written, and the runtime program CPPL hands to
# Clang is the source with the contracts blanked. The refused half is in
# `negative/base_objects.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/base_objects.XXXXXX")

expected=$'1 5 3 4\n1 6 3 4\n15 18 10\n7 8 2\n6 3 3\n1 11 12 4\n11 12 11 11\n4 13'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/base_objects.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +23' '  partial correctness only: +0' 'Call preconditions proven: +1' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "base_objects ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    for claim in set_right write_second write_cast write_local copy_over across advance counted set_root set_lower \
        shared_root along_upper sliced assigned assign_base spare_of passed returned cast_value copied_twice \
        Square::sides asked kept; do
        if ! grep -qF "contract of $claim (" "$run/report"; then
            echo "base_objects ($standard) does not prove the contract of $claim" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'base_objects (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    for kept in '^struct Both : Left, Right \{$' '^    static_cast<Right&>\(both\) = right;$' '^    right = both;$' \
        '^    set_right\(static_cast<Right&>\(both\), value\);$'; do
        if ! grep -Eq "$kept" "$run/runtime.cpp"; then
            echo "the runtime program does not keep '$kept' ($standard)" >&2
            exit 1
        fi
    done
    if grep -Eq 'expects|ensures|[^[:alnum:]_]old\(' "$run/runtime.cpp"; then
        echo "a contract clause reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    if [ "$("$run/erased")" != "$output" ]; then
        echo "the erased program behaves differently ($standard)" >&2
        exit 1
    fi
done
