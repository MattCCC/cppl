#!/usr/bin/env bash
# SPEC: 12.9, 12.10, CONSTRUCT-015, CLASS-008, COVERAGE-053
#
# Reference locals to objects (`fixtures/object_references.cpp`): each is another
# name for the local, parameter, implicit object, member or element it is bound
# to, or, bound to a temporary, an object of its own. In each standard every
# contract is proven with nothing unresolved, the program runs as written, and
# the runtime program CPPL hands to Clang is the source with the contracts
# blanked. The refused half is in `negative/object_references.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/object_references.XXXXXX")

expected=$'8 9 3\n4 11 2 12\n13 14 30 16\n17 18 19 20\n21 22 23 24\n25 26\n27 27 3 28 30\n31 32'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/object_references.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +32' '  partial correctness only: +0' 'Call preconditions proven: +1' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "object_references ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    for claim in through_name through_object sibling read_member write_member own_parameter unwritten_parameter \
        chained listed_and_moved called copied in_loop element array_member standard_array from_call from_list \
        own_temporary copied_temporary decomposed captured Meter::reset Meter::level guarded refined Twice::Twice \
        constructed; do
        if ! grep -qF "contract of $claim (" "$run/report"; then
            echo "object_references ($standard) does not prove the contract of $claim" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'object_references (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    for kept in '^    Pair& pair = outer\.left;$' '^    const Pair& copy = Pair\(source\);$' \
        '^        Meter& self = \*this;$'; do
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
