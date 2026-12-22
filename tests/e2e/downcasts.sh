#!/usr/bin/env bash
# SPEC: CLASS-015, CONSTRUCT-065, CONSTRUCT-149, DEFINEDBEHAVIOR-017
#
# Downcasts (`fixtures/downcasts.cpp`): a cast of a base to a reference to a
# class derived from it, where the object it converts, beneath its conversions
# to bases, is of that class or of one deriving from it -- a local, a parameter,
# a member or an object a reference names -- designates that object or its
# subobject of the class cast to; a dynamic_cast to a reference to a base is
# the conversion to the base. In every standard that has aggregates with bases
# each contract is proven with nothing unresolved, the program runs as
# written, and the runtime program CPPL hands to Clang is the source with the
# contracts blanked: every cast keeps its spelling, and the program compiles as
# ordinary C++ on its own. The refused halves are in `negative/downcasts.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/downcasts.XXXXXX")

expected=$'7 2 5 2 3 1\n9'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/downcasts.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +7' '  partial correctness only: +0' 'Call preconditions proven: +0' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "downcasts ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    for claim in from_local from_parameter from_member from_reference c_style dynamic_up dynamic_polymorphic; do
        if ! grep -q "contract of $claim (" "$run/report"; then
            echo "downcasts ($standard) does not prove the contract of $claim" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'downcasts (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is ordinary C++: no probe reaches it, and each cast
    # keeps its spelling.
    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    for kept in '^ +return static_cast<const Derived&>\(static_cast<const Base&>\(holder\.held\)\)\.extra;$' \
        '^ +return \(\(const Further&\)\(const Base&\)further\)\.more;$' \
        '^ +return dynamic_cast<const Base&>\(further\)\.tag;$'; do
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
