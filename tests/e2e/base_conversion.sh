#!/usr/bin/env bash
# SPEC: CLASS-015, CONSTRUCT-148, COVERAGE-053
#
# Derived-to-base conversion (`fixtures/base_conversion.cpp`): a class whose
# one non-virtual base holds only data has that base's members first among its
# own, so a base member is read and written through a derived object, and a
# derived object converts to a reference to its base, implicitly at an
# argument or by a cast, as its first members, read at the value it had beside
# a write of the same call that cannot reach it. In every supported standard
# each contract is proven with nothing unresolved, the program runs as written,
# and the runtime program CPPL hands to Clang is the source with the contracts
# blanked: every class keeps its base and every cast its spelling, and the
# program compiles as ordinary C++ on its own. The refused halves are in
# `negative/base_conversion.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/base_conversion.XXXXXX")

expected=$'2 7 3\n76 144 5\n35 6 33 10\n13 3 11'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/hidden_members.cpp" -o "$run/hidden" --cppl-trust-report \
        "--cppl-emit-projection=$run/hidden.ii" > "$run/hidden.report"
    for line in 'Function contracts proven: +5' '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0' '  relying on runtime checks: +0'; do
        grep -Eq "^$line\$" "$run/hidden.report"
    done
    "$run/hidden"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/hidden.ii" -o "$run/hidden-erased"
    "$run/hidden-erased"
    "$CPPL" "-std=$standard" "$FIXTURES/base_conversion.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +15' '  partial correctness only: +0' 'Call preconditions proven: +8' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "base_conversion ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    for claim in weigh span read_through write_through cast_through spanned built defaulted assigned add_into \
        totaled dynamic Built::doubled constructed base_call; do
        grep -q "contract of $claim (" "$run/report"
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'base_conversion (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is ordinary C++: no probe reaches it, and each class
    # keeps its base and each cast its spelling.
    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    for kept in '^struct Triple : Pair \{$' '^struct Quad : Triple \{$' \
        '^ +return weigh\(\(const Pair&\)quad\) \+ weigh\(static_cast<const Pair&>\(quad\)\);$'; do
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
