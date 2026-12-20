#!/usr/bin/env bash
# SPEC: PURE-007, PURE-008, PURE-009, SPECEXPR-002, SPECEXPR-003, ARITH-010
#
# Verified pure functions whose contracts state preconditions, applied in
# other specifications (`fixtures/verified_pure_applications.cpp`, and
# `fixtures/verified_pure_explicit_object.cpp` in C++23): at namespace scope,
# as a static member, as a member reading its implicit object and as a member
# taking its object as an explicit parameter, in postconditions,
# preconditions, laws, a loop invariant, a refinement's predicate, a ghost's
# initializer, an argument a proof hands another and under the `?:` that selects one. In each standard the forms exist in, every contract
# and law is proven with nothing unresolved and no assumption, the program
# prints what the contracts state, and the erased program, compiled by Clang
# alone, prints the same. Refusals are in negative/verified_pure_applications.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/verified-pure-applications.XXXXXX")

# check <fixture> <standard> <contracts> <laws> <expected output> <runtime
# line...>: the fixture is proven at <standard>, prints <expected output>, and
# its runtime program keeps each <runtime line> as written.
check() {
    local fixture="$1" standard="$2" contracts="$3" laws="$4" expected="$5" line output
    shift 5
    "$CPPL" "-std=$standard" "$FIXTURES/$fixture" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in "Function contracts proven: +$contracts" "Laws proven: +$laws" 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Trust-dependent claims: +0' 'Unsafe-dependent claims: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "$fixture ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf '%s (%s) printed\n%s\nexpected\n%s\n' "$fixture" "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is the source with its contracts, laws and
    # refinement blanked: every function stands as written, without the
    # verification modifiers.
    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program of $fixture ($standard)" >&2
        exit 1
    fi
    for line in "$@"; do
        if ! grep -Eq "$line" "$run/runtime.cpp"; then
            echo "the runtime program of $fixture ($standard) lost '$line'" >&2
            exit 1
        fi
    done
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    if [ "$("$run/erased")" != "$output" ]; then
        echo "the erased program of $fixture behaves differently ($standard)" >&2
        exit 1
    fi
}

# twice(21) = 42, quadruple(5) = 20, use_twice(4) = 8, offset_by_five(100) =
# 105, ghost_twice(3) = 6, twice_or_zero(5000) = 0, through_precondition(9) =
# 9, metered of 7 = 14 + 70, counted_twice(6) = 12, small_half(9) = 4 and the
# advanced 7 = 15.
for standard in c++17 c++20 c++23 c++26; do
    # SPEC: PURE-001, PURE-005, PURE-007, ARITH-011, EQ-002, EQ-005, EQ-007
    check pure_local_definitions.cpp "$standard" 1 11 '3 13 1 3 7 4 1 0' \
        'if \(x <= 10u\)' 'y = y \+ 3u;' 'local = shifted\(local\);' 'return composed\(x\);'
    grep -Eq '^Proof declarations proven: +1$' "$run/report"
    if grep -Eq '\b(pure|law|proof|verified|transport|exact_cap)\b' "$run/runtime.cpp"; then
        exit 1
    fi
    check verified_pure_applications.cpp "$standard" 15 5 '42 20 8 105 6 0 9 84 12 4 15' \
        ' unsigned twice\(unsigned x\)$' ' unsigned quadruple\(unsigned x\)$' 'return twice\(twice\(x\)\);' \
        ' static unsigned scaled\(unsigned x\)$' ' unsigned doubled\(\) const$' '^using Small = unsigned; *$'
done

# Explicit object parameters are C++23: tripled of 5 = 15, use_gauge of 5 =
# 15 + 6.
for standard in c++23 c++26; do
    check verified_pure_explicit_object.cpp "$standard" 3 1 '15 21' \
        ' unsigned tripled\(this Gauge self\)$' ' unsigned raised\(this Gauge self, unsigned by\)$'
done

echo 'verified pure functions with preconditions are applied in specifications that owe them, and the erased programs agree'
