#!/usr/bin/env bash
# SPEC: WORD-015, CLASS-003, CLASS-012, CONSTRUCT-056, CONSTRUCT-061
# TRUST.md TCB-OPERATOR-001, TCB-OBJ-014
#
# Member function forms (`fixtures/member_specifiers.cpp`,
# `fixtures/member_forms_cxx23.cpp`): ordinary declaration specifiers written
# after `verified` -- `static`, `inline`, `constexpr` -- before or after the
# return type, and a trailing return type after the qualifiers; a static
# member function called through its class, through an object and through the
# implicit object; and, in C++23, a static call operator
# and subscript called on an object, and member functions with an explicit
# object parameter taken by reference, by const reference and by value. In
# each standard the form exists in, each contract is proven with nothing
# unresolved and no assumption, the program prints what the contracts state,
# and the erased program, compiled by Clang alone, prints the same. Refusals
# are in negative/member_forms.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/member-forms.XXXXXX")

# check <fixture> <standard> <proven> <expected output> <runtime line...>: the
# fixture is proven at <standard>, prints <expected output>, and its runtime
# program keeps each <runtime line> as written.
check() {
    local fixture="$1" standard="$2" proven="$3" expected="$4" line output
    shift 4
    "$CPPL" "-std=$standard" "$FIXTURES/$fixture" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in "Function contracts proven: +$proven" 'Unresolved obligations: +0' 'Trusted external axioms: +0' \
        'Trust-dependent claims: +0' 'Unsafe-dependent claims: +0'; do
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

    # The runtime program is the source with its contracts blanked: every
    # specifier, operator and object parameter stands as written.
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

# quadruple(3) = 12, plus_one(4) = 5, same(5) = 5, doubled of 4 = 4 * 5,
# through_objects(2) = 2 * 6, summed(6) = 6 + 6, the cleared 9 and thrice(1);
# then the factor 4 and plus_two(5).
for standard in c++17 c++20 c++23 c++26; do
    check member_specifiers.cpp "$standard" 12 $'12 5 5 20 12 12 0 3\n4 7' \
        ' static unsigned twice\(unsigned x\)$' ' unsigned static thrice\(unsigned x\)$' \
        ' const static unsigned same\(unsigned x\)$' ' static unsigned sum\(unsigned a, unsigned b\)$' \
        ' inline unsigned quadruple\(unsigned x\)$' ' constexpr unsigned plus_one\(unsigned x\)$' \
        ' static void clear\(unsigned& out\)$' 'return s\.twice\(x\) \+ h\.scale\.thrice\(x\)' \
        ' auto get\(\) const -> unsigned$' ' static auto plus_two\(unsigned x\) -> unsigned$'
done

# Static operators and explicit object parameters are C++23: through_operators
# (3, 4) = 3 + 3 + 3 + 4 + 1 + 3 + 7 + 4 + 4, through_named(5) = 5 * 4 + 1 + 3,
# counted(6) = 10 + 16; then the 9 set through a pointer, tripled and 3 + 2 + 3.
for standard in c++23 c++26; do
    check member_forms_cxx23.cpp "$standard" 17 $'32 24 26\n9 27 8' \
        'static +unsigned operator\(\)\(unsigned x\)$' 'static +unsigned operator\[\]\(unsigned i\)$' \
        'return Twice\{\}\(x\) \+ Difference\{\}\(x \+ y, y\) \+ Successor\{\}\[y\]' \
        'void bump\(this Counter& self\)$' 'unsigned get\(this const Counter& self\)$' \
        'unsigned value\(this Counter self\)$' 'unsigned plus\(this Counter self, unsigned k\)$' \
        'return c\.plus\(2u\) \+ c\.doubled\(\);'
done

echo 'specifiers after verified, static members, static operators and explicit object parameters are proven, and the erased programs agree'
