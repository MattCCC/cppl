#!/usr/bin/env bash
# SPEC: CLASS-015, CONSTRUCT-150, CONSTRUCT-151, COVERAGE-053, COVERAGE-054
#
# Multiple and virtual inheritance (`fixtures/multiple_inheritance.cpp`): a
# class whose bases each hold only data, none a base subobject of it twice,
# holds every base's members as its own, each virtual base's once and first,
# then each other base's in the order Clang lays them out, then its own. A
# member of any base is read and written through a derived object, by its
# member functions and constructors too; a derived object converts to a
# reference to any base; an aggregate initializer gives each base braces of its
# own and value-initializes a base it leaves out; a class with a virtual base is
# value-initialized and copied; and the shared base of a diamond, written along
# one path, is read along the other. In every standard that has aggregates
# with bases each contract is proven with nothing unresolved, the program runs
# as written, and the runtime program CPPL hands to Clang is the source with
# the contracts blanked: every class keeps its bases, and the program compiles
# as ordinary C++ on its own. The refused halves are in
# `negative/multiple_inheritance.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/multiple_inheritance.XXXXXX")

expected=$'9 4 7 10 6 13\n10 18 11\n9 9 9\n11 4 14'

# Independent nonvirtual copies. Check the branch in a projection, a
# write, a conversion and a whole-object postcondition. Unused scalar
# members may still be uninitialized.
printf '%s\n' 'struct Base { unsigned value = 1u; };
struct A : Base {};
struct B : Base {};
struct D : A, B {};
verified unsigned disjoint() ensures(result == 1u) {
    D o;
    o.A::value = 5u;
    return o.B::value;
}
verified unsigned distinct(unsigned i, unsigned j) ensures(result == j) {
    D d{{{i}}, {{j}}};
    return d.B::value;
}
verified unsigned projected(D d) ensures(result == d.B::value) {
    return d.B::value;
}
verified unsigned first(D d) ensures(result == d.A::value) {
    return d.A::value;
}
verified unsigned through_branch(const B& branch) ensures(result == branch.value) {
    return branch.value;
}
verified unsigned handed() ensures(result == 8u) {
    D o;
    o.A::value = 3u;
    o.B::value = 8u;
    return through_branch(o);
}
int main() {
    D d{{{9u}},{{2u}}};
    return disjoint() == 1u && distinct(1u,2u) == 2u && projected(d) == 2u && first(d) == 9u && handed() == 8u ? 0 : 1;
}' > "$run/branches.cpp"
printf '%s\n' 'struct Pair { unsigned one; unsigned two; };
struct L : Pair {};
struct C : Pair {};
struct R : Pair {};
struct All : L, C, R {};
verified unsigned third(unsigned i) ensures(result == i) {
    All o;
    o.R::two = i;
    o.C::two = 2u;
    o.L::two = 3u;
    return o.R::two;
}
verified unsigned middle() ensures(result == 4u) {
    All o{{{1u,2u}},{{3u,4u}},{{5u,6u}}};
    return o.C::two;
}
verified void change(All& o)
    ensures(o.L::two == old(o.L::two) && o.C::one == 8u && o.R::one == old(o.R::one)) {
    o.C::one = 8u;
}
int main() {
    All o{{{1u,2u}},{{3u,4u}},{{5u,6u}}};
    change(o);
    return third(9u) == 9u && middle() == 4u && o.C::one == 8u && o.L::two == 2u && o.R::one == 5u ? 0 : 1;
}' > "$run/wide.cpp"

for standard in c++17 c++20 c++23 c++26; do
    for source in branches wide; do
        claims=6
        if [[ $source == wide ]]; then claims=3; fi
        "$CPPL" "-std=$standard" "$run/$source.cpp" -o "$run/checked" \
            --cppl-trust-report "--cppl-emit-projection=$run/erased.cpp" > "$run/$source.report"
        grep -Eq "^Assumption-free claims: +$claims$" "$run/$source.report"
        grep -Eq '^Unresolved obligations: +0$' "$run/$source.report"
        "$run/checked"
        "$CLANG" "-std=$standard" -x c++-cpp-output "$run/erased.cpp" -o "$run/erased"
        "$run/erased"
    done

    "$CPPL" "-std=$standard" "$FIXTURES/multiple_inheritance.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +22' '  partial correctness only: +0' 'Call preconditions proven: +3' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "multiple_inheritance ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    for claim in Both::get_right Both::set_left left_of right_of both_sides second_cast built partly written \
        Meter::Meter metered Diamond::set_root root_up root_down shared_root fresh \
        Right::get_spare Started::Started started second_call dispatched; do
        if ! grep -q "contract of $claim (" "$run/report"; then
            echo "multiple_inheritance ($standard) does not prove the contract of $claim" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'multiple_inheritance (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is ordinary C++: no probe reaches it, and each class
    # keeps its bases, a virtual base its keyword.
    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    for kept in '^struct Both : Left, Right \{$' '^struct Dispatched : Left, Right \{$' '^struct Meter : Tagged, Right \{$' \
        '^struct Upper : virtual Root \{$' '^struct Lower : virtual Root \{$' '^struct Diamond : Upper, Lower \{$' \
        '^    const Diamond blank = Diamond\(\);$'; do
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
