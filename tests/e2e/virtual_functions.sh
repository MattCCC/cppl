#!/usr/bin/env bash
# SPEC: CONTRACT-014, CLASS-006, CLASS-013, CLASS-016, CLASS-017, CONTRACTCOMP-009
# SPEC: BOUNDARYEX-007, CORPUS-031, CONSTRUCT-059, CONSTRUCT-146, CONSTRUCT-147
#
# Verified virtual functions (`fixtures/virtual_functions.cpp`), and virtual
# operators called as operators (`fixtures/virtual_operators.cpp`): each is
# verified against its own contract, each override is checked substitutable
# for the function it overrides, and a call through a base is verified from
# the base's contract. In every supported standard each contract is proven with
# nothing unresolved, the program runs as written, and the runtime program CPPL
# hands to Clang is the source with the contracts blanked: every class keeps its
# virtual functions, `override`, `final` and pure-specifiers, and it compiles as
# ordinary C++ on its own. The refused halves are in
# `negative/virtual_functions.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/virtual-functions.XXXXXX")

expected=$'3 4 4\n5 6\n4 4\n4 4 5\n7 9\n1 0 6 0\n7 0'
operators=$'5 6 6 7\n7 9 10 12\n3 7 9\n21 10 1 12\n13 13'

# SPEC: CLASS-021, TERMINATION-005, TERMINATION-007
cat > "$run/ranked.cpp" <<'CPP'
namespace {
struct Ranked {
    virtual ~Ranked() = default;
    virtual verified unsigned down(unsigned n, unsigned k) const
        expects (k <= n)
        ensures (result == 0u)
        decreases (@N(n), n) = 0;
};
struct Concrete final : Ranked {
    verified unsigned down(unsigned n, unsigned k) const override
        expects (k <= n)
        ensures (result == 0u)
        decreases (n, @N(k))
    {
        if (k == 0u) { return 0u; }
        return down(n, k - 1u);
    }
};
verified unsigned through(const Ranked& object, unsigned n, unsigned k)
    expects (k <= n)
    ensures (result == 0u)
    decreases (n, n)
{
    return object.down(n, k);
}
}
int main() {
    Concrete c;
    return through(c, 0u, 0u) == 0u && through(c, 5u, 5u) == 0u && through(c, 9u, 3u) == 0u ? 0 : 1;
}
CPP
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/empty_dispatch.cpp" -o "$run/empty" --cppl-trust-report \
        "--cppl-emit-projection=$run/empty.ii" > "$run/empty.report"
    for line in 'Function contracts proven: +4' '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0' '  relying on runtime checks: +0'; do
        grep -Eq "^$line\$" "$run/empty.report"
    done
    "$run/empty"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/empty.ii" -o "$run/empty-erased"
    "$run/empty-erased"
    "$CPPL" "-std=$standard" "$run/ranked.cpp" -o "$run/ranked" --cppl-trust-report \
        "--cppl-emit-projection=$run/ranked.ii" > "$run/ranked.report"
    grep -Eq '^Recursive call measures proven: +1$' "$run/ranked.report"
    grep -Eq '^  partial correctness only: +0$' "$run/ranked.report"
    "$run/ranked"
    if grep -Eq 'decreases|@N' "$run/ranked.ii"; then exit 1; fi
    # SPEC: CLASS-004, CLASS-005, CLASS-015, CLASS-016, CLASS-017, CLASS-019, CLASS-020, CLASS-021
    # SPEC: CONTRACT-011, CONTRACT-012, CONTRACT-014
    # Polymorphic bases with members, constructors and virtual destructors, and
    # virtual calls on objects whose dynamic type is shown.
    "$CPPL" "-std=$standard" "$FIXTURES/polymorphic_bases.cpp" -o "$run/bases" \
        --cppl-trust-report "--cppl-emit-projection=$run/bases.ii" > "$run/bases.report"
    for line in 'Function contracts proven: +22' '  partial correctness only: +0' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/bases.report"; then
            echo "polymorphic_bases ($standard) does not report '$line'" >&2
            cat "$run/bases.report" >&2
            exit 1
        fi
    done
    test "$("$run/bases")" = $'16 4 7 10\n10 11'
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/bases.ii" -o "$run/bases-erased"
    test "$("$run/bases-erased")" = $'16 4 7 10\n10 11'
    # SPEC: CONTRACT-014, CLASS-006, CLASS-016, CLASS-017, CLASS-020, CLASS-021, BOUNDARYEX-007
    # Virtual operators called as operators, and operators nothing dispatches.
    # A static call operator and a subscript with two indices begin with C++23.
    contracts=20 calls=10
    case "$standard" in c++23 | c++26) contracts=22 calls=11 ;; esac
    "$CPPL" "-std=$standard" "$FIXTURES/virtual_operators.cpp" -o "$run/operators" \
        --cppl-trust-report "--cppl-emit-projection=$run/operators.ii" > "$run/operators.report"
    for line in "Function contracts proven: +$contracts" '  partial correctness only: +0' \
        "Call preconditions proven: +$calls" 'Unresolved obligations: +0' 'Trusted external axioms: +0' \
        'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/operators.report"; then
            echo "virtual_operators ($standard) does not report '$line'" >&2
            cat "$run/operators.report" >&2
            exit 1
        fi
    done
    test "$("$run/operators")" = "$operators"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/operators.ii" -o "$run/operators-erased"
    test "$("$run/operators-erased")" = "$operators"
    "$CPPL" "-std=$standard" "$FIXTURES/virtual_functions.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +28' '  partial correctness only: +0' 'Call preconditions proven: +4' \
        'Recursive call measures proven: +1' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "virtual_functions ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    # Every function with a body is a claim of its own, named by its class; an
    # abstract function has no body, so its contract is a statement its
    # overrides are checked against and no claim.
    for claim in Triangle::sides Square::sides Cube::sides Meter::reading Exact::reading Polygon::corners \
        through_reference through_pointer through_polygon qualified through_final Sealed::code Settled::code Counter::bump \
        Stalled::bump bumped Cached::value Direct::value cached_value Measured::down Stepping::down counted_down Level::settle \
        Sinking::settle level_after; do
        grep -q "contract of $claim (" "$run/report"
    done
    if grep -Eq 'contract of (Shape|Polygon)::sides' "$run/report"; then
        echo "an abstract function is reported as a proven claim ($standard)" >&2
        exit 1
    fi

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'virtual_functions (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is ordinary C++: no probe reaches it, every virtual
    # function stands as written, and it compiles on its own.
    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    # A pure-specifier stays after the blanked clause, on the line it was written.
    grep -Eq '^ *virtual +unsigned sides\(\) const$' "$run/runtime.cpp"
    grep -Eq '^ *unsigned sides\(\) const override$' "$run/runtime.cpp"
    test "$(grep -Ec '^ += 0;$' "$run/runtime.cpp")" = 2
    grep -Eq '^ *virtual +unsigned code\(\) const final$' "$run/runtime.cpp"
    grep -q '^struct Triangle final : Shape {' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    if [ "$("$run/erased")" != "$output" ]; then
        echo "the erased program behaves differently ($standard)" >&2
        exit 1
    fi
done
