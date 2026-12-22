#!/usr/bin/env bash
# SPEC: EXPR-002, EXPR-020, COVERAGE-040
#
# Braced lists, `switch` and `do` conditions, forward `goto` and entry values
# under quantifiers, the accepted side of the attack (SPEC.md EXPR-002,
# EXPR-020, C.11, CONTRACT-009): the true counterpart of each false claim in
# `negative/control_effects_adversarial.sh` -- an element read before a later
# element's effect through a call, a reference, an alias, a selection, a nested
# list, a `bool` and an enumeration; fall-through, a nested switch and a do-while
# whose every test has an effect; a join of three paths, a jump past an
# unread declaration and out of a block -- each proven with nothing unresolved
# in C++17 and C++20.
#
# Then the program checks every contract against what it computes at every
# input its precondition admits, and the erased program, compiled by Clang
# alone with its unsequenced-access warning an error and at -O2, computes the
# same values.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/control-effects-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

cat > "$run/accepted.cpp" <<'CPP'
#include <cstdio>

struct P {
    unsigned a;
    unsigned b;
};

struct T3 {
    unsigned a;
    unsigned b;
    unsigned c;
};

struct H {
    P p;
    unsigned c;
};

enum class E : unsigned { zero, one };

struct EP {
    E e;
    unsigned v;
};

struct Q {
    bool f;
    unsigned v;
};

verified unsigned id(unsigned v)
    ensures (result == v)
{
    return v;
}

// Each element before a later element's effect is the value it held there.
verified unsigned inner_effect(unsigned x)
    expects (x < 10u)
    ensures (result == x * 10100u + x + 1u)
{
    H h{{x, x++}, x};
    return h.p.a * 10000u + h.p.b * 100u + h.c;
}

verified unsigned call_element(unsigned x)
    expects (x < 10u)
    ensures (result == x * 101u)
{
    P p{id(x), x++};
    return p.a * 100u + p.b;
}

verified unsigned reference_element(unsigned x)
    expects (x < 10u)
    ensures (result == x * 101u)
{
    unsigned& r = x;
    P p{r, x++};
    return p.a * 100u + p.b;
}

verified unsigned reference_increment(unsigned x)
    expects (x < 10u)
    ensures (result == x * 101u + x + 1u)
{
    unsigned& r = x;
    P p{x, r++};
    return p.a * 100u + p.b + x;
}

verified unsigned element_alias(unsigned x)
    expects (x < 10u)
    ensures (result == x * 101u)
{
    unsigned arr[2] = {x, 0u};
    unsigned& r = arr[0];
    P p{r, arr[0]++};
    return p.a * 100u + p.b;
}

verified unsigned conditional_element(unsigned x)
    expects (x < 10u)
    ensures (result == (x > 5u ? x : 0u) * 100u + x)
{
    P p{x > 5u ? x : 0u, x++};
    return p.a * 100u + p.b;
}

verified unsigned conditional_element_after(unsigned x)
    expects (x < 10u)
    ensures (result == x * 100u + (x + 1u > 5u ? x + 1u : 0u))
{
    P p{x++, x > 5u ? x : 0u};
    return p.a * 100u + p.b;
}

verified unsigned three_elements(unsigned x)
    expects (x < 10u)
    ensures (result == x * 10100u + x + 1u)
{
    T3 t{x, x++, x};
    return t.a * 10000u + t.b * 100u + t.c;
}

verified unsigned bool_element(unsigned x)
    expects (x < 10u)
    ensures (result == (x > 3u ? 100u : 0u) + x)
{
    Q q{x > 3u, x++};
    return (q.f ? 100u : 0u) + q.v;
}

verified unsigned enum_element(unsigned x)
    expects (x < 10u)
    ensures (result == (x > 3u ? 100u : 0u) + x)
{
    E e = x > 3u ? E::one : E::zero;
    EP q{e, x++};
    return (q.e == E::one ? 100u : 0u) + q.v;
}

verified unsigned unevaluated_list(unsigned x)
    expects (x < 10u)
    ensures (result == x)
{
    unsigned s = sizeof(P{x, x++});
    return x + 0u * s;
}

verified unsigned two_lists(unsigned x)
    expects (x < 10u)
    ensures (result == x * 1100u + (x + 1u) * 11u)
{
    P p{x, x++};
    P q{x, x++};
    return p.a * 1000u + p.b * 100u + q.a * 10u + q.b;
}

verified unsigned copied_list(unsigned x)
    expects (x < 10u)
    ensures (result == x * 100u + x + 1u)
{
    P p{x, x++};
    P q = p;
    q.a = q.a + 1u;
    return p.a * 100u + q.a;
}

// A switch compares the value its condition yields, after its effects, and
// a case falls through into the next.
verified unsigned fell_through(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 0u ? 1u : x == 1u ? 112u : x == 2u ? 100u : (x + 1u) * 1000u))
{
    unsigned r = 0u;
    switch (x++) {
        case 0u:
            r = x;
            break;
        case 1u:
            r = x + 10u;
            [[fallthrough]];
        case 2u:
            r = r + 100u;
            break;
        default:
            r = x * 1000u;
            break;
    }
    return r;
}

verified unsigned nested_switch(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 1u ? 3u : x + 1u))
{
    unsigned r = 0u;
    switch (x++) {
        case 1u:
            switch (x++) {
                case 2u:
                    r = x;
                    break;
                default:
                    r = 50u;
                    break;
            }
            break;
        default:
            r = x;
            break;
    }
    return r;
}

verified unsigned compound_condition(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 2u ? 40u : x + 2u))
{
    unsigned y = x;
    switch (y += 2u) {
        case 4u:
            return y * 10u;
        default:
            return y;
    }
}

verified unsigned comma_condition(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 0u ? 101u : x + 1u))
{
    unsigned y = 0u;
    switch ((y = x + 1u, y * 2u)) {
        case 2u:
            return y + 100u;
        default:
            return y;
    }
}

verified unsigned switched_goto(unsigned x)
    expects (x < 10u)
    ensures (result == (x == 0u ? 1u : 50u))
{
    switch (x++) {
        case 0u:
            goto out;
        default:
            break;
    }
    x = 50u;
out:
    return x;
}

// A do-while runs its condition's effects at every test, the last included.
verified unsigned comma_test(unsigned x)
    expects (x < 10u)
    ensures (result == (x + 1u) * 100u + 4294967295u)
{
    unsigned k = x;
    unsigned n = 0u;
    do
        invariant (k <= x && n + k == x)
        decreases (k)
    {
    } while ((n++, k--) > 0u);
    return n * 100u + k;
}

// After a label, what holds on each path into it.
verified unsigned joined(unsigned x)
    expects (x < 10u)
    ensures (result == (x < 3u ? 11u : x < 6u ? 20u : 30u))
{
    unsigned r = 0u;
    if (x < 3u) {
        r = 1u;
        goto join;
    }
    if (x < 6u) {
        r = 2u;
        goto join;
    }
    r = 3u;
join:
    return r * 10u + (x < 3u ? 1u : 0u);
}

// A jump past a declaration with no initializer, of a local not read after.
verified unsigned skipped_unread(unsigned x)
    expects (x < 10u)
    ensures (result == (x > 5u ? x : x + 4u))
{
    unsigned r = x;
    if (x > 5u) {
        goto skip;
    }
wrap:
    unsigned z;
    z = 4u;
    r = r + z;
skip:
    return r;
}

// A jump out of a block reads the outer local the block did not reach.
verified unsigned left_block(unsigned x)
    expects (x < 10u)
    ensures (result == (x > 5u ? 1u : 4u))
{
    unsigned z = 1u;
    {
        if (x > 5u) {
            goto skip;
        }
        unsigned y = 4u;
        z = y;
    }
skip:
    return z;
}

// Entry values under quantifiers, in a void postcondition and beside a
// result.
verified void bumped(unsigned& a)
    expects (a < 100u)
    ensures (forall (unsigned i) { forall (unsigned j) { j == a && i == old(a) ==> j == i + 1u } } &&
             exists (unsigned k) { k == old(a) && a == k + 1u })
{
    a = a + 1u;
}

verified unsigned taken(unsigned& a)
    expects (a < 100u)
    ensures (forall (unsigned i) { forall (unsigned j) { i == result && j == a ==> i == j + 9u } } &&
             forall (unsigned k) { k == result ==> k == old(a) + 10u })
{
    unsigned v = a;
    a = a + 1u;
    return v + 10u;
}

unsigned failures = 0u;
unsigned long long digest = 0u;

void check(const char* name, unsigned input, unsigned value, bool holds) {
    digest = digest * 1000003u + value;
    if (!holds) {
        std::printf("%s(%u) returned %u, against its contract\n", name, input, value);
        ++failures;
    }
}

int main() {
    for (unsigned x = 0u; x < 10u; ++x) {
        check("inner_effect", x, inner_effect(x), inner_effect(x) == x * 10100u + x + 1u);
        check("call_element", x, call_element(x), call_element(x) == x * 101u);
        check("reference_element", x, reference_element(x), reference_element(x) == x * 101u);
        check("reference_increment", x, reference_increment(x), reference_increment(x) == x * 101u + x + 1u);
        check("element_alias", x, element_alias(x), element_alias(x) == x * 101u);
        check("conditional_element", x, conditional_element(x),
              conditional_element(x) == (x > 5u ? x : 0u) * 100u + x);
        check("conditional_element_after", x, conditional_element_after(x),
              conditional_element_after(x) == x * 100u + (x + 1u > 5u ? x + 1u : 0u));
        check("three_elements", x, three_elements(x), three_elements(x) == x * 10100u + x + 1u);
        check("bool_element", x, bool_element(x), bool_element(x) == (x > 3u ? 100u : 0u) + x);
        check("enum_element", x, enum_element(x), enum_element(x) == (x > 3u ? 100u : 0u) + x);
        check("unevaluated_list", x, unevaluated_list(x), unevaluated_list(x) == x);
        check("two_lists", x, two_lists(x), two_lists(x) == x * 1100u + (x + 1u) * 11u);
        check("copied_list", x, copied_list(x), copied_list(x) == x * 100u + x + 1u);
        check("fell_through", x, fell_through(x),
              fell_through(x) == (x == 0u ? 1u : x == 1u ? 112u : x == 2u ? 100u : (x + 1u) * 1000u));
        check("nested_switch", x, nested_switch(x), nested_switch(x) == (x == 1u ? 3u : x + 1u));
        check("compound_condition", x, compound_condition(x), compound_condition(x) == (x == 2u ? 40u : x + 2u));
        check("comma_condition", x, comma_condition(x), comma_condition(x) == (x == 0u ? 101u : x + 1u));
        check("switched_goto", x, switched_goto(x), switched_goto(x) == (x == 0u ? 1u : 50u));
        check("comma_test", x, comma_test(x), comma_test(x) == (x + 1u) * 100u + 4294967295u);
        check("joined", x, joined(x), joined(x) == (x < 3u ? 11u : x < 6u ? 20u : 30u));
        check("skipped_unread", x, skipped_unread(x), skipped_unread(x) == (x > 5u ? x : x + 4u));
        check("left_block", x, left_block(x), left_block(x) == (x > 5u ? 1u : 4u));
        unsigned a = x;
        bumped(a);
        check("bumped", x, a, a == x + 1u);
        unsigned b = x;
        const unsigned r = taken(b);
        check("taken", x, r, r == x + 10u && b == x + 1u);
    }
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
CPP

for standard in c++17 c++20; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$run/accepted.cpp" -o "$run/verified.$standard" --cppl-trust-report \
        "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" 2> "$run/verify.$standard.log" ||
        fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    # SPEC: EXPR-002, EXPR-020, EDGECASE-089
    for line in '^Function contracts proven: +25$' '^Unresolved obligations: +0$' '^Contracts holding vacuously: 0$' \
        '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 10932211183327141691" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror=unsequenced -O2 \
        "$run/runtime.$standard.cpp" -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'braced lists, switch and do conditions, forward jumps and entry values compute what their contracts state'
