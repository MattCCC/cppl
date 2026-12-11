#!/usr/bin/env bash
# Side effects inside expressions, the accepted side of the attack (SPEC.md
# EXPR-002, EXPR-020, ERASE-003): the true counterpart of each false claim in
# `negative/nested_effects_adversarial.sh` -- both operands written, a comma
# statement, an unevaluated operand, a `bool` and an `unsigned char` assigned,
# an argument's old value, a condition, an else-if chain, and loop heads that
# write what they test, left by `break` and `continue` -- each proven with
# nothing unresolved in C++14, C++17 and C++20.
#
# Then the program checks every contract against what it computes, at every
# input its precondition admits up to a bound, and the erased program, compiled
# by Clang alone with its unsequenced-access warning an error and at -O2, where
# the optimizer would exploit any undefined order, computes the same values.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/nested-effects-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

cat > "$run/accepted.cpp" <<'CPP'
#include <cstdio>

// Each contract is the value C++ computes; main checks it at every input the
// precondition admits up to a bound, and prints what each returned.
verified unsigned both_operands(unsigned x, unsigned y)
    expects (x < 1000u && y < 1000u)
    ensures (result == x + 1u + y + 1u + x)
{
    unsigned a = x;
    unsigned b = y;
    unsigned z = a++ + ++b;
    return z + a;
}

verified unsigned comma_chain(unsigned x)
    expects (x < 1000u)
    ensures (result == 3u * x + 5u)
{
    unsigned a = x;
    unsigned z = (a++, a++, a + a + a - 2u * x);
    return z + a + 3u * x - x - 3u - x;
}

verified unsigned chained_compound(unsigned x)
    expects (x < 1000u)
    ensures (result == x + 5u)
{
    unsigned a = x;
    unsigned b = 0u;
    unsigned c = 0u;
    c = (b = (a += 5u));
    return c + 0u * b;
}

verified unsigned indices(unsigned i)
    expects (i < 3u)
    ensures (result == i + 2u)
{
    unsigned a[5] = {0u, 0u, 0u, 0u, 0u};
    unsigned j = i;
    a[j++] = 7u;
    a[j++] = 8u;
    return j;
}

verified unsigned comma_statement(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x + y + 2u)
{
    x++, y++;
    return x + y;
}

verified unsigned unevaluated(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned s = sizeof(x++);
    return x + 0u * s;
}

verified unsigned to_bool(unsigned x)
    ensures (result == 1u)
{
    bool b = false;
    unsigned y = (b = 5u);
    return y + 0u * x;
}

verified unsigned comma_value(unsigned x)
    ensures (result == 2u)
{
    unsigned v = 0u;
    unsigned y = (v = 1u, v + 1u);
    return y + 0u * x;
}

verified unsigned chained_narrowing(unsigned x)
    ensures (result == 44u)
{
    unsigned char c = 0u;
    unsigned u = 0u;
    u = c = 300u;
    return u + 0u * x;
}

verified unsigned same(unsigned v)
    ensures (result == v)
{
    return v;
}

verified unsigned argument_value(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    return same(x++);
}

verified unsigned old_value_condition(unsigned x)
    expects (x < 100u)
    ensures (result <= 10u)
{
    if (x++ < 10u) {
        return x;
    }
    return 0u;
}

verified unsigned else_if_chain(unsigned x)
    expects (x < 100u)
    ensures (result == (x > 50u ? x + 1u : x + 2u))
{
    if (x++ > 50u) {
        return x;
    } else if (x++ > 20u) {
        return x;
    }
    return x;
}

verified unsigned assigned_condition(unsigned x)
    ensures (result == 0u)
{
    if ((x = 0u)) {
        return 1u;
    }
    return 0u;
}

verified unsigned tested_assignment(unsigned x)
    expects (x < 1000u)
    ensures (result == x + 2u)
{
    unsigned a = x;
    if ((a = a + 1u) > 2000u) {
        return 0u;
    }
    return ++a;
}

verified unsigned comma_initializer(unsigned x)
    expects (x < 1000u)
    ensures (result == 2u * x + 1u)
{
    unsigned a = x;
    unsigned b = (a++, a + x);
    return b;
}

verified unsigned countdown_steps(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned steps = 0u;
    unsigned k = n;
    while (k-- > 0u)
        invariant (steps + k == n && k <= n)
        decreases (k)
    {
        ++steps;
    }
    return steps;
}

verified unsigned countdown_left(unsigned n)
    expects (n < 100u)
    ensures (result == 4294967295u)
{
    unsigned steps = 0u;
    unsigned k = n;
    while (k-- > 0u)
        invariant (steps + k == n && k <= n)
        decreases (k)
    {
        ++steps;
    }
    return k;
}

verified unsigned skipped_test(unsigned n)
    expects (n < 50u)
    ensures (result == (n >= 3u ? n - 1u : n))
{
    unsigned hits = 0u;
    unsigned i = 0u;
    for (; i++ < n;)
        invariant (i <= n && hits == (i >= 3u ? i - 1u : i))
        decreases (n - i)
    {
        if (i == 3u) {
            continue;
        }
        ++hits;
    }
    return hits;
}

verified unsigned tested_last(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    unsigned seen = 0u;
    for (; (seen = i) < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
    }
    return seen;
}

verified unsigned counted_increment(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned y = 0u;
    unsigned i = 0u;
    for (; i < n; i = (y++, i + 1u))
        invariant (i == y && i <= n)
        decreases (n - i)
    {
    }
    return y;
}

verified unsigned broken_out(unsigned n)
    expects (n < 50u && n > 0u)
    ensures (result == n + 1u)
{
    unsigned i = 0u;
    while (i++ < 100u)
        invariant (i < n)
        decreases (100u - i)
    {
        if (i == n) {
            break;
        }
    }
    return i + 1u;
}

verified unsigned nested_heads(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    unsigned i = 0u;
    unsigned total = 0u;
    while (i++ < n)
        invariant (i <= n && total == i)
        decreases (n - i)
    {
        unsigned j = 0u;
        while (j++ < 1u)
            invariant (j <= 1u && total == i - 1u + j)
            decreases (1u - j)
        {
            ++total;
        }
    }
    return total;
}

verified unsigned prefix_countdown(unsigned n)
    expects (n < 50u && n > 0u)
    ensures (result == n - 1u)
{
    unsigned k = n;
    unsigned steps = 0u;
    while (--k > 0u)
        invariant (k + steps == n && k >= 1u && k <= n)
        decreases (k)
    {
        ++steps;
    }
    return steps;
}

verified unsigned five(unsigned v)
    expects (v == 5u)
    ensures (result == v)
{
    return v;
}

verified unsigned old_argument(unsigned x)
    expects (x == 5u)
    ensures (result == 5u)
{
    return five(x++);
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
    for (unsigned x = 0u; x < 100u; ++x) {
        for (unsigned y = 0u; y < 4u; ++y) {
            check("both_operands", x, both_operands(x, y), both_operands(x, y) == x + 1u + y + 1u + x);
            check("comma_statement", x, comma_statement(x, y), comma_statement(x, y) == x + y + 2u);
        }
        check("comma_chain", x, comma_chain(x), comma_chain(x) == 3u * x + 5u);
        check("chained_compound", x, chained_compound(x), chained_compound(x) == x + 5u);
        if (x < 3u) {
            check("indices", x, indices(x), indices(x) == x + 2u);
        }
        check("unevaluated", x, unevaluated(x), unevaluated(x) == x);
        check("to_bool", x, to_bool(x), to_bool(x) == 1u);
        check("comma_value", x, comma_value(x), comma_value(x) == 2u);
        check("chained_narrowing", x, chained_narrowing(x), chained_narrowing(x) == 44u);
        check("argument_value", x, argument_value(x), argument_value(x) == x);
        check("old_value_condition", x, old_value_condition(x), old_value_condition(x) <= 10u);
        check("else_if_chain", x, else_if_chain(x), else_if_chain(x) == (x > 50u ? x + 1u : x + 2u));
        check("assigned_condition", x, assigned_condition(x), assigned_condition(x) == 0u);
        check("tested_assignment", x, tested_assignment(x), tested_assignment(x) == x + 2u);
        check("comma_initializer", x, comma_initializer(x), comma_initializer(x) == 2u * x + 1u);
        check("countdown_steps", x, countdown_steps(x), countdown_steps(x) == x);
        check("countdown_left", x, countdown_left(x), countdown_left(x) == 4294967295u);
        check("tested_last", x, tested_last(x), tested_last(x) == x);
        check("counted_increment", x, counted_increment(x), counted_increment(x) == x);
        if (x < 50u) {
            check("skipped_test", x, skipped_test(x), skipped_test(x) == (x >= 3u ? x - 1u : x));
        }
        if (x > 0u && x < 50u) {
            check("broken_out", x, broken_out(x), broken_out(x) == x + 1u);
            check("prefix_countdown", x, prefix_countdown(x), prefix_countdown(x) == x - 1u);
        }
        if (x < 10u) {
            check("nested_heads", x, nested_heads(x), nested_heads(x) == x);
        }
    }
    check("old_argument", 5u, old_argument(5u), old_argument(5u) == 5u);
    std::printf("%u failures, digest %llu\n", failures, digest);
    return failures == 0u ? 0 : 1;
}
CPP

for standard in c++14 c++17 c++20; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$run/accepted.cpp" -o "$run/verified.$standard" --cppl-trust-report \
        "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" 2> "$run/verify.$standard.log" ||
        fail "the accepted program was refused in $standard" "$run/verify.$standard.log"

    # SPEC: EXPR-002, EXPR-020
    for line in '^Function contracts proven: +26$' '^Unresolved obligations: +0$' '^Trusted solvers: +0$' \
        '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done

    verified=$("$run/verified.$standard") || fail "a contract does not hold at runtime in $standard: $verified"
    [ "$verified" = "0 failures, digest 16634771002119963471" ] ||
        fail "the program verified in $standard computed other values: $verified"

    # SPEC: ERASE-003
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror=unsequenced -O2 \
        "$run/runtime.$standard.cpp" -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard") || fail "a contract does not hold in the erased program in $standard: $erased"
    [ "$erased" = "$verified" ] || fail "the erased program computed '$erased' in $standard, not '$verified'"
done
echo 'side effects inside expressions proven in C++14, C++17 and C++20 compute what their contracts state'
