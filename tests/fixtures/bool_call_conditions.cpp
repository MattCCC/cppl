// SPEC: EXPR-007, 12.7, 12.8, LOOP-001
// A verified call of `bool` result tested by a condition: the caller supposes
// the callee's postcondition of the result the condition tests, on the routes
// where C++ evaluates the call, and owes its precondition there. A
// postcondition `result == (x > 0u)` is C++'s equality of the two promoted to
// `int` (C++ [expr.eq], [conv.prom]); a case on the comparison it names, each
// case deciding it, is what relates the call's result to `x`, and the kernel
// checks every step.
// The refused counterparts are driven by `negative/bool_call_conditions.sh`.

#include <cstdio>

verified bool positive(unsigned x)
    ensures (result == (x > 0u))
{
    return x > 0u;
}

verified bool small(unsigned x)
    ensures (result == (x < 10u))
{
    return x < 10u;
}

verified bool is_zero(unsigned x)
    ensures (result == (x == 0u))
{
    return x == 0u;
}

verified bool nonzero(unsigned x)
    ensures (result == (x != 0u))
{
    return x != 0u;
}

verified bool at_least(unsigned x, unsigned n)
    ensures (result == (x >= n))
{
    return x >= n;
}

// Stated as an equivalence rather than an equality.
verified bool below(unsigned x, unsigned n)
    ensures (result <==> (x < n))
{
    return x < n;
}

// A precondition the caller owes where the condition calls it.
verified bool even_below(unsigned x)
    expects (x < 100u)
    ensures (result == (x % 2u == 0u))
{
    return x % 2u == 0u;
}

verified unsigned branch(unsigned x)
    ensures (result == (x > 0u ? 1u : 0u))
{
    if (positive(x)) {
        return 1u;
    }
    return 0u;
}

verified unsigned negated(unsigned x)
    ensures (result == (x > 0u ? 1u : 0u))
{
    if (!positive(x)) {
        return 0u;
    }
    return 1u;
}

verified unsigned chained(unsigned x)
    ensures (result == (x == 0u ? 0u : (x < 10u ? 1u : 2u)))
{
    if (is_zero(x)) {
        return 0u;
    } else if (small(x)) {
        return 1u;
    }
    return 2u;
}

verified unsigned both(unsigned x)
    ensures (result == (x > 0u && x < 10u ? 1u : 0u))
{
    if (positive(x) && small(x)) {
        return 1u;
    }
    return 0u;
}

verified unsigned either(unsigned x)
    ensures (result == (x == 0u || x >= 10u ? 1u : 0u))
{
    if (is_zero(x) || !small(x)) {
        return 1u;
    }
    return 0u;
}

verified unsigned selected(unsigned x)
    ensures (result == (x != 0u ? 1u : 0u))
{
    return nonzero(x) ? 1u : 0u;
}

verified unsigned declared(unsigned x)
    ensures (result == (x > 0u ? 1u : 0u))
{
    if (bool b = positive(x)) {
        return 1u;
    }
    return 0u;
}

verified unsigned stored(unsigned x)
    ensures (result == (x < 10u ? x : 9u))
{
    const bool b = small(x);
    if (b) {
        return x;
    }
    return 9u;
}

verified unsigned parity(unsigned x)
    expects (x < 100u)
    ensures (result == (x % 2u == 0u ? 0u : 1u))
{
    if (even_below(x)) {
        return 0u;
    }
    return 1u;
}

verified unsigned counted(unsigned x)
    expects (x <= 10u)
    ensures (result == 10u)
{
    unsigned i = x;
    while (small(i))
        invariant (i <= 10u)
        decreases (10u - i)
    {
        i = i + 1u;
    }
    return i;
}

verified unsigned stepped(unsigned x)
    expects (x < 10u)
    ensures (result == 10u)
{
    unsigned i = x;
    do
        invariant (i < 10u)
        decreases (10u - i)
    {
        i = i + 1u;
    } while (!at_least(i, 10u));
    return i;
}

verified unsigned scanned(unsigned n)
    expects (n <= 1000u)
    ensures (result == n)
{
    unsigned seen = 0u;
    for (unsigned i = 0u; below(i, n); i = i + 1u)
        invariant ((i <= n) && (seen == i))
        decreases (n - i)
    {
        seen = seen + 1u;
    }
    return seen;
}

verified unsigned exited(unsigned x)
    expects (x <= 10u)
    ensures (result == 10u)
{
    unsigned i = x;
    while (below(i, 10u))
        invariant (i <= 10u)
        decreases (10u - i)
    {
        i = i + 1u;
    }
    return i;
}

int main() {
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u\n", branch(0u), branch(4u), negated(7u),
                chained(0u), chained(5u), chained(12u), both(3u), both(30u), either(0u), either(5u), selected(2u),
                declared(0u), stored(4u), stored(40u), parity(7u), counted(3u), stepped(2u), scanned(6u));
    std::printf("%u\n", exited(0u));
    return 0;
}
