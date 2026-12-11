// SPEC: EXPR-007, 12.7, 12.8, LOOP-001
// Refused: a branch on a verified call of `bool` result learns exactly the
// callee's postcondition of that result, on the routes where C++ evaluates the
// call, and owes the callee's precondition there; a claim that needs more is
// not shown.
// The accepted counterpart is fixtures/bool_call_conditions.cpp.

verified bool above_five(unsigned x)
    ensures (result == (x > 5u))
{
    return x > 5u;
}

verified bool positive(unsigned x)
    ensures (result == (x > 0u))
{
    return x > 0u;
}

verified bool anything(unsigned x)
    ensures (true)
{
    return x > 0u;
}

verified bool small(unsigned x)
    ensures (result == (x < 10u))
{
    return x < 10u;
}

verified bool even_below(unsigned x)
    expects (x < 100u)
    ensures (result == (x % 2u == 0u))
{
    return x % 2u == 0u;
}

// Where the call is false, `x <= 5` is known, not `x == 0`.
verified unsigned other_claim(unsigned x)
    ensures (result == (x > 0u ? 1u : 0u))
{
    if (above_five(x)) {
        return 1u;
    }
    return 0u;
}

// A callee that states nothing of its result tells the branch nothing.
verified unsigned unstated(unsigned x)
    ensures (result == (x > 0u ? 1u : 0u))
{
    if (anything(x)) {
        return 1u;
    }
    return 0u;
}

verified unsigned swapped(unsigned x)
    ensures (result == (x > 0u ? 1u : 0u))
{
    if (positive(x)) {
        return 0u;
    }
    return 1u;
}

// The second call is evaluated only where the first is false, so where the
// first is true nothing is known of `y`.
verified unsigned unevaluated(unsigned x, unsigned y)
    ensures (result == 0u || y > 0u)
{
    if (positive(x) || positive(y)) {
        return 1u;
    }
    return 0u;
}

// Likewise where the first operand of `&&` is false.
verified unsigned short_circuit(unsigned x, unsigned y)
    ensures (result == 1u || y == 0u)
{
    if (positive(x) && positive(y)) {
        return 1u;
    }
    return 0u;
}

verified unsigned declared(unsigned x)
    ensures (result == (x > 1u ? 1u : 0u))
{
    if (bool b = positive(x)) {
        return 1u;
    }
    return 0u;
}

verified unsigned stored(unsigned x)
    ensures (result == (x < 10u ? x : 10u))
{
    const bool b = small(x);
    if (b) {
        return x;
    }
    return 9u;
}

verified unsigned counted(unsigned x)
    expects (x <= 10u)
    ensures (result == 11u)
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

// The condition's call owes its precondition, which nothing here gives.
verified unsigned parity(unsigned x)
    ensures (result == (x % 2u == 0u ? 0u : 1u))
{
    if (even_below(x)) {
        return 0u;
    }
    return 1u;
}

int main() {
    return 0;
}
