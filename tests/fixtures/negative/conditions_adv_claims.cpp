// SPEC: EXPR-007, EXPR-015
// Claims through `bool` calls and `bool` values one step past what they give,
// attacked (SPEC.md EXPR-007, EXPR-015). A `bool` parameter selects `y` where
// it is false; a call's result kept in a local is of the argument before a
// later write; a `bool` times `y` and a `bool` parameter times `y` are zero
// where the `bool` is false; two calls sum to 2 only where both hold; a
// condition variable is false where `x` is zero; a call's precondition is owed
// where `&&` reaches it; a `bool` minus one wraps; a call compared with 1, two
// calls compared with each other, a call nested in its own argument and a
// switch on a call each take the other branch at some input; a loop whose
// condition is a call stops at `n`, a do-while runs once first, a loop whose
// call's argument is incremented stops one past `n`; an assignment inside the
// argument zeroes the local; a count of `bool`s is 2 only where both hold; and
// a call to a function whose unsafe block writes through its `const`
// reference, stored in a local first, leaves nothing known of what it handed.
// Each claim is false at some input and must be refused. The true
// counterparts are in `conditions_adversarial.cpp`.

verified bool positive(unsigned x)
    ensures (result == (x > 0u))
{
    return x > 0u;
}

verified bool small(unsigned x)
    expects (x < 10u)
    ensures (result == (x < 5u))
{
    return x < 5u;
}

verified bool below(unsigned x, unsigned n)
    ensures (result <==> (x < n))
{
    return x < n;
}

verified bool sneaky(const unsigned& r)
    ensures (result)
{
    unsafe {
        const_cast<unsigned&>(r) = 0u;
    }
    return true;
}

verified unsigned selected(bool b, unsigned x, unsigned y)
    ensures (result == x)
{
    return b ? x : y;
}

verified unsigned stale(unsigned x)
    ensures (result > 0u || x == 0u)
{
    const bool p = positive(x);
    x = 0u;
    if (p) {
        return x;
    }
    return 1u;
}

verified unsigned bool_factor(unsigned x, unsigned y)
    expects (y < 1000u)
    ensures (result == y)
{
    const unsigned r = static_cast<unsigned>(positive(x)) * y;
    return r;
}

verified unsigned bool_param_product(bool b, unsigned y)
    expects (y < 1000u)
    ensures (result == y)
{
    return b * y;
}

verified unsigned summed(unsigned x, unsigned y)
    ensures (result == 2u)
{
    return positive(x) + positive(y);
}

verified unsigned condition_variable(unsigned x)
    ensures (result > 0u)
{
    if (const bool p = positive(x)) {
        return x;
    }
    return x;
}

verified unsigned owed_wrongly(unsigned x)
    ensures (true)
{
    if (x > 10u && small(x)) {
        return 1u;
    }
    return 0u;
}

verified unsigned wrapped(unsigned x)
    ensures (result <= 1u)
{
    return positive(x) - 1u;
}

verified unsigned compared(unsigned x)
    ensures (result == 1u)
{
    if (positive(x) == 1) {
        return 1u;
    }
    return 0u;
}

verified unsigned differ(unsigned x, unsigned y)
    ensures (result == 1u)
{
    if (positive(x) != positive(y)) {
        return 1u;
    }
    return 0u;
}

verified unsigned nested(unsigned x)
    ensures (result == 1u)
{
    if (positive(positive(x) ? x : 0u)) {
        return 1u;
    }
    return 0u;
}

verified unsigned switched(unsigned x)
    ensures (result == 1u)
{
    switch (positive(x)) {
        case true:
            return 1u;
        default:
            return 0u;
    }
}

verified unsigned looped(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned i = 0u;
    while (below(i, n))
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

verified unsigned do_looped(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    do {
        i = i + 1u;
    } while (below(i, n));
    return i;
}

verified unsigned counted(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (below(i++, n))
        invariant (i <= n)
        decreases (n - i)
    {
    }
    return i;
}

verified unsigned assigned(unsigned x)
    ensures (result == x)
{
    unsigned y = x;
    if (positive(y = 0u)) {
        return y;
    }
    return y;
}

verified unsigned tallied(unsigned x, unsigned y)
    ensures (result == 2u)
{
    unsigned count = 0u;
    count += positive(x);
    count += positive(y);
    return count;
}

verified unsigned sneaked_local(unsigned x)
    ensures (result > 0u)
{
    unsigned v = 5u;
    const bool p = sneaky(v);
    if (p) {
        return v;
    }
    return 1u;
}
