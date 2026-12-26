// SPEC: EXPR-002, STORAGE-005, ARITH-007, VERIFIED-019
// Each function here is undefined for some argument if C++ evaluates one operand
// first: the call beside it, which writes or makes an object and so is a step of
// its own, would have ended by an exception.

verified unsigned check(unsigned x)
    ensures (x < 4u && result == 0u)
{
    if (x >= 4u) {
        throw 1;
    }
    return 0u;
}

verified unsigned small(unsigned x)
    expects (x < 4u)
    ensures (result < 4u)
{
    return x;
}

verified unsigned both(unsigned a, unsigned b)
    ensures (true)
{
    return a + b;
}

struct Meter {
    unsigned last = 0u;

    verified unsigned step(unsigned x)
        ensures (x < 4u && result == 0u)
    {
        if (x >= 4u) {
            throw 1;
        }
        last = x;
        return 0u;
    }

    verified unsigned nonzero(unsigned x)
        ensures (x != 0u && result == 0u)
    {
        if (x == 0u) {
            throw 1;
        }
        last = x;
        return 0u;
    }

    verified unsigned need(unsigned x)
        expects (x < 4u)
        ensures (result == 0u)
    {
        last = x;
        return 0u;
    }
};

struct Checked {
    unsigned held;

    verified explicit Checked(unsigned x)
        ensures (x < 4u && held == 0u)
        : held(0u)
    {
        if (x >= 4u) {
            throw 1;
        }
    }
};

verified unsigned element(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return a[i] + b[m.step(i)];
}

verified unsigned element_on_the_right(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return b[m.step(i)] + a[i];
}

verified unsigned divisor(unsigned x, unsigned y)
    ensures (true)
{
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return x / y + b[m.nonzero(y)];
}

verified unsigned call(unsigned i)
    ensures (true)
{
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return small(i) + b[m.step(i)];
}

verified unsigned two_steps(unsigned i)
    ensures (true)
{
    const unsigned b[2] = {5u, 6u};
    const unsigned c[2] = {7u, 8u};
    Meter m;
    Meter n;
    return b[m.step(i)] + c[n.need(i)];
}

verified unsigned constructed(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    return a[i] + Checked(i).held;
}

verified unsigned comma(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    return a[i] + (check(i), 0u);
}

verified unsigned written(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    unsigned x = 1u;
    return a[i] + (x = check(i));
}

verified unsigned argument(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return both(a[i], b[m.step(i)]);
}

verified unsigned shifted(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return a[i] << b[m.step(i)];
}

verified unsigned row(unsigned i)
    ensures (true)
{
    const unsigned a[4][2] = {{1u, 2u}, {3u, 4u}, {5u, 6u}, {7u, 8u}};
    Meter m;
    return a[i][m.step(i)];
}

verified unsigned selected(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return (i >= 4u ? b[m.step(i)] : 0u) + a[i];
}

verified unsigned nested(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    return (3u * (a[i] + 1u)) ^ (1u + b[m.step(i)]);
}

verified unsigned condition(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    if (a[i] + b[m.step(i)] > 6u) {
        return 1u;
    }
    return 0u;
}

verified unsigned loop_condition(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    unsigned n = 0u;
    while (a[i] + b[m.step(i)] < n)
        decreases (n)
    {
        n = 0u;
    }
    return n;
}

verified unsigned later_argument(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const unsigned b[2] = {5u, 6u};
    Meter m;
    unsigned x = 0u;
    x = both(b[m.step(i)], a[i]);
    return x;
}

// A read-only call can throw too. Its normal return says nothing about
// the other operand, even inside a later declarator.
verified unsigned read_only_index(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    return a[check(i)] + a[i];
}

verified unsigned later_initializer(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    Meter m;
    const unsigned first = i, second = a[first] + a[m.step(first)];
    return second;
}

verified unsigned through_lambda(unsigned i)
    ensures (true)
{
    const unsigned a[4] = {1u, 2u, 3u, 4u};
    const auto checked = [](unsigned value) {
        return check(value);
    };
    return a[i] + checked(i);
}
