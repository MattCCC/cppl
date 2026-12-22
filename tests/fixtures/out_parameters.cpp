// A local declared without an initializer handed by reference to a verified
// function that assigns that parameter for its caller (SPEC.md VERIFIED-041,
// VERIFIED-033, DEFINEDBEHAVIOR-010): the callee assigns it whole on every
// path by which it returns, before any other use of it, so it never reads
// what it was handed; its own verification owes that, and the caller then
// reads the local at the value the callee's contract states.

enum class Color { Red, Green };

unsafe unsigned device();

unsafe unsigned device() {
    return 7u;
}

verified void set_out(unsigned& r, unsigned x)
    expects (x < 100u)
    ensures (r == x + 1u)
{
    r = x + 1u;
}

verified void either(unsigned& r, bool c)
    ensures (r == (c ? 1u : 2u))
{
    if (c) {
        r = 1u;
    } else {
        r = 2u;
    }
}

verified void doubled(unsigned& r, unsigned x)
    expects (x < 100u)
    ensures (r == x + x)
{
    r = x;
    r = r + x;
}

verified unsigned get_and_set(unsigned& r, unsigned x)
    expects (x < 100u)
    ensures (r == x + 1u && result == x)
{
    r = x + 1u;
    return x;
}

verified void paint(Color& c)
    ensures (c == Color::Green)
{
    c = Color::Green;
}

verified void flag(bool& b, unsigned x)
    ensures (b == (x > 3u))
{
    b = x > 3u;
}

verified void set_one(unsigned& v)
    ensures (v == 1u)
{
    v = 1u;
}

verified unsigned handed(unsigned y)
    ensures (result == 1u)
{
    unsigned x;
    set_one(x);
    return x;
}

verified void counted(unsigned& r, unsigned n)
    expects (n < 10u)
    ensures (r == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    r = i;
}

verified unsigned after_loop(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    unsigned r;
    counted(r, n);
    return r;
}

// A parameter the body reads before it assigns it, or writes only in an
// unsafe block, is not assigned for the caller: the caller hands it a local
// holding a value, and the callee is verified as it always was.
verified void bump(unsigned& r)
    expects (r < 100u)
    ensures (r == old(r) + 1u)
{
    r = r + 1u;
}

verified void from_device(unsigned& r)
    ensures (r == r)
{
    unsafe {
        r = device();
    }
}

// Written in an unsafe block, the parameter holds a value afterwards, as any
// reference parameter does: the body after the block reads it.
verified void halved(unsigned& r)
    ensures (r == r)
{
    unsafe {
        r = device();
    }
    r = r / 2u;
}

verified unsigned in_out(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned r = x;
    bump(r);
    return r;
}

verified unsigned through_unsafe(unsigned x)
    ensures (result == result)
{
    unsigned r = x;
    from_device(r);
    halved(r);
    return r;
}

verified unsigned out_parameter(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned r;
    set_out(r, x);
    return r;
}

verified unsigned branches(bool c)
    ensures (result == (c ? 1u : 2u))
{
    unsigned r;
    either(r, c);
    return r;
}

verified unsigned twice(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    unsigned r;
    doubled(r, x);
    return r;
}

verified unsigned in_branch(unsigned x, bool c)
    expects (x < 100u)
    ensures (result == (c ? x + 1u : 0u))
{
    unsigned r;
    if (c) {
        set_out(r, x);
    } else {
        r = 0u;
    }
    return r;
}

verified unsigned correlated(unsigned x, bool c)
    expects (x < 100u)
    ensures (result == (c ? x + 1u : 0u))
{
    unsigned r;
    if (c) {
        set_out(r, x);
    }
    if (c) {
        return r;
    }
    return 0u;
}

// Assigned by the call on each iteration: the head knows it assigned exactly
// where the invariant says so, which the call's write keeps true.
verified unsigned last_set(unsigned n)
    expects (n > 0u && n < 50u)
    ensures (result == n)
{
    unsigned last;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && (i > 0u ==> last == i))
        decreases (n - i)
    {
        set_out(last, i);
    }
    return last;
}

verified unsigned as_value(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    unsigned r;
    const unsigned y = get_and_set(r, x);
    return r + y;
}

verified unsigned returned_call(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned r;
    return get_and_set(r, x);
}

verified bool painted()
    ensures (result)
{
    Color c;
    paint(c);
    return c == Color::Green;
}

verified bool flagged(unsigned x)
    ensures (result == (x > 3u))
{
    bool b;
    flag(b, x);
    return b;
}

#include <cstdio>

int main() {
    std::printf("%u %u %u %u %u %u %u %u %d %d %u %u %u %u\n", handed(0u), after_loop(3u), out_parameter(4u),
                branches(false), twice(4u), in_branch(4u, true), as_value(4u), returned_call(4u), painted() ? 1 : 0,
                flagged(5u) ? 1 : 0, in_out(4u), through_unsafe(4u), correlated(4u, true), last_set(3u));
    return 0;
}
