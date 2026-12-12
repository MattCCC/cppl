// SPEC: EXPR-015, EXPR-022
// Effects inside conditions, attacked (SPEC.md EXPR-015, EXPR-022; TRUST.md
// TCB-UNSAFE-004). A `bool` call that writes its reference argument is the
// right operand of `||`, so it runs only where the left is false; the left
// operand of `&&`, so a read after it sees its write; the right operand of
// `&&` after a read, so the read sees the value before it; an arm of `?:`; and
// a loop's condition. A call to a function whose unsafe block writes through
// its `const` reference is a condition; a `bool` call indexes an array of one.
// Each is refused by name, before any claim is weighed. An increment in a call
// in the right operand of `||` is lowered on the route that runs it, and the
// contract counting it where it is skipped is refused there (EXPR-015). The
// calls the language does model are in `conditions_adversarial.cpp`.

verified bool positive(unsigned x)
    ensures (result == (x > 0u))
{
    return x > 0u;
}

verified bool bump(unsigned& c)
    expects (c < 100u)
    ensures (c == old(c) + 1u && result)
{
    c = c + 1u;
    return true;
}

verified bool sneaky(const unsigned& r)
    ensures (result)
{
    unsafe {
        const_cast<unsigned&>(r) = 0u;
    }
    return true;
}

verified unsigned skipped_effect(unsigned x)
    ensures (result == 1u)
{
    unsigned c = 0u;
    if (positive(x) || bump(c)) {
        c = c + 0u;
    }
    return c;
}

verified unsigned ordered(unsigned x)
    ensures (result == 1u)
{
    unsigned c = 0u;
    if (bump(c) && c == 1u) {
        return c;
    }
    return 0u;
}

verified unsigned read_first(unsigned x)
    ensures (result == 0u)
{
    unsigned c = 0u;
    if (c == 0u && bump(c)) {
        return c;
    }
    return 0u;
}

verified unsigned arms(bool b)
    ensures (result == 2u)
{
    unsigned c = 0u;
    unsigned d = 0u;
    const bool r = b ? bump(c) : bump(d);
    return c + d + (r ? 1u : 0u);
}

verified unsigned looped(unsigned n)
    ensures (result == 6u)
{
    unsigned c = 0u;
    while (bump(c) && c < 5u)
        invariant (c <= 5u)
        decreases (5u - c)
    {
    }
    return c;
}

verified unsigned short_increment(unsigned x, unsigned y)
    expects (y < 100u)
    ensures (result == y + 1u)
{
    if (x > 5u || positive(y++)) {
        return y;
    }
    return y;
}

verified unsigned sneaked(unsigned x)
    ensures (result > 0u)
{
    unsigned v = 5u;
    if (sneaky(v)) {
        return v;
    }
    return 1u;
}

verified unsigned indexed(unsigned x)
    ensures (true)
{
    const unsigned values[1] = {7u};
    return values[positive(x)];
}
