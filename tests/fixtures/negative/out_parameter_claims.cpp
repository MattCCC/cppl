// A local a call assigns for its caller holds the value the callee's
// contract states and no other, on the path that made the call: a claim of
// another value, and a read on a path that never made the call, are refused.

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

verified unsigned wrong(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned r;
    set_out(r, x);
    return r;
}

verified unsigned swapped(bool c)
    ensures (result == (c ? 2u : 1u))
{
    unsigned r;
    either(r, c);
    return r;
}

verified unsigned one_branch(unsigned x, bool c)
    expects (x < 100u)
    ensures (result == x + 1u || !c)
{
    unsigned r;
    if (c) {
        set_out(r, x);
    }
    return r;
}

int main() {
    return static_cast<int>(wrong(1u) + swapped(true) + one_branch(1u, true));
}
