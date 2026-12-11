// A local declared without an initializer handed by reference to a call that
// is not shown to assign it before reading it: a callee that reads it first,
// one that assigns it on some paths only, one that returns before assigning
// it, the local handed twice to one call, and the local handed beside a
// `const` reference to it, and a callee that assigns it only in an unsafe
// block. Binding a reference gives the local no value
// (SPEC.md VERIFIED-033), so each is a read of an indeterminate value at the
// call, and the local stays unassigned after it (DEFINEDBEHAVIOR-010).

unsafe unsigned device();

unsafe unsigned device() {
    return 7u;
}

verified void from_device(unsigned& r)
    ensures (r == r)
{
    unsafe {
        r = device();
    }
}

verified void bump(unsigned& r)
    expects (r < 100u)
    ensures (r == old(r) + 1u)
{
    r = r + 1u;
}

verified void maybe(unsigned& r, bool c)
    ensures (c ? r == 1u : r == old(r))
{
    if (c) {
        r = 1u;
    }
}

verified void early(unsigned& r, bool c)
    ensures (c || r == 1u)
{
    if (c) {
        return;
    }
    r = 1u;
}

verified void pair(unsigned& a, unsigned& b)
    ensures (b == 2u)
{
    a = 1u;
    b = 2u;
}

verified void copy(unsigned& out, const unsigned& in)
    expects (in < 100u)
{
    out = in;
}

verified unsigned reads_first(unsigned x)
    ensures (result == 1u)
{
    unsigned r;
    bump(r);
    return r;
}

verified unsigned some_paths(bool c)
    ensures (result == 1u)
{
    unsigned r;
    maybe(r, c);
    return r;
}

verified unsigned returns_early(bool c)
    ensures (result == 1u)
{
    unsigned r;
    early(r, c);
    return r;
}

verified unsigned twice_handed(unsigned x)
    ensures (result == 2u)
{
    unsigned r;
    pair(r, r);
    return r;
}

verified unsigned read_beside(unsigned x)
    ensures (result == 0u)
{
    unsigned r;
    copy(r, r);
    return 0u;
}

verified unsigned through_unsafe(unsigned x)
    ensures (result == result)
{
    unsigned r;
    from_device(r);
    return r;
}

int main() {
    return static_cast<int>(reads_first(0u) + some_paths(true) + returns_early(false) + twice_handed(0u) +
                            read_beside(0u) + through_unsafe(0u));
}
