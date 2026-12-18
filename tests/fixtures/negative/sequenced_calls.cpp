// SPEC: VERIFIED-032, VERIFIED-040, STORAGE-010, REFINE-010, EXPR-019, EXPR-020
verified unsigned replace(unsigned& x)
    ensures (x == 9u && result == 4u)
{
    x = 9u;
    return 4u;
}

verified unsigned stale(unsigned& x, const unsigned& other)
    expects (other == 3u)
    ensures (result == 3u)
{
    unsigned slot = 0u;
    slot = replace(x);
    return other;
}

verified unsigned discarded(unsigned& x, const unsigned& other)
    expects (other == 3u)
    ensures (result == 3u)
{
    return (replace(x), other);
}

verified unsigned overlap(unsigned& x, unsigned& y)
    ensures (result == 9u)
{
    y = replace(x);
    return x;
}

verified unsigned indexed()
    ensures (result == 9u)
{
    unsigned a[2] = {0u, 0u};
    unsigned i = 0u;
    a[i] = replace(i);
    return i;
}

verified unsigned compound(unsigned& x)
    expects (x == 0u)
    ensures (result == 4u)
{
    x += replace(x);
    return x;
}

type Small = unsigned where (self < 4u);

verified unsigned refined(unsigned& x, const unsigned& other)
    ensures (result == 4u)
{
    Small slot = 0u;
    slot = replace(x);
    return slot;
}

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned braced(unsigned& x, const unsigned& other)
    expects (other == 3u)
    ensures (result == 3u)
{
    Pair p{replace(x), other};
    return p.second;
}

verified unsigned precondition(unsigned& x)
    expects (x != 0u)
    ensures (result == 4u)
{
    x = 9u;
    return 4u;
}

verified unsigned missing(unsigned& x, const unsigned& other)
    ensures (result == 4u)
{
    unsigned out = 0u;
    out = precondition(x);
    return out;
}

// SPEC: ARITH-001, ARITH-003, CXXTYPE-007
verified unsigned maximum(unsigned& x)
    ensures (x == ~0u && result == 1u)
{
    x = ~0u;
    return 1u;
}

verified unsigned unbounded()
    ensures (@Z(result) == @Z(~0u) + 1)
{
    unsigned x = 0u;
    x += maximum(x);
    return x;
}

verified unsigned only_zero(unsigned& x)
    expects (x == 0u)
    ensures (result == 4u)
{
    x = 1u;
    return 4u;
}

verified unsigned consecutive(unsigned& x, const unsigned& other)
    expects (x == 0u)
    ensures (result == 4u)
{
    return (replace(x), only_zero(x));
}

// SPEC: CLASS-016, CLASS-021, CONTRACT-015, TERMINATION-007
namespace {
struct Meter {
    unsigned value = 0u;

    virtual verified unsigned reset(unsigned n)
        ensures (value == 1u && result == 4u)
        decreases (@N(n), n) = 0;
};

struct Resettable : Meter {
    verified unsigned reset(unsigned n) override
        ensures (value == 1u && result == 4u)
        decreases (n, @N(n)) = 0;
};

struct Counter final : Resettable {
    verified unsigned reset(unsigned n) override
        ensures (value == 1u && result == 4u)
        decreases (n, 0u)
    {
        value = 1u;
        return 4u;
    }
};

verified unsigned dispatched(Meter& meter)
    expects (meter.value == 0u)
    ensures (result == 4u)
{
    meter.value += meter.reset(2u);
    return meter.value;
}
} // namespace

// SPEC: TERMINATION-005, TERMINATION-008, CXXTYPE-012, VERIFIED-040
verified unsigned tick(unsigned& remaining)
    expects (remaining != 0u)
    ensures (remaining == old(remaining) - 1u && result == 0u)
{
    --remaining;
    return 0u;
}

verified unsigned drain(unsigned n)
    ensures (result == 0u)
{
    unsigned out = 0u;
    while (n > 0u)
        invariant (out == 0u)
        decreases (@N(~0u) + @N(n), @N(n) - 1)
    {
        out = tick(n);
    }
    return out;
}

verified int unchecked_entry(int n)
    ensures (result == n)
    decreases (@N(n))
{
    return n;
}

int main() {
    return 0;
}
