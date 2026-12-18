// SPEC: VERIFIED-032, VERIFIED-040, STORAGE-010, REFINE-010, EXPR-019, EXPR-020
#include <optional>

verified unsigned replace(unsigned& x)
    ensures (x == 1u && result == 4u)
{
    x = 1u;
    return 4u;
}

type Small = unsigned where (self < 5u);

verified unsigned assigned(unsigned& x, const unsigned& other)
    ensures (result == 4u && x == 1u)
{
    Small slot = 0u;
    slot = replace(x);
    return slot;
}

verified unsigned overlap(unsigned& x, unsigned& y)
    ensures (result == 4u)
{
    y = replace(x);
    return y;
}

verified unsigned discarded(unsigned& x, const unsigned& other)
    ensures (result == 1u)
{
    return (replace(x), x);
}

verified unsigned yielded(unsigned& x, const unsigned& other)
    ensures (result == 4u && x == 1u)
{
    unsigned n = 0u;
    return (++n, replace(x));
}

verified unsigned indexed()
    ensures (result == 4u)
{
    unsigned a[2] = {0u, 0u};
    unsigned i = 0u;
    a[i] = replace(i);
    return a[i];
}

verified unsigned designated()
    ensures (result == 2u)
{
    unsigned a[2] = {0u, 0u};
    unsigned i = 0u;
    a[i++] = replace(i);
    return i;
}

verified unsigned compound(unsigned& x, const unsigned& other)
    ensures (result == 5u)
{
    x += replace(x);
    return x;
}

struct Pair {
    unsigned before;
    unsigned value;
};

verified unsigned advance(unsigned& x)
    expects (x < 10u)
    ensures (x == old(x) + 1u && result == old(x))
{
    return x++;
}

verified unsigned consecutive(unsigned& x, const unsigned& other)
    expects (x == 0u)
    ensures (result == 4u && x == 4u)
{
    Pair p{advance(x), advance(x)};
    return p.before + p.value + (advance(x), advance(x));
}

verified unsigned braced(unsigned& x, const unsigned& other)
    expects (other == 3u)
    ensures (result == 7u && x == 1u)
{
    Pair p{other, replace(x)};
    return p.before + p.value;
}

verified unsigned payload(unsigned& x, const unsigned& other)
    ensures (result == 4u && x == 1u)
{
    std::optional<unsigned> o{0u};
    *o = replace(x);
    return *o;
}

verified unsigned repeated(unsigned& x, unsigned& y)
    ensures (result == 4u)
{
    unsigned i = 0u;
    unsigned out = 0u;
    while (i < 2u)
        invariant (i == 0u || out == 4u)
        decreases (2u - i)
    {
        out = replace(x);
        ++i;
    }
    return out;
}

// SPEC: ARITH-001, ARITH-003, CXXTYPE-007
// The update reads the maximum after the call. Only the machine sum wraps.
verified unsigned maximum(unsigned& x)
    ensures (x == ~0u && result == 1u)
{
    x = ~0u;
    return 1u;
}

verified unsigned wrapped()
    ensures (result == 0u && @Z(result) < @Z(~0u) + 1)
{
    unsigned x = 0u;
    x += maximum(x);
    return x;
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
    ensures (result == 5u)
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
        decreases (@N(~0u) + @N(n), @N(n))
    {
        out = tick(n);
    }
    return out;
}

verified int checked_entry(int n)
    expects (n >= 0)
    ensures (result == n)
    decreases (@N(n))
{
    return n;
}

int main() {
    unsigned x = 0u;
    unsigned y = 0u;
    if (assigned(x, x) != 4u || x != 1u || overlap(x, y) != 4u || x != 1u || y != 4u)
        return 1;
    if (overlap(x, x) != 4u || x != 4u || discarded(x, x) != 1u || yielded(x, y) != 4u)
        return 2;
    if (indexed() != 4u || designated() != 2u || compound(x, x) != 5u || x != 5u)
        return 3;
    x = 3u;
    if (braced(x, x) != 7u || x != 1u || payload(x, x) != 4u || repeated(x, x) != 4u)
        return 4;
    x = 0u;
    if (consecutive(x, x) != 4u || x != 4u)
        return 5;
    if (wrapped() != 0u)
        return 6;
    if (drain(3u) != 0u || checked_entry(2) != 2)
        return 7;
    Counter counter;
    return dispatched(counter) == 5u && counter.value == 5u ? 0 : 8;
}
