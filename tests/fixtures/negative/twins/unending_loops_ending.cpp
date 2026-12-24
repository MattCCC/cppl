// Refused twin of fixtures/unending_loops/ending.cpp (tests/negative/refused_twins.sh): the same
// program, except that counted steps by two, so that it passes an odd n and its measure wraps.
// A 'decreases' that is not shown to fall is refused, and never taken for a loop that ends.
// SPEC: CORRECT-003, CORRECT-004, CORRECT-007, LOOP-006

verified unsigned counted(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i != n)
        decreases (n - i)
    {
        i = i + 2u;
    }
    return i;
}

verified unsigned drained(unsigned n)
    expects (n > 0u)
    ensures (result == 0u)
{
    do
        invariant (n > 0u)
        decreases (n)
    {
        n = n - 1u;
    } while (n > 0u);
    return n;
}

// The measure of a range-based loop is generated.
verified unsigned last()
    ensures (result <= 3u)
{
    const unsigned cells[3] = {1u, 2u, 3u};
    unsigned seen = 0u;
    for (const unsigned cell : cells)
        invariant (seen <= 3u)
    {
        seen = cell % 4u;
    }
    return seen;
}

verified unsigned through_unsafe(unsigned n)
    ensures (result == 1u)
{
    unsafe {
        while (n != 0u) {
            n = n - 1u;
        }
    }
    return 1u;
}

verified unsigned calls_unsafe(unsigned n)
    ensures (result == 1u)
{
    return through_unsafe(n);
}

namespace {

// The contract of an abstract function has no body, and so no loop, to compile.
struct Meter {
    virtual ~Meter() = default;

    virtual verified unsigned reading() const
        ensures (result <= 9u) = 0;
};

struct Exact final : Meter {
    verified unsigned reading() const override
        ensures (result == 9u)
    {
        return 9u;
    }
};

verified unsigned read_through(const Meter& meter)
    ensures (result <= 9u)
{
    return meter.reading();
}

} // namespace

int main() {
    return counted(4u) == 4u && drained(4u) == 0u && last() == 3u && calls_unsafe(5u) == 1u &&
                   read_through(Exact{}) == 9u
               ? 0
               : 1;
}
