// Measures and extents that owe something of their own (SPEC.md TERMINATION-005,
// TERMINATION-007, PURE-008, CLASS-021). A measure or the extent of a memory
// capability may divide, shift or apply a verified pure function that states a
// precondition, may range over another domain than the one it recurses with,
// and may be descended through a call dispatched on an object's dynamic type.
// Each condition is stated once, where it is owed. The refused twins are in
// `negative/termination_definedness.cpp`.
#include <cstdio>

namespace {

verified pure unsigned twice(unsigned x)
    expects (x < 1000u)
    ensures (result == x + x)
{
    return x + x;
}

// An application with a precondition, in a function and in a loop measure.
verified unsigned down_by_twice(unsigned n)
    expects (n < 100u)
    ensures (result == 0u)
    decreases (twice(n))
{
    return n == 0u ? 0u : down_by_twice(n - 1u);
}

verified unsigned up_by_twice(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (twice(n) - twice(i))
    {
        ++i;
    }
    return i;
}

// A constant divisor and a constant shift: defined, and stated as such.
verified unsigned halves(unsigned n)
    ensures (result == 0u)
    decreases (n / 2u)
{
    return n < 2u ? 0u : halves(n / 2u);
}

verified unsigned shifts(unsigned n)
    ensures (result == 0u)
    decreases (n >> 1u)
{
    return n < 2u ? 0u : shifts(n / 2u);
}

verified unsigned halves_in_a_loop(unsigned n)
    ensures (result <= 1u)
{
    unsigned i = n;
    while (i > 1u)
        decreases (i / 2u)
    {
        i = i / 2u;
    }
    return i;
}

// The same in the extent of a capability, required and handed on.
verified unsigned first_half(const unsigned* data, unsigned n)
    expects (n < 100u && readable(data, n / 2u))
    ensures (result == 0u)
{
    return 0u;
}

verified unsigned hands_half_on(const unsigned* data, unsigned n)
    expects (n < 100u && readable(data, n / 2u))
    ensures (result == 0u)
{
    return first_half(data, n);
}

verified unsigned first_twice(const unsigned* data, unsigned n)
    expects (n < 100u && readable(data, twice(n)))
    ensures (result == 0u)
{
    return 0u;
}

verified unsigned hands_twice_on(const unsigned* data, unsigned n)
    expects (n < 50u && readable(data, twice(n)))
    ensures (result == 0u)
{
    return first_twice(data, n);
}

// Two functions that recurse at measures of different widths.
verified unsigned even(unsigned short n)
    ensures (result == 0u)
    decreases (n, 1u);

verified unsigned odd(unsigned long n)
    expects (n < 100ul)
    ensures (result == 0u)
    decreases (n, 0u)
{
    if (n == 0ul) {
        return 0u;
    }
    return even(static_cast<unsigned short>(n - 1ul));
}

verified unsigned even(unsigned short n)
    ensures (result == 0u)
    decreases (n, 1u)
{
    if (n >= 100u) {
        return 0u;
    }
    return odd(n);
}

// A recursion closed by a dispatched call: every override it may run states a
// measure at most that of the function the call names.
struct Node;

verified unsigned walk(const Node& node, unsigned n)
    ensures (result == 0u)
    decreases (n, 1u);

struct Node {
    virtual ~Node() = default;

    virtual verified unsigned size(const Node& other, unsigned n) const
        ensures (result == 0u)
        decreases (n, 0u)
    {
        return 0u;
    }
};

struct Pair final : Node {
    verified unsigned size(const Node& other, unsigned n) const override
        ensures (result == 0u)
        decreases (n, 0u)
    {
        if (n == 0u) {
            return 0u;
        }
        return walk(other, n - 1u);
    }
};

verified unsigned walk(const Node& node, unsigned n)
    ensures (result == 0u)
    decreases (n, 1u)
{
    return node.size(node, n);
}

} // namespace

int main() {
    const unsigned data[4] = {1u, 2u, 3u, 4u};
    const Pair pair;
    std::printf("%u %u %u %u %u %u\n", down_by_twice(3u), up_by_twice(4u), halves(9u), shifts(9u), halves_in_a_loop(9u),
                odd(7ul));
    std::printf("%u %u %u\n", hands_half_on(data, 4u), hands_twice_on(data, 2u), walk(pair, 3u));
    return 0;
}
