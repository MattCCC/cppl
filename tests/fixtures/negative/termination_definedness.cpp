// SPEC: TERMINATION-005, TERMINATION-007, PURE-008, VERIFIED-028, CLASS-021
// A measure or an extent owes what it applies or computes, and a recursion
// descends on every edge, a dispatched one included. Each function here owes
// one thing that is false. The accepted half is
// `fixtures/termination_definedness.cpp`.
namespace {

verified pure unsigned twice(unsigned x)
    expects (x < 1000u)
    ensures (result == x + x)
{
    return x + x;
}

verified unsigned applied_outside(unsigned n)
    ensures (result == 0u)
    decreases (twice(n))
{
    return n == 0u ? 0u : applied_outside(n - 1u);
}

verified unsigned loop_outside(unsigned n)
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

verified unsigned divided_by_zero(unsigned n)
    ensures (result == 0u)
    decreases (4u / n)
{
    return 0u;
}

verified unsigned extent_outside(const unsigned* data, unsigned n)
    expects (readable(data, twice(n)))
    ensures (result == 0u)
{
    return 0u;
}

// `n / 2u` is the same at 3 and at 2.
verified unsigned same_half(unsigned n)
    ensures (result == 0u)
    decreases (n / 2u)
{
    return n == 0u ? 0u : same_half(n - 1u);
}

// Widths differ and the descent is missing on the way back.
verified unsigned even(unsigned short n)
    ensures (result == 0u)
    decreases (n);

verified unsigned odd(unsigned long n)
    expects (n < 100ul)
    ensures (result == 0u)
    decreases (n)
{
    if (n == 0ul) {
        return 0u;
    }
    return even(static_cast<unsigned short>(n - 1ul));
}

verified unsigned even(unsigned short n)
    ensures (result == 0u)
    decreases (n)
{
    if (n >= 100u) {
        return 0u;
    }
    return odd(n);
}

struct Node;

verified unsigned walk(const Node& node, unsigned n)
    ensures (result == 0u)
    decreases (n);

struct Node {
    virtual ~Node() = default;

    virtual verified unsigned size(const Node& other, unsigned n) const
        ensures (result == 0u)
        decreases (n)
    {
        return 0u;
    }
};

struct Pair final : Node {
    verified unsigned size(const Node& other, unsigned n) const override
        ensures (result == 0u)
        decreases (n)
    {
        return walk(other, n);
    }
};

verified unsigned walk(const Node& node, unsigned n)
    ensures (result == 0u)
    decreases (n)
{
    return node.size(node, n);
}

} // namespace

int main() {
    return 0;
}
