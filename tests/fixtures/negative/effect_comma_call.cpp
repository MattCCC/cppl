// SPEC: EXPR-002, EXPR-020
// Refused: a call that writes what it is handed, in a comma's operand, beside
// a read of that storage outside the comma: the comma sequences its own
// operands, not the read beside it, so each returns 0 or 1 by an order C++
// leaves open, and a proof that it returns 1 would rest on one order. So is
// such a call beside another that may reach what it writes, and a call that
// may write, through a view it is handed, storage no argument names.

#include <span>

verified unsigned next_index(unsigned& i)
    expects (i < 2u)
    ensures (i == old(i) + 1u && result == old(i))
{
    const unsigned was = i;
    ++i;
    return was;
}

verified unsigned comma_then_read(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    unsigned i = 0u;
    return (0u, next_index(i)) + i;
}

verified unsigned discard_then_read(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    unsigned i = 0u;
    return (next_index(i), 0u) + i;
}

verified unsigned read_then_discard(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    unsigned i = 0u;
    return i + (next_index(i), 0u);
}

verified unsigned read(const unsigned& s)
    ensures (result == s)
{
    return s;
}

verified unsigned viewed(std::span<unsigned> s)
    ensures (result == 0u)
{
    return 0u;
}

verified unsigned reach_alias(unsigned& r, const unsigned& s)
    expects (r < 2u)
    ensures (result == s)
{
    return (next_index(r), 0u) + read(s);
}

verified unsigned through_view(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned values[2] = {x, x};
    return (viewed(values), 0u) + values[0];
}

int main() {
    return static_cast<int>(comma_then_read(1u) + discard_then_read(1u) + read_then_discard(1u));
}
