// Refused twin of fixtures/unending_loops/own.cpp (tests/negative/refused_twins.sh): the same
// forms of a loop that need not end, except that stepped_do claims an odd n where it returns.
// That no contract states that the function returns takes nothing from what it states there.
// SPEC: CORRECT-001, CORRECT-002, CORRECT-005, CORRECT-007
#include "steps.hpp"

verified unsigned stepped_while(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}

verified unsigned stepped_for(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    for (unsigned i = 0u; i != n; i = i + 2u)
        invariant (i % 2u == 0u)
    {
    }
    return 1u;
}

verified unsigned stepped_do(unsigned n)
    ensures (result == 1u && n % 2u == 1u)
{
    unsigned i = 0u;
    do
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    } while (i != n);
    return 1u;
}

// A loop that states nothing at all.
verified unsigned counted_down(unsigned n)
    ensures (result == 1u)
{
    while (n != 0u) {
        n = n - 2u;
    }
    return 1u;
}

verified unsigned stepped_lambda(unsigned n)
    ensures (result == 1u)
{
    const auto count_down = [](unsigned m) {
        while (m != 0u) {
            m = m - 2u;
        }
        return 1u;
    };
    return count_down(n);
}

// No loop of its own: it returns where the function it calls does.
verified unsigned calls_stepped(unsigned n)
    ensures (result == 1u && n % 2u == 0u)
{
    return stepped_while(n);
}

int main() {
    return stepped_inline(4u) + stepped_template<unsigned>(4u) + Wheel<unsigned>{}.stepped(4u) == 3u &&
                   stepped_while(4u) + stepped_for(4u) + stepped_do(4u) + counted_down(4u) + stepped_lambda(4u) +
                           calls_stepped(4u) ==
                       6u
               ? 0
               : 1;
}
