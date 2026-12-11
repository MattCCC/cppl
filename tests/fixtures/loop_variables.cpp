#include <cstdio>

// A `while` or `for` condition that declares a variable declares it anew at
// each iteration's head, initializes it, effects included, and tests it, and
// the iteration sees it (C++ [stmt.while], [stmt.for]). The refused twins are
// `negative/loop_variable_*.cpp`, driven by `negative/loop_variables.sh`.

verified unsigned while_counted(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    unsigned n = x;
    while (unsigned v = n)
        invariant (n <= x)
        decreases (n)
    {
        n = v - 1u;
    }
    return n;
}

verified unsigned for_counted(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned n = x;
    unsigned steps = 0u;
    for (; unsigned v = n; ++steps)
        invariant (n <= x && steps + n == x)
        decreases (n)
    {
        n = v - 1u;
    }
    return steps;
}

// The initializer's effect happens at every head, the last one included.
verified unsigned while_effect(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned n = x;
    unsigned seen = 0u;
    while (unsigned v = n--)
        invariant (seen + n + 1u == x + 1u && n <= x)
        decreases (n + 1u)
    {
        seen = seen + (v - v) + 1u;
        if (n == 0u) {
            break;
        }
    }
    return seen;
}

verified unsigned while_flag(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    unsigned n = x;
    while (bool more = n > 0u)
        invariant (n <= x)
        decreases (n)
    {
        n = more ? n - 1u : n;
    }
    return n;
}

int main() {
    std::printf("%u %u %u %u %u\n", while_counted(7u), for_counted(8u), while_effect(9u), while_effect(0u),
                while_flag(5u));
    return 0;
}
