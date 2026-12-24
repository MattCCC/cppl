#pragma once

// Functions defined in a header, which every unit that includes it compiles.
// The loop of each reaches an even `n` alone: where one returns `n` is even, as
// its contract states, and for an odd `n` none of them returns.

inline verified unsigned stepped_inline(unsigned n)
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

template <typename T>
verified unsigned stepped_template(T n)
    ensures (result == 1u && n % 2u == 0u)
{
    T i = 0u;
    while (i != n)
        invariant (i % 2u == 0u)
    {
        i = i + 2u;
    }
    return 1u;
}

template <typename T> struct Wheel {
    verified unsigned stepped(T n) const
        ensures (result == 1u && n % 2u == 0u)
    {
        T i = 0u;
        while (i != n)
            invariant (i % 2u == 0u)
        {
            i = i + 2u;
        }
        return 1u;
    }
};
