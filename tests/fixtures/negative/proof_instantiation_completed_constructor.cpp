// SPEC: ERASE-019
// The accepted half's class holding a specialization its definition completes,
// but the held template declares a constructor. A use that constructs a Holder
// names no member of Built<0>, yet the constructor Holder declares implicitly
// calls it, which instantiates it, and with it Set<0>. The class is refused
// where overload resolution for the contract's `==` considers the operator
// taking it.
#include "../include/stateful_friend.hpp"

#include <cstdio>

template <int N> struct Built {
    unsigned value;
    Built() : value(0u * static_cast<unsigned>(sizeof(Set<N>))) {}
};

struct Holder {
    Built<0> held;
};

inline bool operator==(const Holder& left, const Holder& right)
{
    return left.held.value == right.held.value;
}

enum class Switch : unsigned { off = 0u, on = 1u };

verified unsigned keep(unsigned value, Switch s)
    ensures (s == Switch::off ==> result == value)
{
    return value;
}

enum class E : unsigned { A = defined<0>() ? 1u : 0u };

verified unsigned which()
    ensures (result == 0u)
{
    return static_cast<unsigned>(E::A);
}

int main()
{
    std::printf("%u %u\n", which(), keep(5u, Switch::off));
    return 0;
}
