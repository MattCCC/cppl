// SPEC: ERASE-019
// The accepted half's class holding a specialization its definition completes,
// but the held template initializes its data member with more than a literal.
// Completing Loader<0> leaves the initializer uninstantiated: the first use
// that default-constructs a Holder instantiates it, and with it Set<0>. That
// use is not followed, so the class is refused where overload resolution for
// the contract's `==` considers the operator taking it.
#include "../include/stateful_friend.hpp"

#include <cstdio>

template <int N> struct Loader {
    unsigned size = sizeof(Set<N>);
};

struct Holder {
    Loader<0> held;
};

inline bool operator==(const Holder& left, const Holder& right)
{
    return left.held.size == right.held.size;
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
