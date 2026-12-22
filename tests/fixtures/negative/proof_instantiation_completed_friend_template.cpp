// SPEC: ERASE-019
// The accepted half's class holding a specialization its definition completes,
// but the held template befriends a function template. Argument-dependent
// lookup finds it for a call whose argument's type has Paired<0> among its
// template arguments, and deducing it instantiates its signature where no use
// names Paired<0>. The class is refused where overload resolution for the
// contract's `==` considers the operator taking it.
#include "../include/stateful_friend.hpp"

#include <cstdio>

template <int N> struct Paired {
    unsigned value = 0u;
    template <class T> friend constexpr bool measured(Paired, T)
    {
        return sizeof(Set<N>) == 0u;
    }
};

struct Holder {
    Paired<0> held;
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
