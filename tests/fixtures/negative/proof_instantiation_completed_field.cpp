// SPEC: ERASE-019
// The accepted half's class holding a specialization its definition completes,
// at an argument that names Set<0> only as a member type, but the
// specialization holds a pointer to it, which completing Carrier<Wrapper> does
// not complete. The data members a completed specialization holds are checked
// at the types it holds them. The class is refused where overload resolution
// for the contract's `==` considers the operator taking it.
#include "../include/stateful_friend.hpp"

#include <cstdio>

struct Wrapper {
    using Payload = Set<0>;
};

template <class T> struct Carrier {
    typename T::Payload* item = nullptr;
};

struct Holder {
    Carrier<Wrapper> held;
};

inline bool operator==(const Holder& left, const Holder& right)
{
    return left.held.item == right.held.item;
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
