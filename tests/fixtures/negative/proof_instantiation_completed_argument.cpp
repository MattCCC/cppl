// SPEC: ERASE-019
// The accepted half's class holding a specialization its definition completes,
// of a template that holds a literal alone, but at Set<0>, which naming
// Boxed<Set<0>> does not complete. What a completed specialization is
// instantiated at is checked as any other use's is. The class is refused where
// overload resolution for the contract's `==` considers the operator taking it.
#include "../include/stateful_friend.hpp"

#include <cstdio>

template <class T> struct Boxed {
    unsigned value = 0u;
};

struct Holder {
    Boxed<Set<0>> held;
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
