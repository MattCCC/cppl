// SPEC: ERASE-019
// A class of the program's own holding a pointer to Set<0>, which its
// definition does not complete. Only a base or data member whose type is a
// specialization is completed by the class's definition; a pointer member is
// judged by what it points to, as any other. The class is refused where
// overload resolution for the contract's `==` considers the operator taking it.
#include "../include/stateful_friend.hpp"

#include <cstdio>

struct Holder {
    Set<0>* item = nullptr;
};

inline bool operator==(const Holder& left, const Holder& right)
{
    return left.item == right.item;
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
