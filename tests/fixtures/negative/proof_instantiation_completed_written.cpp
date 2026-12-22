// SPEC: ERASE-019
// The accepted half's class holding a specialization, which the author wrote
// out rather than the template's definition: Plain<0> is a class like any
// other, judged by what it declares, and it declares a member template, which
// overload resolution may deduce. The template Plain holds a literal alone, and
// is not what is judged. The class is refused where overload resolution for
// the contract's `==` considers the operator taking it.
#include "../include/stateful_friend.hpp"

#include <cstdio>

template <int N> struct Plain {
    unsigned value = 0u;
};

template <> struct Plain<0> {
    unsigned value = 0u;
    template <class T> unsigned measure(T) const
    {
        return static_cast<unsigned>(sizeof(Set<0>));
    }
};

struct Holder {
    Plain<0> held;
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
