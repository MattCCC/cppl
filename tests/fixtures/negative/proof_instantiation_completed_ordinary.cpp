// SPEC: ERASE-019
// A class of the program's own holding another that is no specialization, and
// which declares a member template. Only a specialization a class completes is
// judged by what its template defines on demand; Inner is judged as any class
// of the program's own, member templates included. The class is refused where
// overload resolution for the contract's `==` considers the operator taking it.
#include "../include/stateful_friend.hpp"

#include <cstdio>

struct Inner {
    unsigned value = 0u;

    template <int N> constexpr unsigned plus() const
    {
        return value + static_cast<unsigned>(sizeof(Set<N>)) * 0u;
    }
};

struct Holder {
    Inner held;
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
