// SPEC: ERASE-019
// The accepted half's class holding a specialization its definition completes,
// but the held template declares a virtual function. Its definition is
// instantiated wherever the class's virtual table is needed, as by a use that
// constructs a Holder, which names no member of Viewer<0>, and instantiating it
// instantiates Set<0>. The class is refused where overload resolution for the
// contract's `==` considers the operator taking it.
#include "../include/stateful_friend.hpp"

#include <cstdio>

template <int N> struct Viewer {
    unsigned value = 0u;
    virtual unsigned size() const
    {
        return sizeof(Set<N>);
    }
};

struct Holder {
    Viewer<0> held;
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
