// SPEC: CONSTRUCT-112
// TRUST.md TCB-AGGREGATE-004
// A third party's header gives the tuple protocol to every class that asks for
// it, and `x` names what its `get` returns: the last member. The decomposition is
// refused, whether or not that header is a system header.
#include "tuple_protocol.hpp"

struct Pair {
    using reversed = void;
    unsigned first;
    unsigned second;
};

verified unsigned f(const Pair& pair)
    ensures (result == pair.first)
{
    const auto [x, y] = pair;
    return x;
}

int main() {
    return f(Pair{1u, 2u}) == 1u ? 0 : 1;
}
