// SPEC: ERASE-019, LAW-008
// TRUST.md TCB-SOURCE-010
// The Law completes a member template of a third party's class, which stands
// outside every namespace and whose base defines a friend that
// `library::defined<0>()` finds in the program verified alone: the program run
// returns 0. It is refused, whether or not that header is a system header.
#include "injected_friends.hpp"

law sized(unsigned x)
    proves (sizeof(Tools::Inner<unsigned>) == 1u || x == x);

enum class E : unsigned { A = library::defined<0>() ? 1u : 0u };

verified unsigned which()
    ensures (result == 1u)
{
    return static_cast<unsigned>(E::A);
}

int main() {
    return which() == 1u ? 0 : 1;
}
