// SPEC: ERASE-019, LAW-008
// TRUST.md TCB-SOURCE-010
// The Law asks for the type of a call to a friend, which a third party's partial
// specialization of `std::less` defines and namespace `std` therefore holds. Its
// body defines another friend, which `library::defined<0>()` finds in the program
// verified alone: the program run returns 0. It is refused, whether or not that
// header is a system header.
#include "injected_friends.hpp"

law wide(library::Ordering ordering, unsigned x)
    proves (sizeof(width(ordering)) == 1u || x == x);

enum class E : unsigned { A = library::defined<0>() ? 1u : 0u };

verified unsigned which()
    ensures (result == 1u)
{
    return static_cast<unsigned>(E::A);
}

int main() {
    return which() == 1u ? 0 : 1;
}
