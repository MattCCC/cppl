// SPEC: ERASE-019, LAW-008
// TRUST.md TCB-SOURCE-010
// The Law completes a specialization of `std::hash` that a third party's partial
// specialization gives, whose base defines a friend that `library::defined<0>()`
// finds in the program verified alone: the program run returns 0. It is refused,
// whether or not that header is a system header.
#include "injected_friends.hpp"

law hashed(unsigned x)
    proves (sizeof(std::hash<library::Kept<unsigned>>) == 1u || x == x);

enum class E : unsigned { A = library::defined<0>() ? 1u : 0u };

verified unsigned which()
    ensures (result == 1u)
{
    return static_cast<unsigned>(E::A);
}

int main() {
    return which() == 1u ? 0 : 1;
}
