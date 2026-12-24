// SPEC: ERASE-019, LAW-008
// TRUST.md TCB-SOURCE-010
// The comparison of the Law considers an operator template of a third party's
// header, whose deduction defines a friend that `library::defined<0>()` finds in
// the program verified alone: the program run returns 0. It is refused, whether
// or not that header is a system header.
#include "injected_friends.hpp"

law red_is_red(library::Color color)
    proves ((color == 0u) == (color == 0u));

enum class E : unsigned { A = library::defined<0>() ? 1u : 0u };

verified unsigned which()
    ensures (result == 1u)
{
    return static_cast<unsigned>(E::A);
}

int main() {
    return which() == 1u ? 0 : 1;
}
