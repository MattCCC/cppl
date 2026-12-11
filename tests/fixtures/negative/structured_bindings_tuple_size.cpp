// SPEC: CONSTRUCT-112
// Refused: a program that specializes 'std::tuple_size' may decompose a
// class of its own through 'get', which here swaps the members, so no
// decomposition of it is modeled as member-wise.
// The accepted counterpart is fixtures/structured_bindings.cpp.
#include <cstddef>
#include <utility>

struct Swapped {
    unsigned x;
    unsigned y;
};

template <std::size_t I> unsigned get(const Swapped& s) {
    return I == 0 ? s.y : s.x;
}

template <> struct std::tuple_size<Swapped> : std::integral_constant<std::size_t, 2> {};

template <std::size_t I> struct std::tuple_element<I, Swapped> {
    using type = unsigned;
};

verified unsigned first_name(Swapped s)
    ensures (result == s.x)
{
    auto [d, e] = s;
    return d;
}

int main() {
    return 0;
}
