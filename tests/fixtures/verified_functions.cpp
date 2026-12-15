#include "include/verified_contract.hpp"

pure unsigned input(unsigned x) {
    return x;
}

verified unsigned identity(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned inc(unsigned x)
    ensures (result == x + 1u)
{
    return x + 1u;
}

verified unsigned zero_if_zero(unsigned x)
    expects (x == 0u)
    ensures (result == 0u)
{
    return x;
}

verified unsigned one_if_zero(unsigned x)
    expects (x == 0u)
    ensures (result == 1u)
{
    return x + 1u;
}

verified unsigned first(unsigned x, unsigned y)
    ensures (result == x)
{
    return x;
}

verified unsigned second(unsigned x, unsigned y)
    ensures (result == y)
{
    return y;
}

verified unsigned equal_inputs(unsigned x, unsigned y)
    expects (x == y)
    ensures (result == y + 1u)
{
    return x + 1u;
}

verified unsigned from_pure(unsigned x)
    ensures (result == x)
{
    return input(x);
}

verified unsigned constant(void)
    ensures (result == 7u)
{
    return 7u;
}

namespace nested {
verified pure int identity(int x)
    ensures (result == x)
{
    return x;
}
verified unsigned identity(unsigned x)
    ensures (result == x)
{
    return x;
}
} // namespace nested

// A contract may name types that come from a template, including dependent
// names spelled through it. The function itself is not a template: its clauses
// are projected under whatever header the declaration stands under, so the
// names a clause mentions resolve exactly as they do in the declaration
// (SPEC.md 42, Annex G.1).
template <typename T> struct Traits {
    using type = T;
};

verified Traits<unsigned>::type twice(Traits<unsigned>::type x)
    expects (x < 100u)
    ensures (result == x + x)
{
    return x + x;
}

// SPEC: DECLCOVER-021
// An attribute that asserts nothing of the function is preserved, and a name is
// no attribute. Twin of `negative/asserting_attributes.cpp`.
[[nodiscard]] verified unsigned annotated(unsigned noreturn)
    ensures (result == noreturn)
{
    return noreturn;
}

__attribute__((noinline, cold)) verified unsigned outlined(unsigned x)
    ensures (result == x)
{
    return x;
}

law signed_identity(int x)
    proves (nested::identity(x) == x);
law constant_equality(unsigned x)
    expects (0u == x)
    proves (0u == 0u + 0u);

int main() {
    unsigned result = identity(41u);
    return result != 41u || inc(41u) != 42u || inc(~0u) != 0u || zero_if_zero(0u) != 0u || one_if_zero(0u) != 1u ||
           first(2u, 3u) != 2u || second(2u, 3u) != 3u || equal_inputs(4u, 4u) != 5u || from_pure(6u) != 6u ||
           constant() != 7u || nested::identity(8) != 8 || nested::identity(9u) != 9u || zero_if_zero(5u) != 5u ||
           imported::from_header(10u) != 10u || imported::next(11u) != 11u || twice(12u) != 24u ||
           annotated(13u) != 13u || outlined(14u) != 14u;
}
