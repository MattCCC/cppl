// SPEC: UNSAFE-003, VERIFIED-042, TUBOUND-003
// TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-004
//
// The unsafe block runs one unit away and two units away. Each contract is
// false: the block writes `shared`, which `r` may name, and the callee left the
// address of the object it returned with one that writes it.
#include "../../unsafe_reach_units/middle.hpp"
#include "../../unsafe_reach_units/provider.hpp"

verified void one_unit_away(unsigned& r)
    ensures (r == old(r))
{
    poke();
}

verified void two_units_away(unsigned& r)
    ensures (r == old(r))
{
    outer();
}

verified unsigned an_object_it_kept()
    ensures (result == 1u)
{
    Pair p = make();
    outer();
    p.second = 1u;
    return p.first;
}

int main() {
    const unsigned before = shared;
    two_units_away(shared);
    return shared == before ? 0 : 1;
}
