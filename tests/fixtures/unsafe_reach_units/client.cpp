// SPEC: UNSAFE-003, VERIFIED-042, TUBOUND-003
// TRUST.md TCB-UNSAFE-004
//
// What holds after a call of a function another unit verified: the interface of
// that unit records whether its contract rests on an unsafe block. The false
// neighbours stand in negative/unsafe_reach/client.cpp.
#include "middle.hpp"
#include "provider.hpp"

verified void recorded_without_any(unsigned& r)
    ensures (r == old(r))
{
    quiet();
}

verified unsigned read_before(unsigned& r)
    ensures (result == old(r))
{
    const unsigned before = r;
    outer();
    return before;
}

verified unsigned returned_by_a_quiet_one()
    ensures (result == 1u)
{
    Pair p = plain();
    outer();
    p.second = 1u;
    return p.first;
}

int main() {
    const unsigned before = shared;
    recorded_without_any(shared);
    if (shared != before) {
        return 1;
    }
    if (read_before(shared) != before || shared == before) {
        return 2;
    }
    return returned_by_a_quiet_one() == 1u ? 0 : 3;
}
