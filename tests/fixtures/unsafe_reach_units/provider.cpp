// SPEC: UNSAFE-003, TUBOUND-003
// TRUST.md TCB-UNSAFE-004
#include "provider.hpp"

unsigned shared = 7u;

verified void poke() noexcept
    ensures (true)
{
    unsafe {
        ++shared;
    }
}
