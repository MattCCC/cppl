// SPEC: UNSAFE-003, TUBOUND-003
// TRUST.md TCB-UNSAFE-002, TCB-UNSAFE-004
#include "middle.hpp"

#include "provider.hpp"

namespace {
unsigned* kept = nullptr;
} // namespace

verified void outer()
    ensures (true)
{
    poke();
    unsafe {
        if (kept != nullptr) {
            *kept = 99u;
        }
    }
}

verified void quiet() noexcept
    ensures (true)
{}

verified Pair make()
    ensures (result.first == 1u)
{
    Pair p{1u, 2u};
    unsafe {
        kept = &p.first;
    }
    p.first = 1u;
    return p;
}

verified Pair plain()
    ensures (result.first == 1u)
{
    const Pair p{1u, 2u};
    return p;
}
