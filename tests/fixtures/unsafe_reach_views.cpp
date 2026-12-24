// SPEC: UNSAFE-003, UNSAFE-005, VERIFIED-042, STDMODEL-015
// TRUST.md TCB-UNSAFE-004
//
// What still holds of a view after a call whose callee runs an unsafe block.
// The false neighbours stand in negative/unsafe_reach/views.cpp.
#include <span>
#include <vector>

namespace {
unsigned* kept = nullptr;
} // namespace

verified void tick()
    ensures (true)
{
    unsafe {
        if (kept != nullptr) {
            *kept = 99u;
        }
    }
}

verified unsigned lowest(std::span<const unsigned> s)
    expects (readable(s))
    expects (s.size() >= 1u)
    ensures (result <= 7u)
{
    return s[0] & 7u;
}

// The view itself is the callee's own copy, whose length nobody changes.
verified bool length(std::span<const unsigned> s)
    expects (s.size() == 1u)
    ensures (result)
{
    tick();
    return s.size() == 1u;
}

verified unsigned owed_before(std::span<const unsigned> s)
    expects (readable(s))
    expects (s.size() >= 1u)
    ensures (result <= 7u)
{
    const unsigned x = lowest(s);
    tick();
    return x;
}

// Storage of this body's own, which no unsafe code was handed.
verified unsigned over_a_local()
    ensures (result == 1u)
{
    const std::vector<unsigned> v{1u, 2u};
    const std::span<const unsigned> s(v);
    tick();
    return s[0];
}

verified unsigned lent_afterwards()
    ensures (result <= 7u)
{
    const std::vector<unsigned> v{1u, 2u};
    tick();
    return lowest(v);
}

int main() {
    unsigned shared = 7u;
    kept = &shared;
    if (!length(std::span<const unsigned>(&shared, 1)) || shared != 99u) {
        return 1;
    }
    shared = 6u;
    if (owed_before(std::span<const unsigned>(&shared, 1)) != 6u) {
        return 2;
    }
    if (over_a_local() != 1u || lent_afterwards() != 1u) {
        return 3;
    }
    return 0;
}
