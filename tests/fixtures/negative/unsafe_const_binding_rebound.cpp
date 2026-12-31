// SPEC: UNSAFE-003, UNSAFE-005
// A `const` reference an unsafe block binds to a parameter keeps nothing once
// the block casts the `const` away: the parameter is assigned through it. `s`
// below views two elements after the block, and the claim that it views one
// must not be proven.
#include <span>

unsigned other_storage[2] = {7u, 8u};

verified unsigned count(std::span<const unsigned> s)
    expects (s.size() == 1u)
    ensures (result == 1u)
{
    unsafe {
        const std::span<const unsigned>& bound = s;
        const_cast<std::span<const unsigned>&>(bound) = std::span<const unsigned>(other_storage, 2);
    }
    return static_cast<unsigned>(s.size());
}

int main() {
    unsigned five[1] = {5u};
    return count(std::span<const unsigned>(five, 1)) == 1u ? 0 : 1;
}
