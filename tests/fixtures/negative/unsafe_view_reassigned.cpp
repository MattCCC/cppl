// SPEC: UNSAFE-003, UNSAFE-005
// A view parameter this body does not track has one value throughout it, so an
// unsafe block that may change it is refused rather than followed by a stale
// value. Assigning a class object is a call of its `operator=` on it, and
// changes it as surely as writing a member does: `s` below views two elements
// after the block, and the claim that it views one must not be proven.
#include <span>

unsigned other_storage[2] = {7u, 8u};

verified unsigned count(std::span<const unsigned> s)
    expects (s.size() == 1u)
    ensures (result == 1u)
{
    unsafe {
        s = std::span<const unsigned>(other_storage, 2);
    }
    return static_cast<unsigned>(s.size());
}

int main() {
    unsigned five[1] = {5u};
    return count(std::span<const unsigned>(five, 1)) == 1u ? 0 : 1;
}
