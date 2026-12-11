// SPEC: UNSAFE-003, UNSAFE-005
// An operator call passes its object first and the arguments of the
// operator's own parameters after it, so a parameter handed to an operator's
// reference parameter inside an unsafe block may be changed there, as one
// handed to a named function's may: `set(s)` below rebinds `s` to view two
// elements, and the claim that it views one must not be proven.
#include <span>

unsigned other_storage[2] = {7u, 8u};

struct Setter {
    void operator()(std::span<const unsigned>& out) const {
        out = std::span<const unsigned>(other_storage, 2);
    }
};

verified unsigned count(std::span<const unsigned> s, const Setter& set)
    expects (s.size() == 1u)
    ensures (result == 1u)
{
    unsafe {
        set(s);
    }
    return static_cast<unsigned>(s.size());
}

int main() {
    unsigned five[1] = {5u};
    return count(std::span<const unsigned>(five, 1), Setter{}) == 1u ? 0 : 1;
}
