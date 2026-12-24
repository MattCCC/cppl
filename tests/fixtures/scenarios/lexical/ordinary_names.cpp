// SPEC: WORD-001, SRCCOMPAT-001
// The words of C++L are ordinary names wherever C++ would read them as names.
#include <cstdio>

struct law {
    unsigned proof = 1u;
    unsigned type = 2u;
};

namespace verified_names {
unsigned pure = 3u;
unsigned ghost = 4u;
unsigned trusted = 5u;
} // namespace verified_names

unsigned expects(unsigned ensures) {
    return ensures;
}

unsigned cases(unsigned where, unsigned self) {
    const unsigned result = where + self;
    const unsigned old = result;
    return old;
}

enum class induction { exact, apply, refl, rewrite, assume };

template <typename forall> forall exists(forall invariant) {
    forall decreases = invariant;
    return decreases;
}

#define proves 7u

verified unsigned true_beside_the_names(unsigned x)
    ensures (result == x)
{
    return x;
}

int main() {
    const law l;
    const unsigned sum = l.proof + l.type + verified_names::pure + verified_names::ghost + verified_names::trusted +
                         expects(1u) + cases(1u, 2u) + exists(4u) + proves + static_cast<unsigned>(induction::rewrite) +
                         true_beside_the_names(0u);
    return sum == 33u ? 0 : 1;
}
