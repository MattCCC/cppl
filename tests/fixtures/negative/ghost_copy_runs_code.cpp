// SPEC: GHOST-001
// Copying the parameter would print; erased, it would print nothing.
#include <cstdio>

struct Counted {
    unsigned value;
    explicit Counted(unsigned given) : value(given) {}
    Counted(const Counted& other) : value(other.value) {
        std::puts("copied");
    }
};

verified unsigned copies(const Counted& counted, unsigned x)
    ensures (result == x)
{
    ghost Counted before = counted;
    return x;
}

int main() {
    return static_cast<int>(copies(Counted{1u}, 2u));
}
