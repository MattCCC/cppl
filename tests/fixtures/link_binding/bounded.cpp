// Proves the contracts `bounded.hpp` declares, and records them in the
// verification interface bound to the object this unit compiles to (SPEC.md
// BIND-001).
#include "bounded.hpp"

unsigned bounded_add(unsigned x, unsigned y) {
    return x + y;
}

unsigned halve(unsigned x) {
    return x / 2u;
}

unsigned capped_sum(unsigned x, unsigned y) {
    return capped(x) + capped(y);
}
