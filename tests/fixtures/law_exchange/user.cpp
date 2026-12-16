// States the law of `steps.hpp` and has no proof of it. What it defines before
// the header gives every definition the law depends on another number than
// `prover.cpp` gives it.
pure unsigned later(unsigned x) {
    return x + 1u;
}

law later_follows(unsigned x)
    expects (x < 10u)
    proves (later(x) == x + 1u);

#include "steps.hpp"

unsigned used_here() {
    return later(scaled_oblong(2u, 3u));
}
