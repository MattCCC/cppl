// Ordinary C++: `existential.cpp` erased by hand as SPEC.md Annex M says it erases.
// Every Law and proof is gone whole, and with them every existential: a witness
// is proof-domain evidence and leaves nothing to compute, store or search for
// (EXISTS-002). `pure` and `verified` leave their functions as written, and
// every clause is gone.
#include <cstdio>

unsigned add_one(unsigned x) {
    return x + 1u;
}

unsigned predecessor(unsigned x) {
    return x - 1u;
}

unsigned bounded(unsigned x) {
    return predecessor(x);
}

int main() {
    std::printf("%u %u\n", predecessor(7u), bounded(42u));
    return 0;
}
