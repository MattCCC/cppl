// SPEC: EXPR-002, EXPR-020
// Refused: `(count = 1u) + r`: the reference parameter may name the member written.
// The accepted counterpart is fixtures/nested_effects.cpp.

struct Counter {
    unsigned count;

    verified unsigned reset_beside(unsigned& r)
        ensures (result == 1u + r)
    {
        unsigned y = (count = 1u) + r;
        return y;
    }
};

int main() {
    return 0;
}
