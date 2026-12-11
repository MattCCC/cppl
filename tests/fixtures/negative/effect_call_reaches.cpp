// SPEC: EXPR-002
// Refused: `(v[0] = 1u) + x`: a write of a container's element beside a call,
// here the subscript itself, which this implementation does not order with it.
// The accepted counterpart is fixtures/nested_effects.cpp.
#include <vector>

verified unsigned element_beside_call(unsigned x)
    expects (x < 100u)
    ensures (result == 1u + x)
{
    std::vector<unsigned> v;
    v.push_back(0u);
    unsigned y = (v[0] = 1u) + x;
    return y;
}

int main() {
    return 0;
}
