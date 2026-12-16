// SPEC: CONSTRUCT-112
// Refused: a class the standard library declares, other than a pair, a tuple
// or an array, such as 'std::div_t', may be decomposed through its tuple-like
// interface, whose 'get' is not modeled.
// The accepted counterpart is fixtures/structured_bindings.cpp.
#include <cstdlib>

verified int first_of(std::div_t pair)
    ensures (result == pair.quot)
{
    auto [a, b] = pair;
    return a;
}

int main() {
    return 0;
}
