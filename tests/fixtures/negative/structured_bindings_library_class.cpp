// SPEC: CONSTRUCT-112
// Refused: a class the standard library declares, such as 'std::pair', may
// be decomposed through its tuple-like interface, whose 'get' is not
// modeled.
// The accepted counterpart is fixtures/structured_bindings.cpp.
#include <utility>

verified unsigned first_of(std::pair<unsigned, unsigned> pair)
    ensures (result == pair.first)
{
    auto [a, b] = pair;
    return a;
}

int main() {
    return 0;
}
