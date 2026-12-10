// A path that throws owes nothing, but every path that returns still owes the
// postcondition (SPEC.md 33). Accepted twin: fixtures/exceptions.cpp.

#include <stdexcept>

verified int positive(int x)
    ensures (result > 0)
{
    if (x < 0)
        throw std::invalid_argument("negative");
    return x;
}

int main() {
    return 0;
}
