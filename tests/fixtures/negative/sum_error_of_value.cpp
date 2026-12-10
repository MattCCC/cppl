// SPEC: STDMODEL-005
// An expected constructed from a value holds no error, so `error()` owes a
// state that does not hold: twin of failed in expected_operations.cpp.
#include <expected>

verified int failed(unsigned a)
    ensures (result == 0)
{
    std::expected<unsigned, int> x = a;
    return x.error();
}
