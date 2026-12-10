// SPEC: STDMODEL-005
// Assigning an error replaces the value, so `value()` afterwards owes a state
// that no longer holds: twin of replaced in expected_operations.cpp.
#include <expected>

verified unsigned replaced(unsigned a, int e)
    ensures (result == a)
{
    std::expected<unsigned, int> x = a;
    x = std::unexpected(e);
    return x.value();
}
