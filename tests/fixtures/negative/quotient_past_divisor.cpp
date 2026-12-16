// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// A part past the whole lets the share scaled by it leave int64. The twin is
// part_of_share in fixtures/quotient_bounds.cpp, whose part is at most the
// whole.
#include <cstdint>

verified pure std::int64_t part_past_share(std::int64_t value, std::int64_t whole, std::int64_t part)
    expects(whole > 0 && 0 <= part)
    ensures(true)
{
    return value / whole * part;
}

int main()
{
    return part_past_share(100, 7, 8) == 112 ? 0 : 1;
}
