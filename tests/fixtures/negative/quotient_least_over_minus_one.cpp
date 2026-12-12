// SPEC: ARITH-007, DEFINEDBEHAVIOR-001
// A divisor allowed to be -1 lets INT64_MIN / -1 leave int64. The twin is
// truncated_multiple in fixtures/quotient_bounds.cpp, which excludes the least
// dividend.
#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

verified pure std::int64_t truncated_multiple_of_any(std::int64_t value, std::int64_t divisor)
    expects(divisor != 0)
    ensures(true)
{
    return value / divisor * divisor;
}

int main()
{
    return truncated_multiple_of_any(17, 5) == 15 ? 0 : 1;
}
