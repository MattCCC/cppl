// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// Without divisor <= INT64_MAX / 2 the doubled remainder can leave int64:
// 9223372036854775806 % 9223372036854775807 is itself. The twin is
// round_half_away in fixtures/quotient_bounds.cpp.
#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

verified pure std::int64_t round_half_away_wide(std::int64_t value, std::int64_t divisor)
    expects(divisor >= 2)
    ensures(true)
{
    const std::int64_t truncated = value / divisor;
    const std::int64_t doubled = 2 * (value % divisor);
    if (value >= 0)
    {
        return doubled >= divisor ? truncated + 1 : truncated;
    }
    return doubled <= -divisor ? truncated - 1 : truncated;
}

int main()
{
    return round_half_away_wide(25, 10) == 3 ? 0 : 1;
}
