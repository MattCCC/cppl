// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// Rounding that starts one short of half the divisor: with a divisor of 1 the
// magnitude 0 already counts, and INT64_MIN - 1 leaves int64. The twin is
// round_half_away_by_magnitude in fixtures/quotient_bounds.cpp, which steps
// from zero only where the magnitude reaches the divisor.
#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

verified pure std::int64_t round_half_away_early(std::int64_t value, std::int64_t divisor)
    expects(divisor > 0 && divisor <= INT64_MAX_VALUE / 2)
    ensures(true)
{
    const std::int64_t truncated = value / divisor;
    const std::int64_t left_over = value % divisor;
    const std::int64_t magnitude = left_over < 0 ? -(2 * left_over) : 2 * left_over;
    if (magnitude < divisor - 1)
    {
        return truncated;
    }
    return value < 0 ? truncated - 1 : truncated + 1;
}

int main()
{
    return round_half_away_early(24, 10) == 2 ? 0 : 1;
}
