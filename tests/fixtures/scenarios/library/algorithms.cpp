// SPEC: STDMODEL-001, DEFINEDBEHAVIOR-018
// Small library functions, whose preconditions are easy to miss.
#include <algorithm>
#include <cstdlib>
#include <limits>
#include <numeric>
#include <utility>

verified int true_minimum(int a, int b)
    ensures (result <= a && result <= b && (result == a || result == b))
{
    return std::min(a, b);
}

verified int false_minimum_is_the_first(int a, int b)
    ensures (result == a)
{
    return std::min(a, b);
}

verified int true_clamped(int x)
    ensures (0 <= result && result <= 10)
{
    return std::clamp(x, 0, 10);
}

verified int false_clamped_between_any_bounds(int x, int low, int high)
    ensures (true)
{
    return std::clamp(x, low, high);
}

verified int true_clamped_between_ordered_bounds(int x, int low, int high)
    expects (low <= high)
    ensures (low <= result && result <= high)
{
    return std::clamp(x, low, high);
}

verified int false_absolute_value(int x)
    ensures (result >= 0)
{
    return std::abs(x);
}

verified int true_absolute_value(int x)
    expects (x > std::numeric_limits<int>::min())
    ensures (result >= 0)
{
    return std::abs(x);
}

verified unsigned true_greatest_common_divisor()
    ensures (result == 6u)
{
    const unsigned a = 54u;
    const unsigned b = 24u;
    return std::gcd(a, b);
}

verified unsigned true_greatest_common_divisor_with_zero()
    ensures (result == 5u)
{
    const unsigned a = 5u;
    const unsigned b = 0u;
    return std::gcd(a, b);
}

verified unsigned true_exchange_gives_the_old_value()
    ensures (result == 1u)
{
    unsigned x = 1u;
    return std::exchange(x, 5u);
}

verified unsigned true_swap()
    ensures (result == 2u)
{
    unsigned a = 1u;
    unsigned b = 2u;
    std::swap(a, b);
    return a;
}

verified int true_limits()
    ensures (result == 2147483647)
{
    return std::numeric_limits<int>::max();
}

// `min` of a floating type is its smallest positive number, not the least.
verified int true_lowest_integer()
    ensures (result == -2147483647 - 1)
{
    return std::numeric_limits<int>::lowest();
}

verified unsigned true_midpoint()
    ensures (result == 4294967294u)
{
    const unsigned a = 4294967293u;
    const unsigned b = 4294967295u;
    return std::midpoint(a, b);
}
