// SPEC: LOOP-001
// One row of the table is wrong: 100 * 10 is 1000, not 1001, so the invariant
// is not preserved from done == 2. The twin is power_of_ten in
// fixtures/quotient_bounds.cpp.
#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

verified pure std::int64_t power_of_ten_misstated(int exponent)
    expects(exponent >= 0 && exponent <= 4)
    ensures(true)
{
    std::int64_t power = 1;
    int done = 0;
    while (done < exponent)
        invariant(0 <= done && done <= exponent && exponent <= 4 &&
                  (done == 0 ==> power == 1) &&
                  (done == 1 ==> power == 10) &&
                  (done == 2 ==> power == 100) &&
                  (done == 3 ==> power == 1001) &&
                  (done == 4 ==> power == 10010))
        decreases(static_cast<unsigned>(exponent - done))
    {
        power = power * 10;
        done = done + 1;
    }
    return power;
}

int main()
{
    return power_of_ten_misstated(3) == 1000 ? 0 : 1;
}
