// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// The table runs one row past int64: where done is 18 power is 10^18, and
// 10^19 leaves int64. The twin is power_of_ten in fixtures/quotient_bounds.cpp,
// whose exponent stops at 18.
#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

verified pure std::int64_t power_of_ten_too_far(int exponent)
    expects(exponent >= 0 && exponent <= 19)
    ensures(true)
{
    std::int64_t power = 1;
    int done = 0;
    while (done < exponent)
        invariant(0 <= done && done <= exponent && exponent <= 19 &&
                  (done == 0 ==> power == 1) &&
                  (done == 1 ==> power == 10) &&
                  (done == 2 ==> power == 100) &&
                  (done == 3 ==> power == 1000) &&
                  (done == 4 ==> power == 10000) &&
                  (done == 5 ==> power == 100000) &&
                  (done == 6 ==> power == 1000000) &&
                  (done == 7 ==> power == 10000000) &&
                  (done == 8 ==> power == 100000000) &&
                  (done == 9 ==> power == 1000000000) &&
                  (done == 10 ==> power == 10000000000) &&
                  (done == 11 ==> power == 100000000000) &&
                  (done == 12 ==> power == 1000000000000) &&
                  (done == 13 ==> power == 10000000000000) &&
                  (done == 14 ==> power == 100000000000000) &&
                  (done == 15 ==> power == 1000000000000000) &&
                  (done == 16 ==> power == 10000000000000000) &&
                  (done == 17 ==> power == 100000000000000000) &&
                  (done == 18 ==> power == 1000000000000000000))
        decreases(static_cast<unsigned>(exponent - done))
    {
        power = power * 10;
        done = done + 1;
    }
    return power;
}

int main()
{
    return power_of_ten_too_far(3) == 1000 ? 0 : 1;
}
