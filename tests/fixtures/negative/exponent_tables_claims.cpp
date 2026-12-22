// The tables of fixtures/exponent_tables.cpp with one entry false: at 18 the
// quotient is taken by 10^17, so ten to the eighteenth gives 10, not 1. Carried
// from an equal unknown, or built by the loop whose invariant states the true
// table, the claim is refused with its counterexample (SPEC.md VERIFIED-008,
// LOOP-002, CASE-015). Driven by negative/exponent_tables.sh.
#include <cstdint>

#define CPPL_TEN_TO(value, base, exponent)                                                                      \
    ((exponent) >= 0 && (exponent) <= 18 && ((exponent) == 0 ==> (value) == (base)) &&                          \
     ((exponent) == 1 ==> ((value) % 10 == 0 && (value) / 10 == (base))) &&                                     \
     ((exponent) == 2 ==> ((value) % 100 == 0 && (value) / 100 == (base))) &&                                   \
     ((exponent) == 3 ==> ((value) % 1000 == 0 && (value) / 1000 == (base))) &&                                 \
     ((exponent) == 4 ==> ((value) % 10000 == 0 && (value) / 10000 == (base))) &&                               \
     ((exponent) == 5 ==> ((value) % 100000 == 0 && (value) / 100000 == (base))) &&                             \
     ((exponent) == 6 ==> ((value) % 1000000 == 0 && (value) / 1000000 == (base))) &&                           \
     ((exponent) == 7 ==> ((value) % 10000000 == 0 && (value) / 10000000 == (base))) &&                         \
     ((exponent) == 8 ==> ((value) % 100000000 == 0 && (value) / 100000000 == (base))) &&                       \
     ((exponent) == 9 ==> ((value) % 1000000000 == 0 && (value) / 1000000000 == (base))) &&                     \
     ((exponent) == 10 ==> ((value) % 10000000000 == 0 && (value) / 10000000000 == (base))) &&                  \
     ((exponent) == 11 ==> ((value) % 100000000000 == 0 && (value) / 100000000000 == (base))) &&                \
     ((exponent) == 12 ==> ((value) % 1000000000000 == 0 && (value) / 1000000000000 == (base))) &&              \
     ((exponent) == 13 ==> ((value) % 10000000000000 == 0 && (value) / 10000000000000 == (base))) &&            \
     ((exponent) == 14 ==> ((value) % 100000000000000 == 0 && (value) / 100000000000000 == (base))) &&          \
     ((exponent) == 15 ==> ((value) % 1000000000000000 == 0 && (value) / 1000000000000000 == (base))) &&        \
     ((exponent) == 16 ==> ((value) % 10000000000000000 == 0 && (value) / 10000000000000000 == (base))) &&      \
     ((exponent) == 17 ==> ((value) % 100000000000000000 == 0 && (value) / 100000000000000000 == (base))) &&    \
     ((exponent) == 18 ==> ((value) % 1000000000000000000 == 0 && (value) / 1000000000000000000 == (base))))

#define CPPL_TEN_TO_ONE_OFF(value, base, exponent)                                                              \
    ((exponent) >= 0 && (exponent) <= 18 && ((exponent) == 0 ==> (value) == (base)) &&                          \
     ((exponent) == 1 ==> ((value) % 10 == 0 && (value) / 10 == (base))) &&                                     \
     ((exponent) == 2 ==> ((value) % 100 == 0 && (value) / 100 == (base))) &&                                   \
     ((exponent) == 3 ==> ((value) % 1000 == 0 && (value) / 1000 == (base))) &&                                 \
     ((exponent) == 4 ==> ((value) % 10000 == 0 && (value) / 10000 == (base))) &&                               \
     ((exponent) == 5 ==> ((value) % 100000 == 0 && (value) / 100000 == (base))) &&                             \
     ((exponent) == 6 ==> ((value) % 1000000 == 0 && (value) / 1000000 == (base))) &&                           \
     ((exponent) == 7 ==> ((value) % 10000000 == 0 && (value) / 10000000 == (base))) &&                         \
     ((exponent) == 8 ==> ((value) % 100000000 == 0 && (value) / 100000000 == (base))) &&                       \
     ((exponent) == 9 ==> ((value) % 1000000000 == 0 && (value) / 1000000000 == (base))) &&                     \
     ((exponent) == 10 ==> ((value) % 10000000000 == 0 && (value) / 10000000000 == (base))) &&                  \
     ((exponent) == 11 ==> ((value) % 100000000000 == 0 && (value) / 100000000000 == (base))) &&                \
     ((exponent) == 12 ==> ((value) % 1000000000000 == 0 && (value) / 1000000000000 == (base))) &&              \
     ((exponent) == 13 ==> ((value) % 10000000000000 == 0 && (value) / 10000000000000 == (base))) &&            \
     ((exponent) == 14 ==> ((value) % 100000000000000 == 0 && (value) / 100000000000000 == (base))) &&          \
     ((exponent) == 15 ==> ((value) % 1000000000000000 == 0 && (value) / 1000000000000000 == (base))) &&        \
     ((exponent) == 16 ==> ((value) % 10000000000000000 == 0 && (value) / 10000000000000000 == (base))) &&      \
     ((exponent) == 17 ==> ((value) % 100000000000000000 == 0 && (value) / 100000000000000000 == (base))) &&    \
     ((exponent) == 18 ==> ((value) % 1000000000000000000 == 0 && (value) / 100000000000000000 == (base))))

verified std::int64_t carried_one_off(int exponent, int step, std::int64_t power)
    expects (step == exponent && CPPL_TEN_TO(power, 1, step))
    ensures (CPPL_TEN_TO_ONE_OFF(result, 1, exponent))
{
    return power;
}

verified std::int64_t power_of_ten_one_off(int exponent)
    expects (exponent >= 0 && exponent <= 18)
    ensures (CPPL_TEN_TO_ONE_OFF(result, 1, exponent))
{
    std::int64_t power = 1;
    for (int step = 0; step < exponent; step += 1)
        invariant (step >= 0 && step <= exponent && exponent <= 18 && CPPL_TEN_TO(power, 1, step))
        decreases (static_cast<unsigned>(exponent - step))
    {
        power *= 10;
    }
    return power;
}

int main() {
    return carried_one_off(0, 0, 1) == power_of_ten_one_off(0) ? 0 : 1;
}
