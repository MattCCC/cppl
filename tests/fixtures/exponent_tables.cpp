// A table of cases over an exponent, one for each power of ten int64 holds:
// `value` is `base` times 10^k when the exponent is k, stated by `%` and `/`
// (SPEC.md VERIFIED-008, LOOP-002, ARITH-007). The table is carried from one
// unknown to another the precondition makes equal, and through a loop whose
// invariant states it of the step count. Each case is an implication whose
// premise only arithmetic settles. Driven by e2e/exponent_tables.sh;
// negative/exponent_tables.sh refuses the twins in
// fixtures/negative/exponent_tables_claims.cpp.
#include <cstdint>

#define CPPL_TEN_TO(value, base, exponent)                                                                             \
    ((exponent) >= 0 && (exponent) <= 18 && ((exponent) == 0 ==> (value) == (base)) &&                                \
     ((exponent) == 1 ==> ((value) % 10 == 0 && (value) / 10 == (base))) &&                                           \
     ((exponent) == 2 ==> ((value) % 100 == 0 && (value) / 100 == (base))) &&                                         \
     ((exponent) == 3 ==> ((value) % 1000 == 0 && (value) / 1000 == (base))) &&                                       \
     ((exponent) == 4 ==> ((value) % 10000 == 0 && (value) / 10000 == (base))) &&                                     \
     ((exponent) == 5 ==> ((value) % 100000 == 0 && (value) / 100000 == (base))) &&                                   \
     ((exponent) == 6 ==> ((value) % 1000000 == 0 && (value) / 1000000 == (base))) &&                                 \
     ((exponent) == 7 ==> ((value) % 10000000 == 0 && (value) / 10000000 == (base))) &&                               \
     ((exponent) == 8 ==> ((value) % 100000000 == 0 && (value) / 100000000 == (base))) &&                             \
     ((exponent) == 9 ==> ((value) % 1000000000 == 0 && (value) / 1000000000 == (base))) &&                           \
     ((exponent) == 10 ==> ((value) % 10000000000 == 0 && (value) / 10000000000 == (base))) &&                        \
     ((exponent) == 11 ==> ((value) % 100000000000 == 0 && (value) / 100000000000 == (base))) &&                      \
     ((exponent) == 12 ==> ((value) % 1000000000000 == 0 && (value) / 1000000000000 == (base))) &&                    \
     ((exponent) == 13 ==> ((value) % 10000000000000 == 0 && (value) / 10000000000000 == (base))) &&                  \
     ((exponent) == 14 ==> ((value) % 100000000000000 == 0 && (value) / 100000000000000 == (base))) &&                \
     ((exponent) == 15 ==> ((value) % 1000000000000000 == 0 && (value) / 1000000000000000 == (base))) &&              \
     ((exponent) == 16 ==> ((value) % 10000000000000000 == 0 && (value) / 10000000000000000 == (base))) &&            \
     ((exponent) == 17 ==> ((value) % 100000000000000000 == 0 && (value) / 100000000000000000 == (base))) &&          \
     ((exponent) == 18 ==> ((value) % 1000000000000000000 == 0 && (value) / 1000000000000000000 == (base))))

// The table stated of `step` holds of `exponent` once the two are equal.
verified std::int64_t carried(int exponent, int step, std::int64_t power)
    expects (step == exponent && CPPL_TEN_TO(power, 1, step))
    ensures (CPPL_TEN_TO(result, 1, exponent))
{
    return power;
}

// Ten to `exponent`, built a step at a time.
verified std::int64_t power_of_ten(int exponent)
    expects (exponent >= 0 && exponent <= 18)
    ensures (CPPL_TEN_TO(result, 1, exponent))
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
    std::int64_t expected = 1;
    for (int exponent = 0; exponent <= 18; ++exponent) {
        if (power_of_ten(exponent) != expected) {
            return 1;
        }
        if (carried(exponent, exponent, expected) != expected) {
            return 2;
        }
        if (exponent < 18) {
            expected *= 10;
        }
    }
    return 0;
}
