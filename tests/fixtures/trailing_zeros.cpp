// SPEC: VERIFIED-008, LOOP-002
// Claims stated one case per count of trailing zeros, up to the nine an `int`
// can have, where only the last case rules out a tenth: at nine zeros the
// rest is at most 2 in magnitude, so a rest that is a multiple of 10 is 0,
// and so is the value, which a precondition or the cases' own premise rules
// out. Driven by
// e2e/trailing_zeros.sh; negative/trailing_zeros.sh refuses the twins in
// fixtures/negative/trailing_zeros_false_claims.cpp.
#include <cstdio>

#define CPPL_TENS_CASES(whole, part, count)                                                                            \
    ((count) >= 0 && (count) <= 9 && ((count) == 0 ==> (whole) == (part)) &&                                          \
     ((count) == 1 ==> ((whole) % 10 == 0 && (whole) / 10 == (part))) &&                                              \
     ((count) == 2 ==> ((whole) % 100 == 0 && (whole) / 100 == (part))) &&                                            \
     ((count) == 3 ==> ((whole) % 1000 == 0 && (whole) / 1000 == (part))) &&                                          \
     ((count) == 4 ==> ((whole) % 10000 == 0 && (whole) / 10000 == (part))) &&                                        \
     ((count) == 5 ==> ((whole) % 100000 == 0 && (whole) / 100000 == (part))) &&                                      \
     ((count) == 6 ==> ((whole) % 1000000 == 0 && (whole) / 1000000 == (part))) &&                                    \
     ((count) == 7 ==> ((whole) % 10000000 == 0 && (whole) / 10000000 == (part))) &&                                  \
     ((count) == 8 ==> ((whole) % 100000000 == 0 && (whole) / 100000000 == (part))) &&                                \
     ((count) == 9 ==> ((whole) % 1000000000 == 0 && (whole) / 1000000000 == (part))))

// The trailing zeros of a nonzero value, counted in plain locals.
verified int trailing_zeros(int value)
    expects (value != 0)
    ensures (result >= 0 && result <= 9)
{
    int rest = value;
    int count = 0;
    while (rest % 10 == 0)
        invariant (CPPL_TENS_CASES(value, rest, count))
        decreases (static_cast<unsigned>(9 - count))
    {
        rest /= 10;
        count += 1;
    }
    return count;
}

// A number in scientific notation, its mantissa times ten to its exponent.
struct Scientific {
    int mantissa = 0;
    int exponent = 0;
};

// The same number with the trailing zeros of its mantissa moved into its
// exponent while the exponent stays positive, its cases stated only of a
// nonzero mantissa: they are concluded from that premise once it is supposed
// rather than stated outright.
verified Scientific lowered(Scientific number)
    ensures (number.mantissa != 0 ==>
             CPPL_TENS_CASES(number.mantissa, result.mantissa, number.exponent - result.exponent))
{
    Scientific lower = number;
    while (lower.exponent > 0 && lower.mantissa % 10 == 0)
        invariant (number.mantissa != 0 ==>
                   CPPL_TENS_CASES(number.mantissa, lower.mantissa, number.exponent - lower.exponent))
        decreases (static_cast<unsigned>(lower.exponent))
    {
        lower.mantissa /= 10;
        lower.exponent -= 1;
    }
    return lower;
}

int main() {
    const Scientific a = lowered(Scientific{12000, 3});
    const Scientific b = lowered(Scientific{-2000000000, 20});
    const Scientific c = lowered(Scientific{0, 2});
    std::printf("%d %d %d %d %d %d %d %d %d\n", a.mantissa, a.exponent, b.mantissa, b.exponent, c.mantissa, c.exponent,
                trailing_zeros(1000), trailing_zeros(-2000000000), trailing_zeros(41));
    return 0;
}
