// Twins of fixtures/trailing_zeros.cpp claiming past what the cases
// establish; driven by negative/trailing_zeros.sh.

#define CPPL_TENS_CASES(whole, part, count) \
    ((count) >= 0 && (count) <= 9 && \
     ((count) == 0 ==> (whole) == (part)) && \
     ((count) == 1 ==> ((whole) % 10 == 0 && (whole) / 10 == (part))) && \
     ((count) == 2 ==> ((whole) % 100 == 0 && (whole) / 100 == (part))) && \
     ((count) == 3 ==> ((whole) % 1000 == 0 && (whole) / 1000 == (part))) && \
     ((count) == 4 ==> ((whole) % 10000 == 0 && (whole) / 10000 == (part))) && \
     ((count) == 5 ==> ((whole) % 100000 == 0 && (whole) / 100000 == (part))) && \
     ((count) == 6 ==> ((whole) % 1000000 == 0 && (whole) / 1000000 == (part))) && \
     ((count) == 7 ==> ((whole) % 10000000 == 0 && (whole) / 10000000 == (part))) && \
     ((count) == 8 ==> ((whole) % 100000000 == 0 && (whole) / 100000000 == (part))) && \
     ((count) == 9 ==> ((whole) % 1000000000 == 0 && (whole) / 1000000000 == (part))))

#define CPPL_EIGHT_CASES(whole, part, count) \
    ((count) >= 0 && (count) <= 8 && \
     ((count) == 0 ==> (whole) == (part)) && \
     ((count) == 1 ==> ((whole) % 10 == 0 && (whole) / 10 == (part))) && \
     ((count) == 2 ==> ((whole) % 100 == 0 && (whole) / 100 == (part))) && \
     ((count) == 3 ==> ((whole) % 1000 == 0 && (whole) / 1000 == (part))) && \
     ((count) == 4 ==> ((whole) % 10000 == 0 && (whole) / 10000 == (part))) && \
     ((count) == 5 ==> ((whole) % 100000 == 0 && (whole) / 100000 == (part))) && \
     ((count) == 6 ==> ((whole) % 1000000 == 0 && (whole) / 1000000 == (part))) && \
     ((count) == 7 ==> ((whole) % 10000000 == 0 && (whole) / 10000000 == (part))) && \
     ((count) == 8 ==> ((whole) % 100000000 == 0 && (whole) / 100000000 == (part))))

#define CPPL_WRONG_LAST(whole, part, count) \
    ((count) >= 0 && (count) <= 9 && \
     ((count) == 0 ==> (whole) == (part)) && \
     ((count) == 1 ==> ((whole) % 10 == 0 && (whole) / 10 == (part))) && \
     ((count) == 2 ==> ((whole) % 100 == 0 && (whole) / 100 == (part))) && \
     ((count) == 3 ==> ((whole) % 1000 == 0 && (whole) / 1000 == (part))) && \
     ((count) == 4 ==> ((whole) % 10000 == 0 && (whole) / 10000 == (part))) && \
     ((count) == 5 ==> ((whole) % 100000 == 0 && (whole) / 100000 == (part))) && \
     ((count) == 6 ==> ((whole) % 1000000 == 0 && (whole) / 1000000 == (part))) && \
     ((count) == 7 ==> ((whole) % 10000000 == 0 && (whole) / 10000000 == (part))) && \
     ((count) == 8 ==> ((whole) % 100000000 == 0 && (whole) / 100000000 == (part))) && \
     ((count) == 9 ==> ((whole) % 100000000 == 0 && (whole) / 100000000 == (part))))

// At most eight zeros, which 2000000000 has nine of.
verified int eight_at_most(int value)
    expects (value != 0)
    ensures (result >= 0 && result <= 8)
{
    int rest = value;
    int count = 0;
    while (rest % 10 == 0)
        invariant (CPPL_EIGHT_CASES(value, rest, count))
        decreases (static_cast<unsigned>(8 - count))
    {
        rest /= 10;
        count += 1;
    }
    return count;
}

// The last case divided by a power one short.
verified int short_power(int value)
    expects (value != 0)
    ensures (result >= 0 && result <= 9)
{
    int rest = value;
    int count = 0;
    while (rest % 10 == 0)
        invariant (CPPL_WRONG_LAST(value, rest, count))
        decreases (static_cast<unsigned>(9 - count))
    {
        rest /= 10;
        count += 1;
    }
    return count;
}

// Zero has every count of trailing zeros: without the precondition no case
// rules out a tenth.
verified int any_value(int value)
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

// Cases stated of a nonzero exponent rather than a nonzero mantissa: a zero
// mantissa has every count of trailing zeros, so no case rules out a tenth.
verified Scientific wrong_guard(Scientific number)
    ensures (number.exponent != 0 ==>
                CPPL_TENS_CASES(number.mantissa, result.mantissa, number.exponent - result.exponent))
{
    Scientific lower = number;
    while (lower.exponent > 0 && lower.mantissa % 10 == 0)
        invariant (number.exponent != 0 ==>
                       CPPL_TENS_CASES(number.mantissa, lower.mantissa, number.exponent - lower.exponent))
        decreases (static_cast<unsigned>(lower.exponent))
    {
        lower.mantissa /= 10;
        lower.exponent -= 1;
    }
    return lower;
}

int main() {
    return eight_at_most(10) + short_power(10) + any_value(10) + wrong_guard(Scientific{10, 1}).exponent;
}
