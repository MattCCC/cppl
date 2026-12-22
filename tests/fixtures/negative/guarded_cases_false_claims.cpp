// Twins of fixtures/guarded_cases.cpp, each claiming one thing past what the
// loop establishes; driven by negative/guarded_cases.sh.
struct Halving {
    long long rest = 0;
    int steps = 0;
};

#define CPPL_POWER_CASES(whole, part, count)                                                                 \
    ((count) >= 0 && (count) <= 6 && ((count) == 0 ==> (whole) == (part) * 1LL) &&                          \
     ((count) == 1 ==> (whole) == (part) * 2LL) && ((count) == 2 ==> (whole) == (part) * 4LL) &&            \
     ((count) == 3 ==> (whole) == (part) * 8LL) && ((count) == 4 ==> (whole) == (part) * 16LL) &&           \
     ((count) == 5 ==> (whole) == (part) * 32LL) && ((count) == 6 ==> (whole) == (part) * 64LL))

// Two halvings claimed to be a factor of 8: 12 halves to 3 in two steps.
#define CPPL_WRONG_CASES(whole, part, count)                                                                 \
    ((count) >= 0 && (count) <= 6 && ((count) == 0 ==> (whole) == (part) * 1LL) &&                          \
     ((count) == 1 ==> (whole) == (part) * 2LL) && ((count) == 2 ==> (whole) == (part) * 8LL) &&            \
     ((count) == 3 ==> (whole) == (part) * 8LL) && ((count) == 4 ==> (whole) == (part) * 16LL) &&           \
     ((count) == 5 ==> (whole) == (part) * 32LL) && ((count) == 6 ==> (whole) == (part) * 64LL))

verified Halving wrong_power(long long value, int limit)
    expects (limit >= 0 && limit <= 6)
    ensures (result.steps >= 0 && result.steps <= limit &&
             (value != 0 ==> CPPL_WRONG_CASES(value, result.rest, result.steps)))
{
    Halving halving{value, 0};
    while (halving.steps < limit && halving.rest % 2 == 0)
        invariant (halving.steps >= 0 && halving.steps <= limit &&
                   (value != 0 ==> CPPL_WRONG_CASES(value, halving.rest, halving.steps)))
        decreases (static_cast<unsigned>(limit - halving.steps))
    {
        halving.rest /= 2;
        halving.steps += 1;
    }
    return halving;
}

// A limit of 7 lets 128 be halved seven times, past the cases stated.
verified Halving past_the_cases(long long value, int limit)
    expects (limit >= 0 && limit <= 7)
    ensures (result.steps >= 0 && result.steps <= limit &&
             (value != 0 ==> CPPL_POWER_CASES(value, result.rest, result.steps)))
{
    Halving halving{value, 0};
    while (halving.steps < limit && halving.rest % 2 == 0)
        invariant (halving.steps >= 0 && halving.steps <= limit &&
                   (value != 0 ==> CPPL_POWER_CASES(value, halving.rest, halving.steps)))
        decreases (static_cast<unsigned>(limit - halving.steps))
    {
        halving.rest /= 2;
        halving.steps += 1;
    }
    return halving;
}

// A copy claimed to have been halved once more than its source.
verified Halving copied_once_more(Halving source, long long value)
    expects (value != 0 ==> CPPL_POWER_CASES(value, source.rest, source.steps))
    ensures (value != 0 ==> CPPL_POWER_CASES(value, result.rest, result.steps + 1))
{
    Halving copy = source;
    return copy;
}

int main() {
    return wrong_power(12, 6).steps + past_the_cases(128, 7).steps + copied_once_more(Halving{3, 2}, 12).steps;
}
