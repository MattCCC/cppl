// A loop invariant and a postcondition that state, under a guard, one case
// per step count: `value` is the remaining part times 2^steps. Each case is an
// implication nested under the guard, `value != 0 ==> (steps == k ==> ...)`,
// whose own premise the path establishes only through arithmetic, and the
// claim holds case by case (SPEC.md VERIFIED-008, LOOP-002). Driven by
// e2e/guarded_cases.sh; negative/guarded_cases.sh refuses the twins in
// fixtures/negative/guarded_cases_false_claims.cpp.
#include <cstdio>

struct Halving {
    long long rest = 0;
    int steps = 0;
};

#define CPPL_POWER_CASES(whole, part, count)                                                                           \
    ((count) >= 0 && (count) <= 6 && ((count) == 0 ==> (whole) == (part) * 1LL) &&                                    \
     ((count) == 1 ==> (whole) == (part) * 2LL) && ((count) == 2 ==> (whole) == (part) * 4LL) &&                     \
     ((count) == 3 ==> (whole) == (part) * 8LL) && ((count) == 4 ==> (whole) == (part) * 16LL) &&                    \
     ((count) == 5 ==> (whole) == (part) * 32LL) && ((count) == 6 ==> (whole) == (part) * 64LL))

// Halves `value` while it is even, at most `limit` times.
verified Halving halve_evenly(long long value, int limit)
    expects (limit >= 0 && limit <= 6)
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

// The same claim read back through a copy, so each case is reached from a
// premise about another object than the one the goal names.
verified Halving copied(Halving source, long long value)
    expects (value != 0 ==> CPPL_POWER_CASES(value, source.rest, source.steps))
    ensures (value != 0 ==> CPPL_POWER_CASES(value, result.rest, result.steps))
{
    Halving copy = source;
    return copy;
}

int main() {
    const Halving twelve = halve_evenly(12, 6);
    const Halving odd = halve_evenly(7, 6);
    const Halving limited = halve_evenly(64, 3);
    const Halving zero = halve_evenly(0, 4);
    const Halving again = copied(twelve, 12);
    std::printf("%lld %d %lld %d %lld %d %lld %d %lld %d\n", twelve.rest, twelve.steps, odd.rest, odd.steps,
                limited.rest, limited.steps, zero.rest, zero.steps, again.rest, again.steps);
    return twelve.rest == 3 && twelve.steps == 2 && limited.rest == 8 && zero.steps == 4 ? 0 : 1;
}
