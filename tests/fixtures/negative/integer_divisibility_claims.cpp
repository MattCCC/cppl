// What rounding rows over the integers cannot let through (SPEC.md ARITH-007,
// CASE-015). A multiple of 4 need not be one of 400, a multiple of 400 need
// not be one of 32, and a number the rule `by 4 and not by 100, or by 400`
// holds of need not be divisible by 8. Label 9 has size 30, not 31. A nonzero
// value below ten divided by ten is zero, so without its `% 10 == 0` guard the
// loop loses it. A guard one past `(cap - digit) / 10` lets `value * 10 +
// digit` pass the cap, and an invariant that does not say where the loop
// starts leaves the first value unknown. Each is refused. The accepted twins
// are in fixtures/integer_divisibility.cpp.

#include <cstdint>

verified unsigned remainder_by_400(unsigned n)
    expects (n % 4u == 0u)
    ensures (result == 0u)
{
    return n % 400u;
}

verified unsigned remainder_by_32(unsigned n)
    expects (n % 400u == 0u)
    ensures (result == 0u)
{
    return n % 32u;
}

verified bool by_4_not_100_or_by_400(int n)
    ensures (result == ((n % 4 == 0 && n % 100 != 0) || n % 400 == 0))
{
    return (n % 4 == 0 && n % 100 != 0) || (n % 400 == 0);
}

verified bool rule_implies_by_8(int n)
    ensures (result ==> n % 8 == 0)
{
    return by_4_not_100_or_by_400(n);
}

verified int label_nine_size(int k)
    ensures (k == 9 ==> result == 31)
{
    switch (k) {
    case 4:
    case 6:
    case 9:
    case 11:
        return 30;
    default:
        return 31;
    }
}

struct Packed {
    int64_t value = 0;
    int turns = 2;
};

verified Packed strip_tens_unguarded(Packed start)
    ensures ((result.value == 0) == (start.value == 0))
{
    Packed at = start;
    while (at.turns > 0)
        invariant ((at.value == 0) == (start.value == 0))
        decreases (static_cast<unsigned>(at.turns))
    {
        at.value /= 10;
        at.turns -= 1;
    }
    return at;
}

verified bool accumulate_past(uint64_t first, uint64_t count, int64_t cap, int64_t& out)
    expects (first <= 1000u && count <= 20u)
    ensures ((result == true ==> out >= 0 && out <= cap) && (result == false ==> out == old(out)))
{
    if (count == 0u) {
        return false;
    }
    int64_t value = 0;
    for (uint64_t index = first; index < first + count; index += 1u)
        invariant (index >= first && index <= first + count && (index == first ==> value == 0) &&
                   (index > first ==> value >= 0 && value <= cap))
        decreases (first + count - index)
    {
        const int64_t digit = static_cast<int64_t>(index % 10u);
        if (digit > cap || value > (cap - digit) / 10 + 1) {
            return false;
        }
        value = value * 10 + digit;
    }
    out = value;
    return true;
}

verified bool accumulate_unstarted(uint64_t first, uint64_t count, int64_t cap, int64_t& out)
    expects (first <= 1000u && count <= 20u && count >= 1u)
    ensures (result == true ==> out >= 0 && out <= cap)
{
    int64_t value = 0;
    for (uint64_t index = first; index < first + count; index += 1u)
        invariant (index >= first && index <= first + count && (index > first ==> value >= 0 && value <= cap))
        decreases (first + count - index)
    {
        const int64_t digit = static_cast<int64_t>(index % 10u);
        if (digit > cap || value > (cap - digit) / 10) {
            return false;
        }
        value = value * 10 + digit;
    }
    out = value;
    return true;
}
