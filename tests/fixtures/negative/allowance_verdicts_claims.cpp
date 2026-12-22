// What a verdict against an allowance cannot let through (SPEC.md
// VERIFIED-008, CASE-015): a difference exactly at the allowance found past it,
// and the least difference int64 holds, whose size it does not hold, given a
// verdict. Each claim is refused with its counterexample. The accepted
// counterpart is `fixtures/allowance_verdicts.cpp`.
#include <cstdint>

enum class Verdict : unsigned char { Within, Past, Unknown };

struct Outcome {
    Verdict state = Verdict::Unknown;
    std::int64_t gap = 0;
    std::int64_t allowance = 0;
    int scale = 2;
};

verified Outcome compare_below(std::int64_t seen, std::int64_t wanted, std::int64_t allowance, int scale)
    ensures (result.scale == scale &&
             (((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted) ||
               seen - wanted == INT64_MIN) ==>
                  (result.state == Verdict::Unknown && result.gap == 0 && result.allowance == 0)) &&
             ((!((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted)) &&
               seen - wanted != INT64_MIN) ==>
                  (result.gap == seen - wanted && result.allowance == allowance &&
                   (result.state == Verdict::Within) ==
                       ((seen - wanted < 0 ? wanted - seen : seen - wanted) <= allowance))))
{
    Outcome result;
    result.scale = scale;
    std::int64_t gap = 0;
    if (__builtin_sub_overflow(seen, wanted, &gap)) {
        return result;
    }
    if (gap != INT64_MIN) {
        result.gap = gap;
        result.allowance = allowance;
        result.state = (gap < 0 ? -gap : gap) < allowance ? Verdict::Within : Verdict::Past;
    }
    return result;
}

verified Outcome compare_least(std::int64_t seen, std::int64_t wanted, std::int64_t allowance, int scale)
    ensures (result.scale == scale &&
             (((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted)) ==>
                  (result.state == Verdict::Unknown && result.gap == 0 && result.allowance == 0)) &&
             (!((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted)) ==>
                  (result.gap == seen - wanted && result.allowance == allowance)))
{
    Outcome result;
    result.scale = scale;
    std::int64_t gap = 0;
    if (__builtin_sub_overflow(seen, wanted, &gap)) {
        return result;
    }
    if (gap != INT64_MIN) {
        result.gap = gap;
        result.allowance = allowance;
        result.state = (gap < 0 ? -gap : gap) <= allowance ? Verdict::Within : Verdict::Past;
    }
    return result;
}

int main() {
    return compare_below(5, 3, 2, 2).state == Verdict::Past && compare_least(-1, INT64_MAX, 0, 2).gap == 0 ? 0 : 1;
}
