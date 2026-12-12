// A difference of two values held against an allowance, or no verdict where
// int64 holds neither the difference nor its size (SPEC.md VERIFIED-008,
// ARITH-007, CASE-015). The contract names the subtraction's overflow by sums
// it forms only where they fit, and states the verdict on the other path both
// as a relation and as one implication per verdict. Each claim of the contract
// is proven within the bounds it has on its own, so a verdict stated beside the
// difference and the allowance is proven with them. The refused counterpart is
// `fixtures/negative/allowance_verdicts_claims.cpp`.
#include <cstdint>

enum class Verdict : unsigned char { Within, Past, Unknown };

struct Outcome {
    Verdict state = Verdict::Unknown;
    std::int64_t gap = 0;
    std::int64_t allowance = 0;
    int scale = 2;
};

verified Outcome compare(std::int64_t seen, std::int64_t wanted, std::int64_t allowance, int scale)
    ensures (result.scale == scale &&
             (((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted) ||
               seen - wanted == INT64_MIN) ->
                  (result.state == Verdict::Unknown && result.gap == 0 && result.allowance == 0)) &&
             ((!((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted)) &&
               seen - wanted != INT64_MIN) ->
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
        result.state = (gap < 0 ? -gap : gap) <= allowance ? Verdict::Within : Verdict::Past;
    }
    return result;
}

verified Outcome compare_by_cases(std::int64_t seen, std::int64_t wanted, std::int64_t allowance, int scale)
    ensures (result.scale == scale &&
             (((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted) ||
               seen - wanted == INT64_MIN) ->
                  (result.state == Verdict::Unknown && result.gap == 0 && result.allowance == 0)) &&
             ((!((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted)) &&
               seen - wanted != INT64_MIN) ->
                  (result.gap == seen - wanted && result.allowance == allowance &&
                   ((seen - wanted < 0 ? wanted - seen : seen - wanted) <= allowance ->
                        result.state == Verdict::Within) &&
                   ((seen - wanted < 0 ? wanted - seen : seen - wanted) > allowance ->
                        result.state == Verdict::Past))))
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
    const Outcome past = compare(5, 3, 1, 2);
    const Outcome within = compare(3, 5, 2, 2);
    const Outcome over = compare(INT64_MIN, 1, 0, 2);
    const Outcome least = compare(-1, INT64_MAX, 0, 2);
    const Outcome cases = compare_by_cases(-7, 2, 9, 3);
    if (past.state != Verdict::Past || past.gap != 2 || within.state != Verdict::Within || within.gap != -2) {
        return 1;
    }
    if (over.state != Verdict::Unknown || least.state != Verdict::Unknown || least.gap != 0) {
        return 1;
    }
    return cases.state == Verdict::Within && cases.gap == -9 && cases.scale == 3 ? 0 : 1;
}
