// `&&` and `||` as values inside a specification's term, beneath `!` or
// compared with a result (SPEC.md SPECEXPR-002, ARITH-010). C++ evaluates the
// second operand only where the first selects it, as the arm of
// `a ? b : false` or `a ? true : b`, so its operations owe their definedness
// only there. They once owed it unguarded, so a contract whose negated
// condition added to a bound only where the sum fits was refused with the
// value that never reaches the addition as its counterexample.
//
// Every function is used by main, which checks what each computes. The twins
// whose second operand is reached where it is undefined are
// negative/term_short_circuits.sh.

#include <cstdint>

// Beneath `!`: the sum is formed only where `w` is negative.
verified int never_below(std::int64_t w)
    ensures (!(w < 0 && INT64_MAX + w < -1))
{
    return 0;
}

// Compared with the result: `&&` and `||`, each guarding the sum.
verified bool negative_fits(std::int64_t w)
    ensures (result == (w < 0 && INT64_MAX + w > -2))
{
    return w < 0;
}

verified bool always_fits(std::int64_t w)
    ensures (result == (w >= 0 || INT64_MAX + w > -2))
{
    return true;
}

// A quotient and a remainder guarded by their divisor, beneath `!`, inside a
// disjunction, and compared with the result beside `||`.
verified int bounded_ratio(int a, int b)
    expects (b >= -100 && b <= 100)
    ensures (!(a != 0 && (b / a != b / a || b % a != b % a)))
{
    return 0;
}

verified bool ratio_defined(int a, int b)
    expects (b >= -100 && b <= 100)
    ensures (result == (a == 0 || b / a == b / a))
{
    return true;
}

enum class Verdict : unsigned char { Within, Past, Unknown };

struct Outcome {
    Verdict state = Verdict::Unknown;
    std::int64_t gap = 0;
    std::int64_t allowance = 0;
    int scale = 2;
};

// The difference of two values against an allowance, or no verdict where
// int64 holds neither the difference nor its size. The contract names the
// subtraction's overflow by sums it forms only where they fit, and negates it.
// The verdict where both fit is checked by main; stating it here as well, or
// reading the size through a callee returning an optional, is left unresolved
// by the proof search (docs/STATUS.md).
verified Outcome compare(std::int64_t seen, std::int64_t wanted, std::int64_t allowance, int scale)
    ensures (result.scale == scale &&
             (((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted) ||
               seen - wanted == INT64_MIN) ->
                  (result.state == Verdict::Unknown && result.gap == 0 && result.allowance == 0)) &&
             ((!((wanted < 0 && seen > INT64_MAX + wanted) || (wanted > 0 && seen < INT64_MIN + wanted)) &&
               seen - wanted != INT64_MIN) ->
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
    const bool terms = never_below(-5) == 0 && negative_fits(-3) && !negative_fits(4) && always_fits(7) &&
                       bounded_ratio(0, 9) == 0 && ratio_defined(3, 9);
    const Outcome past = compare(5, 3, 1, 2);
    const Outcome within = compare(-4, -5, 1, 3);
    const Outcome unknown = compare(INT64_MIN, 1, 1, 2);
    const bool outcomes = past.state == Verdict::Past && past.gap == 2 && within.state == Verdict::Within &&
                          within.gap == 1 && within.scale == 3 && unknown.state == Verdict::Unknown && unknown.gap == 0;
    return terms && outcomes ? 0 : 1;
}
