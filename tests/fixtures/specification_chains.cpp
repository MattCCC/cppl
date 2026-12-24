// Long chains of a specification's connectives whose operands owe definedness
// (SPEC.md SPECEXPR-002, ARITH-010, EXPR-016, BOUNDARYEX-001). A connective
// owes its first operand's definedness whatever the outcome and its second's
// where the first selects it, and restates its first operand's truth, never
// the requirement that operand owes, so no operand's requirement is stated
// once for every connective above it. Eighteen guarded disjuncts in one
// postcondition once made the compiler allocate without bound; each chain
// here is that long or longer, and each verifies in moments.
//
// Every function is used by main, which checks what each computes. The
// twins whose late operand is undefined where it is reached are
// negative/specification_chains.sh.

#include <climits>

// `||`: eighteen disjuncts, each owing the subtraction's definedness, the
// last selected only where every earlier one fails.
verified bool leaves_range(long long base, int high, int low)
    expects (high >= 0 && high <= 40 && low >= 0 && low <= 40)
    ensures (!result || (high - low == 1 && (base > LLONG_MAX / 10LL || base < LLONG_MIN / 10LL)) ||
             (high - low == 2 && (base > LLONG_MAX / 100LL || base < LLONG_MIN / 100LL)) ||
             (high - low == 3 && (base > LLONG_MAX / 1000LL || base < LLONG_MIN / 1000LL)) ||
             (high - low == 4 && (base > LLONG_MAX / 10000LL || base < LLONG_MIN / 10000LL)) ||
             (high - low == 5 && (base > LLONG_MAX / 100000LL || base < LLONG_MIN / 100000LL)) ||
             (high - low == 6 && (base > LLONG_MAX / 1000000LL || base < LLONG_MIN / 1000000LL)) ||
             (high - low == 7 && (base > LLONG_MAX / 10000000LL || base < LLONG_MIN / 10000000LL)) ||
             (high - low == 8 && (base > LLONG_MAX / 100000000LL || base < LLONG_MIN / 100000000LL)) ||
             (high - low == 9 && (base > LLONG_MAX / 1000000000LL || base < LLONG_MIN / 1000000000LL)) ||
             (high - low == 10 && (base > LLONG_MAX / 10000000000LL || base < LLONG_MIN / 10000000000LL)) ||
             (high - low == 11 && (base > LLONG_MAX / 100000000000LL || base < LLONG_MIN / 100000000000LL)) ||
             (high - low == 12 && (base > LLONG_MAX / 1000000000000LL || base < LLONG_MIN / 1000000000000LL)) ||
             (high - low == 13 && (base > LLONG_MAX / 10000000000000LL || base < LLONG_MIN / 10000000000000LL)) ||
             (high - low == 14 && (base > LLONG_MAX / 100000000000000LL || base < LLONG_MIN / 100000000000000LL)) ||
             (high - low == 15 && (base > LLONG_MAX / 1000000000000000LL || base < LLONG_MIN / 1000000000000000LL)) ||
             (high - low == 16 && (base > LLONG_MAX / 10000000000000000LL || base < LLONG_MIN / 10000000000000000LL)) ||
             (high - low == 17 &&
              (base > LLONG_MAX / 100000000000000000LL || base < LLONG_MIN / 100000000000000000LL)) ||
             (high - low == 18 &&
              (base > LLONG_MAX / 1000000000000000000LL || base < LLONG_MIN / 1000000000000000000LL)))
{
    if (high - low == 1 && (base > LLONG_MAX / 10LL || base < LLONG_MIN / 10LL)) {
        return true;
    }
    if (high - low == 18 && (base > LLONG_MAX / 1000000000000000000LL || base < LLONG_MIN / 1000000000000000000LL)) {
        return true;
    }
    return false;
}

// `&&`: eighteen implications, each owing the subtraction's definedness, and
// a quotient and remainder by a power of ten.
verified long long scaled(long long base, int high, int low)
    expects (base >= -1000 && base <= 1000 && high >= 0 && high <= 3 && low >= 0 && low <= 3)
    ensures ((high - low == 1 ==> (result % 10LL == 0 && result / 10LL == base)) &&
             (high - low == 2 ==> (result % 100LL == 0 && result / 100LL == base)) &&
             (high - low == 3 ==> (result % 1000LL == 0 && result / 1000LL == base)) &&
             (high - low == 4 ==> (result % 10000LL == 0 && result / 10000LL == base)) &&
             (high - low == 5 ==> (result % 100000LL == 0 && result / 100000LL == base)) &&
             (high - low == 6 ==> (result % 1000000LL == 0 && result / 1000000LL == base)) &&
             (high - low == 7 ==> (result % 10000000LL == 0 && result / 10000000LL == base)) &&
             (high - low == 8 ==> (result % 100000000LL == 0 && result / 100000000LL == base)) &&
             (high - low == 9 ==> (result % 1000000000LL == 0 && result / 1000000000LL == base)) &&
             (high - low == 10 ==> (result % 10000000000LL == 0 && result / 10000000000LL == base)) &&
             (high - low == 11 ==> (result % 100000000000LL == 0 && result / 100000000000LL == base)) &&
             (high - low == 12 ==> (result % 1000000000000LL == 0 && result / 1000000000000LL == base)) &&
             (high - low == 13 ==> (result % 10000000000000LL == 0 && result / 10000000000000LL == base)) &&
             (high - low == 14 ==> (result % 100000000000000LL == 0 && result / 100000000000000LL == base)) &&
             (high - low == 15 ==> (result % 1000000000000000LL == 0 && result / 1000000000000000LL == base)) &&
             (high - low == 16 ==> (result % 10000000000000000LL == 0 && result / 10000000000000000LL == base)) &&
             (high - low == 17 ==> (result % 100000000000000000LL == 0 && result / 100000000000000000LL == base)) &&
             (high - low == 18 ==> (result % 1000000000000000000LL == 0 && result / 1000000000000000000LL == base)))
{
    if (high - low == 1) {
        return base * 10;
    }
    if (high - low == 2) {
        return base * 100;
    }
    if (high - low == 3) {
        return base * 1000;
    }
    return 0;
}

// `&&` and `||` alternating, sixteen of each, each nested as the first
// operand of the next.
verified bool alternating(long long base, int high, int low)
    expects (high >= 0 && high <= 40 && low >= 0 && low <= 40)
    ensures (!result ||
             (((((((((((((((((((((((((((((((((high - low == 0 && base > -1000) || high - low == 1) && base > -1001) ||
                                           high - low == 2) &&
                                          base > -1002) ||
                                         high - low == 3) &&
                                        base > -1003) ||
                                       high - low == 4) &&
                                      base > -1004) ||
                                     high - low == 5) &&
                                    base > -1005) ||
                                   high - low == 6) &&
                                  base > -1006) ||
                                 high - low == 7) &&
                                base > -1007) ||
                               high - low == 8) &&
                              base > -1008) ||
                             high - low == 9) &&
                            base > -1009) ||
                           high - low == 10) &&
                          base > -1010) ||
                         high - low == 11) &&
                        base > -1011) ||
                       high - low == 12) &&
                      base > -1012) ||
                     high - low == 13) &&
                    base > -1013) ||
                   high - low == 14) &&
                  base > -1014) ||
                 high - low == 15) &&
                base > -1015) ||
               high - low == 16) &&
              base > -1016))
{
    if (high - low == 0 && base > -1000) {
        return true;
    }
    return false;
}

// `?:`: eighteen arms, each selected by a subtraction and owing an addition's
// definedness only where it is selected.
verified int stepped(int base, int high, int low)
    expects (base >= -1000 && base <= 1000 && high >= 0 && high <= 40 && low >= 0 && low <= 40)
    ensures (result ==
             (high - low == 1
                  ? base + 1
                  : (high - low == 2
                         ? base + 2
                         : (high - low == 3
                                ? base + 3
                                : (high - low == 4
                                       ? base + 4
                                       : (high - low == 5
                                              ? base + 5
                                              : (high - low == 6
                                                     ? base + 6
                                                     : (high - low == 7
                                                            ? base + 7
                                                            : (high - low == 8
                                                                   ? base + 8
                                                                   : (high - low == 9
                                                                          ? base + 9
                                                                          : (high - low == 10
                                                                                 ? base + 10
                                                                                 : (high - low == 11
                                                                                        ? base + 11
                                                                                        : (high - low == 12
                                                                                               ? base + 12
                                                                                               : (high - low == 13
                                                                                                      ? base + 13
                                                                                                      : (high - low ==
                                                                                                                 14
                                                                                                             ? base + 14
                                                                                                             : (high - low ==
                                                                                                                        15
                                                                                                                    ? base +
                                                                                                                          15
                                                                                                                    : (high - low ==
                                                                                                                               16
                                                                                                                           ? base +
                                                                                                                                 16
                                                                                                                           : (high - low ==
                                                                                                                                      17
                                                                                                                                  ? base +
                                                                                                                                        17
                                                                                                                                  : (high - low ==
                                                                                                                                             18
                                                                                                                                         ? base +
                                                                                                                                               18
                                                                                                                                         : base)))))))))))))))))))
{
    const int step = high - low;
    return (
        step == 1
            ? base + 1
            : (step == 2
                   ? base + 2
                   : (step == 3
                          ? base + 3
                          : (step == 4
                                 ? base + 4
                                 : (step == 5
                                        ? base + 5
                                        : (step == 6
                                               ? base + 6
                                               : (step == 7
                                                      ? base + 7
                                                      : (step == 8
                                                             ? base + 8
                                                             : (step == 9
                                                                    ? base + 9
                                                                    : (step == 10
                                                                           ? base + 10
                                                                           : (step == 11
                                                                                  ? base + 11
                                                                                  : (step == 12
                                                                                         ? base + 12
                                                                                         : (step == 13
                                                                                                ? base + 13
                                                                                                : (step == 14
                                                                                                       ? base + 14
                                                                                                       : (step == 15
                                                                                                              ? base +
                                                                                                                    15
                                                                                                              : (step == 16
                                                                                                                     ? base +
                                                                                                                           16
                                                                                                                     : (step == 17
                                                                                                                            ? base +
                                                                                                                                  17
                                                                                                                            : (step == 18
                                                                                                                                   ? base +
                                                                                                                                         18
                                                                                                                                   : base))))))))))))))))));
}

// An operand undefined where it would be evaluated, never reached: the
// division by zero is owed only where an earlier operand selects it.
verified int unreached_disjunct()
    ensures (result == 0 || result == 1 || result == 2 || result == 3 || result == 4 || result == 5 || result == 6 ||
             result == 7 || result == 8 || result == 9 || result == 10 || result == 11 || result == 12 ||
             result == 13 || result == 14 || result == 15 || result == 16 || result == 17 || 100 / (result - 18) > 0)
{
    return 5;
}

verified int unreached_conjunct()
    ensures ((result <= 17 && result <= 18 && result <= 19 && result <= 20 && result <= 21 && result <= 22 &&
              result <= 23 && result <= 24 && result <= 25 && result <= 26 && result <= 27 && result <= 28 &&
              result <= 29 && result <= 30 && result <= 31 && result <= 32 && result <= 33 && result <= 34 &&
              100 / (result - 18) > 0) ||
             result == 18)
{
    return 18;
}

verified int unreached_alternative()
    ensures (((result == 19 || result == 20) && 100 / (result - 18) > 0) || result == 18)
{
    return 18;
}

verified int unreached_arm()
    ensures (result > 18 ? 100 / (result - 18) > 0 : result == 18)
{
    return 18;
}

int main() {
    const bool ranges = leaves_range(LLONG_MAX, 3, 2) && !leaves_range(1, 3, 2);
    const bool scales = scaled(7, 3, 1) == 700 && scaled(-4, 1, 0) == -40;
    const bool alternates = alternating(5, 2, 2) && !alternating(5, 3, 2);
    const bool steps = stepped(3, 4, 2) == 5 && stepped(3, 2, 2) == 3 && stepped(-1, 30, 12) == 17;
    const bool unreached = unreached_disjunct() == 5 && unreached_conjunct() == 18 && unreached_alternative() == 18 &&
                           unreached_arm() == 18;
    return ranges && scales && alternates && steps && unreached ? 0 : 1;
}
