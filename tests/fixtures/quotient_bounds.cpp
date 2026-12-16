// Bounds through a quotient by an unknown divisor (RFC 0033; KERNEL.md 11,
// 12): a product formed only after a guard through a quotient by one factor, a
// quotient rounded half away from zero, and powers of ten tabulated by a loop
// whose invariant states the power for each step. Each operation is shown to
// stay within its type by the integer lemma table's rows, which the kernel
// checks and formal/rocq/IntFacts.v proves, and by cases on the table the
// invariant states. The refused twins are fixtures/negative/quotient_*.cpp and
// power_of_ten_*.cpp.

#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// Each sign case of the two factors has its own guard, and `x * y` is formed
// only where none fired: `x <= INT64_MAX / y` keeps the product within int64
// because `INT64_MAX / y * y` does and `x` lies between zero and that quotient
// (rows 0 to 3). A zero factor is settled first.
verified bool product_fits(std::int64_t x, std::int64_t y, std::int64_t& product)
    ensures ((result == true -> product == x * y) && (x == 0 || y == 0 -> result == true))
{
    if (x == 0 || y == 0) {
        product = 0;
        return true;
    }
    if (y > 0) {
        if (x > 0) {
            if (x > INT64_MAX_VALUE / y) {
                return false;
            }
        } else if (x < INT64_MIN_VALUE / y) {
            return false;
        }
    } else {
        if (x > 0) {
            if (y < INT64_MIN_VALUE / x) {
                return false;
            }
        } else if (x < INT64_MAX_VALUE / y) {
            return false;
        }
    }
    product = x * y;
    return true;
}

// SPEC: ARITH-006, ARITH-007
// A divisor of at least 2 keeps the quotient between zero and the dividend
// halved, so one step further from zero stays within int64 (rows 4 and 5); the
// bound on the divisor keeps the doubled remainder within it.
verified pure std::int64_t round_half_away(std::int64_t value, std::int64_t divisor)
    expects (divisor >= 2 && divisor <= INT64_MAX_VALUE / 2)
    ensures ((value >= 0 && 2 * (value % divisor) >= divisor -> result == value / divisor + 1) &&
            (value < 0 && 2 * (value % divisor) <= -divisor -> result == value / divisor - 1) &&
            (2 * (value % divisor) < divisor && 2 * (value % divisor) > -divisor -> result == value / divisor))
{
    const std::int64_t truncated = value / divisor;
    const std::int64_t doubled = 2 * (value % divisor);
    if (value >= 0) {
        return doubled >= divisor ? truncated + 1 : truncated;
    }
    return doubled <= -divisor ? truncated - 1 : truncated;
}

// SPEC: ARITH-006, ARITH-007
// The same rounding for any positive divisor, decided by the doubled
// remainder's magnitude, which a selection on its sign states: only where that
// magnitude reaches the divisor is the divisor shown to be at least 2, so the
// selection is taken apart for the step from zero, after the contract's
// implications have been tried and given back what they spent. The quantified
// premise has no truth value to compute, so none of them is seen to fail before
// it is searched.
verified pure std::int64_t round_half_away_by_magnitude(std::int64_t value, std::int64_t divisor)
    expects (divisor > 0 && divisor <= INT64_MAX_VALUE / 2 &&
            forall (std::int64_t other) { other <= INT64_MAX_VALUE })
    ensures ((2 * (value % divisor) < divisor && 2 * (value % divisor) > -divisor -> result == value / divisor) &&
            (value >= 0 && 2 * (value % divisor) >= divisor -> result == value / divisor + 1) &&
            (value < 0 && 2 * (value % divisor) <= -divisor -> result == value / divisor - 1))
{
    const std::int64_t truncated = value / divisor;
    const std::int64_t left_over = value % divisor;
    const std::int64_t magnitude = left_over < 0 ? -(2 * left_over) : 2 * left_over;
    if (magnitude < divisor) {
        return truncated;
    }
    return value < 0 ? truncated - 1 : truncated + 1;
}

// SPEC: ARITH-006, LOOP-001
// The invariant states `power` as a table of `done`; `power * 10` fits case by
// case, and each case of the next step's table follows from its own.
verified pure std::int64_t power_of_ten(int exponent)
    expects (exponent >= 0 && exponent <= 18)
    ensures ((exponent == 0 -> result == 1) &&
            (exponent == 1 -> result == 10) &&
            (exponent == 2 -> result == 100) &&
            (exponent == 3 -> result == 1000) &&
            (exponent == 4 -> result == 10000) &&
            (exponent == 5 -> result == 100000) &&
            (exponent == 6 -> result == 1000000) &&
            (exponent == 7 -> result == 10000000) &&
            (exponent == 8 -> result == 100000000) &&
            (exponent == 9 -> result == 1000000000) &&
            (exponent == 10 -> result == 10000000000) &&
            (exponent == 11 -> result == 100000000000) &&
            (exponent == 12 -> result == 1000000000000) &&
            (exponent == 13 -> result == 10000000000000) &&
            (exponent == 14 -> result == 100000000000000) &&
            (exponent == 15 -> result == 1000000000000000) &&
            (exponent == 16 -> result == 10000000000000000) &&
            (exponent == 17 -> result == 100000000000000000) &&
            (exponent == 18 -> result == 1000000000000000000))
{
    std::int64_t power = 1;
    int done = 0;
    while (done < exponent)
        invariant (0 <= done && done <= exponent && exponent <= 18 &&
                  (done == 0 -> power == 1) &&
                  (done == 1 -> power == 10) &&
                  (done == 2 -> power == 100) &&
                  (done == 3 -> power == 1000) &&
                  (done == 4 -> power == 10000) &&
                  (done == 5 -> power == 100000) &&
                  (done == 6 -> power == 1000000) &&
                  (done == 7 -> power == 10000000) &&
                  (done == 8 -> power == 100000000) &&
                  (done == 9 -> power == 1000000000) &&
                  (done == 10 -> power == 10000000000) &&
                  (done == 11 -> power == 100000000000) &&
                  (done == 12 -> power == 1000000000000) &&
                  (done == 13 -> power == 10000000000000) &&
                  (done == 14 -> power == 100000000000000) &&
                  (done == 15 -> power == 1000000000000000) &&
                  (done == 16 -> power == 10000000000000000) &&
                  (done == 17 -> power == 100000000000000000) &&
                  (done == 18 -> power == 1000000000000000000))
        decreases (static_cast<unsigned>(exponent - done))
    {
        power = power * 10;
        done = done + 1;
    }
    return power;
}

// SPEC: ARITH-006
// The quotient times its divisor fits unless the dividend is the least value
// (row 0) or the divisor is -1 (row 1).
verified pure std::int64_t truncated_multiple(std::int64_t value, std::int64_t divisor)
    expects (divisor != 0 && value != INT64_MIN_VALUE)
    ensures (true)
{
    return value / divisor * divisor;
}

verified pure std::int64_t truncated_multiple_of_positive(std::int64_t value, std::int64_t divisor)
    expects (divisor > 0)
    ensures (true)
{
    return value / divisor * divisor;
}

// SPEC: ARITH-006
// A quotient by at least 2 moved one further from zero: it lies between zero
// and the dividend halved, on the side the dividend's sign gives (rows 4 and 5,
// which need that sign).
verified pure std::int64_t quotient_minus_one(std::int64_t value, std::int64_t divisor)
    expects (divisor >= 2 && value <= 0)
    ensures (result == value / divisor - 1)
{
    return value / divisor - 1;
}

verified pure std::int64_t quotient_plus_one(std::int64_t value, std::int64_t divisor)
    expects (divisor >= 2 && value >= 0)
    ensures (result == value / divisor + 1)
{
    return value / divisor + 1;
}

// SPEC: ARITH-006
// The same steps for a dividend of either sign, which each case of that sign
// keeps within half of int64.
verified pure std::int64_t quotient_less_one(std::int64_t value, std::int64_t divisor)
    expects (divisor >= 2)
    ensures (result == value / divisor - 1)
{
    return value / divisor - 1;
}

verified pure std::int64_t quotient_and_one(std::int64_t value, std::int64_t divisor)
    expects (divisor >= 2)
    ensures (result == value / divisor + 1)
{
    return value / divisor + 1;
}

// SPEC: ARITH-006
// A quotient times a part of its divisor: the part lies between zero and the
// divisor, whose product with the quotient fits (rows 0 to 3).
verified pure std::int64_t part_of_share(std::int64_t value, std::int64_t whole, std::int64_t part)
    expects (whole > 0 && 0 <= part && part <= whole)
    ensures (result == value / whole * part)
{
    return value / whole * part;
}

verified pure std::int64_t part_of_negative_share(std::int64_t value, std::int64_t whole, std::int64_t part)
    expects (whole < -1 && whole <= part && part <= 0)
    ensures (result == part * (value / whole))
{
    return part * (value / whole);
}

// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// A count scaled by a factor, or zero where the product would leave int64: the
// guard through a quotient by the factor.
verified std::int64_t scaled_or_zero(std::int64_t count, std::int64_t factor)
    expects (count >= 0 && factor > 0)
    ensures (count == 0 -> result == 0)
{
    if (count > INT64_MAX_VALUE / factor) {
        return 0;
    }
    return count * factor;
}

// SPEC: ARITH-007
// A divisor of at most 3 leaves at least a third of a dividend that is not
// negative (row 4): the least literal at least the divisor bounds the quotient.
verified pure std::int64_t shared_among_few(std::int64_t value, std::int64_t divisor)
    expects (value >= 0 && divisor >= 1 && divisor <= 3)
    ensures (result >= value / 3)
{
    return value / divisor;
}

// SPEC: ARITH-007
// Two unknown divisors of one dividend: the greater leaves no more of it
// (row 4), and no less of a negative one (row 5).
verified pure std::int64_t shared_among_more(std::int64_t value, std::int64_t fewer, std::int64_t more)
    expects (value >= 0 && fewer >= 1 && fewer <= more)
    ensures (0 <= result && result <= value / fewer)
{
    return value / more;
}

verified pure std::int64_t owed_among_more(std::int64_t value, std::int64_t fewer, std::int64_t more)
    expects (value <= 0 && fewer >= 1 && fewer <= more)
    ensures (value / fewer <= result && result <= 0)
{
    return value / more;
}

int main() {
    std::int64_t product = 0;
    if (!product_fits(3037000499, 3037000499, product) || product != 9223372030926249001)
        return 1;
    if (product_fits(3037000500, 3037000500, product))
        return 2;
    if (product_fits(INT64_MIN_VALUE, -1, product) || product_fits(-1, INT64_MIN_VALUE, product))
        return 3;
    if (!product_fits(INT64_MIN_VALUE, 1, product) || product != INT64_MIN_VALUE)
        return 4;
    if (!product_fits(-4611686018427387904, 2, product) || product != INT64_MIN_VALUE)
        return 5;
    if (product_fits(4611686018427387904, 2, product) || product_fits(2, -4611686018427387905, product))
        return 6;
    if (!product_fits(0, INT64_MIN_VALUE, product) || product != 0)
        return 7;
    if (round_half_away(25, 10) != 3 || round_half_away(-25, 10) != -3 || round_half_away(24, 10) != 2 ||
        round_half_away(-24, 10) != -2)
        return 8;
    if (round_half_away(INT64_MIN_VALUE, 2) != INT64_MIN_VALUE / 2 ||
        round_half_away(INT64_MIN_VALUE, 3) != INT64_MIN_VALUE / 3 - 1 ||
        round_half_away(INT64_MAX_VALUE, 2) != INT64_MAX_VALUE / 2 + 1)
        return 9;
    if (round_half_away_by_magnitude(25, 10) != 3 || round_half_away_by_magnitude(-25, 10) != -3 ||
        round_half_away_by_magnitude(INT64_MIN_VALUE, 1) != INT64_MIN_VALUE ||
        round_half_away_by_magnitude(INT64_MAX_VALUE, 1) != INT64_MAX_VALUE)
        return 14;
    if (power_of_ten(0) != 1 || power_of_ten(4) != 10000 || power_of_ten(18) != 1000000000000000000)
        return 10;
    if (truncated_multiple(17, -5) != 15 || truncated_multiple(INT64_MAX_VALUE, -1) != INT64_MAX_VALUE ||
        truncated_multiple_of_positive(INT64_MIN_VALUE, 3) != INT64_MIN_VALUE / 3 * 3)
        return 11;
    if (quotient_minus_one(INT64_MIN_VALUE, 2) != INT64_MIN_VALUE / 2 - 1 ||
        quotient_plus_one(INT64_MAX_VALUE, 2) != INT64_MAX_VALUE / 2 + 1)
        return 12;
    if (scaled_or_zero(INT64_MAX_VALUE, 2) != 0 || scaled_or_zero(1000, 7) != 7000)
        return 13;
    if (shared_among_few(100, 3) != 33 || shared_among_few(INT64_MAX_VALUE, 2) != INT64_MAX_VALUE / 2)
        return 15;
    if (quotient_less_one(INT64_MIN_VALUE, 2) != INT64_MIN_VALUE / 2 - 1 || quotient_less_one(7, 2) != 2 ||
        quotient_and_one(INT64_MAX_VALUE, 2) != INT64_MAX_VALUE / 2 + 1 || quotient_and_one(-7, 2) != -2)
        return 16;
    if (part_of_share(INT64_MIN_VALUE, 3, 3) != INT64_MIN_VALUE / 3 * 3 || part_of_share(100, 7, 0) != 0 ||
        part_of_negative_share(INT64_MIN_VALUE, -2, -2) != INT64_MIN_VALUE ||
        part_of_negative_share(100, -7, -3) != 42)
        return 17;
    if (shared_among_more(100, 3, 7) != 14 || owed_among_more(-100, 3, 7) != -14 ||
        shared_among_more(INT64_MAX_VALUE, 1, 1) != INT64_MAX_VALUE)
        return 18;
    return 0;
}
