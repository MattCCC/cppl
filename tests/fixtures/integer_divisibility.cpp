// Claims whose proofs need what the integers say and the rationals do not
// (SPEC.md ARITH-002, ARITH-007, CASE-015; KERNEL.md 12, 13).
//
// `%` and `/` by a constant are stated to the kernel by their definition,
// `x = c·q + r` with `r` below `c` in magnitude and of the dividend's sign.
// That a multiple of 400 leaves no remainder by 4 has no proof over the
// rationals: `q` may be a fraction there. The search derives a row from the
// definitions by substituting each equality for an unknown of coefficient 1,
// which is exact over the integers, and rounds a row whose unknowns'
// coefficients share a factor its constant does not; the rationals then
// decide. A wrapped comparison `k != 12` says nothing over the rationals of
// the multiple of 2^32 it carries, and the same rounding pins it. Each
// rounding is a split of the integers the kernel checks: in one case the row
// is contradicted, in the other it is rounded.
//
// A loop invariant guarded by where the loop stands, `(i > first ==> 0 <= v <=
// cap)` beside `(i == first ==> v == 0)`, is used by taking cases on its guard,
// which lets `v * 10 + d` be shown to fit under a cap up to INT64_MAX.
//
// Each function is the accepted twin of a claim in
// fixtures/negative/integer_divisibility_claims.cpp, refused by
// negative/integer_divisibility.sh. `main` runs every function.

#include <cstdint>

// SPEC: ARITH-007
verified bool by_4_not_100_or_by_400(int n)
    ensures (result == ((n % 4 == 0 && n % 100 != 0) || n % 400 == 0))
{
    return (n % 4 == 0 && n % 100 != 0) || (n % 400 == 0);
}

// Either way the rule holds, `n` is a multiple of 4: a multiple of 400 is one.
verified bool rule_implies_by_4(int n)
    ensures (result ==> n % 4 == 0)
{
    return by_4_not_100_or_by_400(n);
}

// A multiple of 400 is one of 100, unsigned.
verified unsigned remainder_by_100(unsigned n)
    expects (n % 400u == 0u)
    ensures (result == 0u)
{
    return n % 100u;
}

// Twelve labels in three groups by a rule on a second argument, with every
// clause stated both ways.
// SPEC: CASE-015
verified int label_size(int n, int k)
    ensures ((k < 1 || k > 12 ==> result == 0) && result >= 0 && result <= 31 && (result != 0 ==> result >= 28) &&
             (result == 31 ==> (k == 1 || k == 3 || k == 5 || k == 7 || k == 8 || k == 10 || k == 12)) &&
             (result == 30 ==> (k == 4 || k == 6 || k == 9 || k == 11)) && (result == 29 ==> k == 2) &&
             (result == 28 ==> k == 2 && !((n % 4 == 0 && n % 100 != 0) || n % 400 == 0)) &&
             (k == 1 || k == 3 || k == 5 || k == 7 || k == 8 || k == 10 || k == 12 ==> result == 31) &&
             (k == 4 || k == 6 || k == 9 || k == 11 ==> result == 30) &&
             (k == 2 && ((n % 4 == 0 && n % 100 != 0) || n % 400 == 0) ==> result == 29) &&
             (k == 2 && !((n % 4 == 0 && n % 100 != 0) || n % 400 == 0) ==> result == 28))
{
    switch (k) {
        case 1:
        case 3:
        case 5:
        case 7:
        case 8:
        case 10:
        case 12:
            return 31;
        case 4:
        case 6:
        case 9:
        case 11:
            return 30;
        case 2:
            return by_4_not_100_or_by_400(n) ? 29 : 28;
        default:
            return 0;
    }
}

struct Packed {
    int64_t value = 0;
    int turns = 2;
};

// A nonzero multiple of ten divided by ten stays nonzero, and zero stays zero:
// `m = 10q + r` with `r` 0 and `m` not 0 leaves `q` not 0, and with `m` 0
// leaves `q` strictly between -1 and 1, which over the integers is 0.
// SPEC: ARITH-007
verified Packed strip_tens(Packed start)
    ensures ((result.value == 0) == (start.value == 0))
{
    Packed at = start;
    while (at.turns > 0 && at.value % 10 == 0)
        invariant ((at.value == 0) == (start.value == 0))
        decreases (static_cast<unsigned>(at.turns))
    {
        at.value /= 10;
        at.turns -= 1;
    }
    return at;
}

// The digits `index % 10` for each index from `first`, accumulated while they
// fit under `cap`, any cap up to INT64_MAX.
// SPEC: ARITH-002
verified bool accumulate(uint64_t first, uint64_t count, int64_t cap, int64_t& out)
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
        if (digit > cap || value > (cap - digit) / 10) {
            return false;
        }
        value = value * 10 + digit;
    }
    out = value;
    return true;
}

int main() {
    if (!by_4_not_100_or_by_400(2000) || by_4_not_100_or_by_400(1900) || !by_4_not_100_or_by_400(2024) ||
        by_4_not_100_or_by_400(2023)) {
        return 1;
    }
    if (!rule_implies_by_4(2000) || rule_implies_by_4(1900) || rule_implies_by_4(2023)) {
        return 2;
    }
    if (remainder_by_100(0u) != 0u || remainder_by_100(2000u) != 0u) {
        return 3;
    }
    if (label_size(2024, 2) != 29 || label_size(1900, 2) != 28 || label_size(2000, 2) != 29 ||
        label_size(2023, 12) != 31 || label_size(2023, 9) != 30 || label_size(2023, 13) != 0) {
        return 4;
    }
    int64_t out = -1;
    if (!accumulate(1u, 3u, INT64_MAX, out) || out != 123) {
        return 5;
    }
    out = -1;
    if (accumulate(1u, 3u, 100, out) || out != -1) {
        return 6;
    }
    out = -1;
    if (accumulate(0u, 0u, -5, out) || accumulate(4u, 2u, -5, out) || out != -1) {
        return 7;
    }
    if (strip_tens(Packed{1200, 2}).value != 12 || strip_tens(Packed{0, 2}).value != 0 ||
        strip_tens(Packed{-50, 1}).value != -5) {
        return 8;
    }
    return 0;
}
