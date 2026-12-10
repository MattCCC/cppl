// Shifts and bitwise operators at their edges (SPEC.md ARITH-005, ARITH-009,
// ARITH-010, 29.4, Annex T.4, T.5).
//
// Each function sits one step inside a boundary its twin in
// tests/fixtures/negative/bits_adv_*.cpp crosses, refused by
// tests/negative/bit_operations_adversarial.sh: 64-bit operands and counts at
// 62 and 63, counts of narrow, short and unsigned types, shifts a
// short-circuit or a conditional guards, shifts and masks in clauses,
// refinements and loop invariants, `~` at the extremes of a signed type,
// nested shifts, narrow operands promoted before the shift, and masks of a
// negative value. `main` runs every function and checks what it computes.

#include <climits>

// ---- 64-bit operands and counts at the top --------------------------------

// SPEC: ARITH-005, DEFINEDBEHAVIOR-004
verified unsigned long long top_bit(unsigned long long x)
    ensures (result == x * 9223372036854775808ull)
{
    return x << 63;
}

verified unsigned long long top_of(unsigned long long x)
    ensures (result <= 1ull)
{
    return x >> 63;
}

// SPEC: DEFINEDBEHAVIOR-005
// A signed operand shifted to the top is defined only when it is zero, and to
// the bit below only when it is at most one.
verified long long zero_to_top(long long x)
    expects (x == 0)
    ensures (result == 0)
{
    return x << 63;
}

verified long long sixty_two(long long x)
    expects (x >= 0 && x <= 1)
    ensures (result == x * 4611686018427387904ll)
{
    return x << 62;
}

// ---- counts of narrow, short and unsigned types ----------------------------

// SPEC: DEFINEDBEHAVIOR-004, ARITH-008
// The count is promoted before the shift; its own type decides which bound it
// owes, and an unsigned count owes no lower one.
verified unsigned by_narrow(unsigned x, unsigned char k)
    expects (k < 32)
    ensures (result == x << k)
{
    return x << k;
}

verified unsigned by_unsigned(unsigned x, unsigned k)
    expects (k < 32u)
    ensures (result == x >> k)
{
    return x >> k;
}

verified unsigned by_short(unsigned x, short k)
    expects (k >= 0 && k < 32)
    ensures (result == x << k)
{
    return x << k;
}

// ---- shifts a short-circuit or a conditional guards ------------------------

// SPEC: ARITH-009, BOUNDARYEX-001
// The count is owed only where the shift is evaluated, under the operands of
// `&&`, `||` and `?:` that select it.
verified unsigned guarded(unsigned x, int k)
    ensures (result <= 1u)
{
    if (k >= 0 && k < 32 && (x << k) > 0u) {
        return 1u;
    }
    return 0u;
}

verified unsigned guarded_or(unsigned x, int k)
    ensures (result <= 1u)
{
    if (k < 0 || k >= 32 || (x >> k) == 0u) {
        return 0u;
    }
    return 1u;
}

verified unsigned guarded_choice(unsigned x, int k)
    ensures (k < 0 || k >= 32 || result == x >> k)
{
    return k >= 0 && k < 32 ? x >> k : 0u;
}

// ---- shifts and masks in specifications ------------------------------------

// SPEC: ARITH-010, ADMISSIBLE-005
// A clause that shifts is stated with its own count condition; the
// precondition supplies it.
verified unsigned in_clause(unsigned x, int k)
    expects (k >= 0 && k < 32)
    ensures (result <= (x >> k))
{
    return 0u;
}

verified unsigned masked_clause(unsigned x)
    ensures ((result & 0xFFFFFF00u) == 0u)
{
    return x & 0xFFu;
}

type LowByte = unsigned where ((self & 0xFFFFFF00u) == 0u);

verified LowByte low_refined(unsigned x) {
    return x & 0xFFu;
}

pure unsigned low_of(unsigned x) {
    return x & 0xFFu;
}

// SPEC: ARITH-011
// A mask owes nothing, so a pure function may use one.
verified unsigned via_pure(unsigned x)
    ensures (result == low_of(x) && result <= 255u)
{
    return x & 0xFFu;
}

// SPEC: ARITH-010, EXPR-018
verified unsigned loop_halves(unsigned x)
    ensures (result <= 255u)
{
    unsigned y = x & 0xFFu;
    unsigned i = 0u;
    while (i < 4u)
        invariant (i <= 4u && y <= 255u)
        decreases (4u - i)
    {
        y >>= 1;
        ++i;
    }
    return y;
}

verified unsigned loop_doubles(unsigned x)
    ensures (result <= 255u)
{
    unsigned y = x & 0x7Fu;
    while (y != 0u && y < 128u)
        invariant (y <= 255u)
        decreases (256u - y)
    {
        y <<= 1;
    }
    return y;
}

// ---- `~` at the extremes of a signed type ----------------------------------

// SPEC: CONSTRUCT-021
verified int not_min()
    ensures (result == INT_MAX)
{
    return ~INT_MIN;
}

verified int not_max()
    ensures (result == INT_MIN)
{
    return ~INT_MAX;
}

verified long long not_llmin(long long x)
    expects (x == LLONG_MIN)
    ensures (result == LLONG_MAX)
{
    return ~x;
}

// ---- nested shifts ---------------------------------------------------------

// SPEC: ARITH-005
verified unsigned nested(unsigned x)
    ensures (result <= x)
{
    return (x >> 3) << 3;
}

verified unsigned nested_up(unsigned x)
    expects (x < 1024u)
    ensures (result == x * 2u)
{
    return (x << 2) >> 1;
}

// ---- narrow operands promoted before the shift -----------------------------

// SPEC: ARITH-008, DEFINEDBEHAVIOR-005
// An `unsigned char` or `short` is shifted as the `int` it is promoted to, so
// it owes the signed bounds of `int`.
verified int char_promoted(unsigned char c)
    ensures (result == c * 16)
{
    return c << 4;
}

verified int char_high(unsigned char c)
    expects (c < 128)
    ensures (result == c * 16777216)
{
    return c << 24;
}

verified int short_halved(short s)
    expects (s >= 0)
    ensures (result == s / 2)
{
    return s >> 1;
}

// ---- masks of a negative value ---------------------------------------------

// SPEC: ARITH-005, CONSTRUCT-035
// A mask reads the two's-complement bits, so a negative value keeps its low
// byte and a mask of -1 is the mask itself.
verified int negative_mask(int x)
    expects (x < 0)
    ensures (result >= 0 && result <= 255)
{
    return x & 0xFF;
}

verified int minus_one_mask()
    ensures (result == 255)
{
    return -1 & 0xFF;
}

int main() {
    if (top_bit(1ull) != 9223372036854775808ull || top_bit(2ull) != 0ull || top_of(~0ull) != 1ull ||
        top_of(1ull) != 0ull || zero_to_top(0) != 0 || sixty_two(1) != 4611686018427387904ll) {
        return 1;
    }
    if (by_narrow(1u, 31) != 2147483648u || by_unsigned(0x80000000u, 31u) != 1u || by_short(3u, 2) != 12u) {
        return 2;
    }
    if (guarded(1u, 3) != 1u || guarded(1u, 40) != 0u || guarded(1u, -1) != 0u || guarded_or(8u, 3) != 1u ||
        guarded_or(8u, 40) != 0u || guarded_choice(8u, 3) != 1u || guarded_choice(8u, -2) != 0u) {
        return 3;
    }
    if (in_clause(5u, 1) != 0u || masked_clause(0x1234u) != 0x34u || low_refined(0xABCDu) != 0xCDu ||
        via_pure(0x1FFu) != 0xFFu || loop_halves(0xF0u) != 0x0Fu || loop_doubles(3u) != 192u ||
        loop_doubles(0u) != 0u) {
        return 4;
    }
    if (not_min() != INT_MAX || not_max() != INT_MIN || not_llmin(LLONG_MIN) != LLONG_MAX) {
        return 5;
    }
    if (nested(0x17u) != 0x10u || nested_up(1023u) != 2046u) {
        return 6;
    }
    if (char_promoted(255) != 4080 || char_high(127) != 2130706432 || short_halved(32767) != 16383) {
        return 7;
    }
    if (negative_mask(-1) != 255 || negative_mask(-256) != 0 || negative_mask(INT_MIN) != 0 ||
        minus_one_mask() != 255) {
        return 8;
    }
    return 0;
}
