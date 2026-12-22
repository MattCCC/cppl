// Shifts and bitwise operators (SPEC.md ARITH-005, 29.4, Annex T.4, T.5).
//
// Each operator denotes the value C++ gives it, stated with the core's ring
// operations, its truncating quotient and its remainder: no primitive of the
// core is a bit operation. Every shift owes a count in range on the path that
// evaluates it, and before C++20 a signed shift a nonnegative operand and,
// shifting left, a result its type holds (fixtures/shift_modes.cpp shifts what
// only C++20 defines). Each function is the accepted twin of a program in
// tests/fixtures/negative/bits_*.cpp, refused by tests/negative/bit_operations.sh.
// `main` runs every function and checks what it computes.

// ---- shifts by a constant ----------------------------------------------------

// SPEC: ARITH-005, DEFINEDBEHAVIOR-004
verified unsigned times_eight(unsigned x)
    ensures (result == x * 8u)
{
    return x << 3;
}

verified unsigned sixteenth(unsigned x)
    ensures (result == x / 16u && result <= 268435455u)
{
    return x >> 4;
}

verified unsigned long long wide_shift(unsigned long long x)
    ensures (result == x * 1024ull)
{
    return x << 10;
}

// SPEC: DEFINEDBEHAVIOR-005
// Before C++20 a signed operand owes to be nonnegative, and shifted left, to
// stay within its type: 1000 times 4 does.
verified int scaled(int x)
    expects (x >= 0 && x <= 1000)
    ensures (result == x * 4)
{
    return x << 2;
}

verified int halved(int x)
    expects (x >= 0)
    ensures (result == x / 2)
{
    return x >> 1;
}

// ---- shifts by a count -------------------------------------------------------

// The count keeps its own type, and the precondition puts it in range.
verified unsigned shifted_by(unsigned x, int k)
    expects (k >= 0 && k < 32)
    ensures (result == x << k)
{
    return x << k;
}

// ---- bitwise operators -------------------------------------------------------

// SPEC: CONSTRUCT-035
// A mask of low bits keeps the remainder by its power of two.
verified unsigned low_byte(unsigned x)
    ensures (result <= 255u && result == x % 256u)
{
    return x & 0xFFu;
}

// SPEC: CONSTRUCT-021
verified unsigned inverted(unsigned x)
    ensures (result == 4294967295u - x)
{
    return ~x;
}

verified int signed_inverted(int x)
    ensures (result == -1 - x)
{
    return ~x;
}

// SPEC: CONSTRUCT-036, CONSTRUCT-037
verified unsigned folded()
    ensures (result == 15u)
{
    return ((0xFFu & 0x3Cu) >> 2) ^ 0u | 0x0Fu;
}

verified unsigned with_flags(unsigned x, unsigned y)
    ensures (result == (x | y))
{
    return x | y;
}

verified unsigned toggled(unsigned x, unsigned y)
    ensures (result == (x ^ y))
{
    return x ^ y;
}

// These declarations force the independent scalar lowering pass to audit
// canonical bit terms, including masked runs and a mixed-type shift count.
law audit_mask_runs(unsigned x)
    proves ((x & 0x55u) == (x & 0x55u));

law audit_unknown_bits(unsigned x, unsigned y)
    proves ((x | y) == (x | y) && (x ^ y) == (x ^ y));

law audit_shift_count(unsigned x, int n)
    proves ((n >= 0 && n < 32) ==> (x << n) == (x << n));

// ---- compound assignment -----------------------------------------------------

// SPEC: EXPR-018, ARITH-013
verified unsigned updated(unsigned x)
    ensures (result <= 127u)
{
    unsigned y = x;
    y |= 4u;
    y ^= 1u;
    y &= 0xFFu;
    y <<= 1;
    y >>= 2;
    return y;
}

// The shift is computed at `int` and converted back. False twin:
// `bits_adv_promoted_update`.
verified unsigned char doubled(unsigned char y)
    expects (y < 128)
    ensures (result == y * 2)
{
    y <<= 1;
    return y;
}

// SPEC: ARITH-013
// `++` and `--` on a type narrower than `int` add or subtract one at `int` and
// convert back, so an unsigned one wraps and a signed one owes its range. False
// twins: `bits_adv_promoted_increment`, `bits_adv_promoted_decrement`.
verified unsigned char next(unsigned char y)
    ensures (result == (y == 255 ? 0 : y + 1))
{
    ++y;
    return y;
}

verified unsigned short previous(unsigned short y)
    ensures (result == (y == 0 ? 65535 : y - 1))
{
    y--;
    return y;
}

verified short stepped(short y)
    expects (y < 32767)
    ensures (result == y)
{
    const short held = y++;
    return held;
}

verified signed char lowered(signed char y)
    expects (y > -128)
    ensures (result == y - 1)
{
    return --y;
}

int main() {
    if (times_eight(5) != 40u || sixteenth(320) != 20u || wide_shift(3) != 3072ull) {
        return 1;
    }
    if (scaled(1000) != 4000 || halved(9) != 4) {
        return 2;
    }
    if (shifted_by(1, 31) != 2147483648u || shifted_by(7, 0) != 7u) {
        return 3;
    }
    if (low_byte(0x1234u) != 0x34u || inverted(0) != 4294967295u || signed_inverted(5) != -6) {
        return 4;
    }
    if (folded() != 15u || with_flags(0x50u, 0x05u) != 0x55u || toggled(0x0Fu, 0xFFu) != 0xF0u) {
        return 5;
    }
    if (updated(0x81u) != 0x42u) {
        return 6;
    }
    if (next(255) != 0 || next(7) != 8 || previous(0) != 65535 || stepped(-3) != -3 || lowered(-127) != -128) {
        return 7;
    }
    return 0;
}
