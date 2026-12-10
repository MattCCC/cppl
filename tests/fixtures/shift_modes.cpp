// Signed shifts as C++20 defines them (SPEC.md ARITH-005, 29.4, Annex T.5).
//
// From C++20 a signed `<<` is the value congruent to `x * 2^k` modulo `2^w`
// and a signed `>>` is `x / 2^k` rounded down, for every operand whose count
// is in range: nothing else is owed. Earlier modes leave a negative operand,
// and a left shift its type cannot hold, undefined or implementation-defined,
// so there every function here is refused for what it shifts.
// tests/e2e/shift_modes.sh verifies and runs it in C++20 and C++23, and
// refuses it in C++17.

// SPEC: ARITH-005, DEFINEDBEHAVIOR-005
// A negative operand shifted left: the product, where the type holds it.
verified int quadrupled(int x)
    expects (x >= -1000 && x <= 1000)
    ensures (result == x * 4)
{
    return x << 2;
}

// A left shift past the type's greatest value is reduced modulo 2^32.
verified int wrapped(int x)
    expects (x == 1073741824)
    ensures (result == -2147483647 - 1)
{
    return x << 1;
}

// A signed right shift rounds down, where division truncates.
verified int floor_half(int x)
    expects (x >= -1000 && x <= 1000)
    ensures (2 * result <= x && x <= 2 * result + 1)
{
    return x >> 1;
}

verified int minus_two(int x)
    expects (x == -3)
    ensures (result == -2 && result != x / 2)
{
    return x >> 1;
}

// By 31, every negative value is -1 and every other 0.
verified int sign_of(int x)
    ensures (result == (x < 0 ? -1 : 0))
{
    return x >> 31;
}

// The count is still owed, and a contract may state the shift itself.
verified int scaled_by(int x, int k)
    expects (k >= 0 && k < 32)
    ensures (result == x << k)
{
    return x << k;
}

// SPEC: EXPR-018
// A compound shift is the shift it is.
verified int updated(int x)
    expects (x >= -1000 && x <= 1000)
    ensures (result == (x < 0 ? -1 : 0))
{
    int y = x;
    y <<= 2;
    y >>= 31;
    return y;
}

int main() {
    if (quadrupled(-7) != -28 || wrapped(1073741824) != -2147483647 - 1) {
        return 1;
    }
    if (floor_half(-3) != -2 || floor_half(3) != 1 || minus_two(-3) != -2) {
        return 2;
    }
    if (sign_of(-5) != -1 || sign_of(5) != 0 || scaled_by(-1, 31) != -2147483647 - 1) {
        return 3;
    }
    if (updated(-5) != -1 || updated(5) != 0) {
        return 4;
    }
    return 0;
}
