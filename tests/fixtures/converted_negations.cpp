// SPEC: ARITH-008, ARITH-019, EQ-007
// A negated Boolean that is converted to an integer type and compared with a
// constant is the value of that Boolean: beneath a hint to the optimizer, whose
// operand is a `long`, in a condition written as an integer, and in a clause.
// negative/converted_negations.cpp states the opposite of each.
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)

verified int hinted(bool b)
    ensures (result == (b ? 0 : 1))
{
    if (likely(!b)) {
        return 1;
    }
    return 0;
}

verified int hinted_against(bool b)
    ensures (result == (b ? 1 : 0))
{
    if (unlikely(!b)) {
        return 0;
    }
    return 1;
}

verified int hinted_conjunction(int x, int y)
    ensures (result == ((x > 0 && y > 0) ? 0 : 1))
{
    if (unlikely(!(x > 0 && y > 0))) {
        return 1;
    }
    return 0;
}

verified int converted(bool b)
    ensures (result == (b ? 0 : 1))
{
    if (static_cast<long>(!b)) {
        return 1;
    }
    return 0;
}

verified int compared(bool b)
    ensures (result == (b ? 0 : 1))
{
    if (static_cast<unsigned char>(!b) == 1) {
        return 1;
    }
    return 0;
}

verified int supposed(bool b)
    expects (static_cast<int>(!b) != 0)
    ensures (result == 1)
{
    if (b) {
        return 0;
    }
    return 1;
}

int main() {
    const int hints = hinted(false) + hinted_against(true) + hinted_conjunction(1, -1);
    const int conversions = converted(false) + compared(false) + supposed(false);
    return hints + conversions + hinted(true) + hinted_conjunction(1, 1) - 6;
}
