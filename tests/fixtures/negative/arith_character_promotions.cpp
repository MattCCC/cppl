// SPEC: ARITH-003, ARITH-008
// Each character type promotes as Clang records it: `char32_t` to `unsigned
// int`, since `int` cannot hold all its values, so its sum is modular, and
// `char16_t` to `int`, so its sum is never reduced to the character's width.
// A `wchar_t` holds values past 127 on every target. Each claim here says
// otherwise and is refused; fixtures/character_types.cpp states what holds.
verified unsigned char32_sum(char32_t a, char32_t b)
    ensures (result >= a)
{
    return a + b;
}

verified int char16_sum(char16_t a, char16_t b)
    ensures (result <= 65535)
{
    return a + b;
}

verified bool narrow_wide(wchar_t c)
    ensures (result)
{
    return c <= 127;
}

int main() {
    return 0;
}
