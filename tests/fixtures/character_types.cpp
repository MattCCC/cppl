// The character types as the integers Clang resolves them to (SPEC.md
// ARITH-003, ARITH-008).
//
// `char16_t`, `char32_t` and `char8_t` have the representation of the unsigned
// integer types C++ gives them, at the width Clang gives them; `wchar_t` is
// signed or not as the target makes it, which the Clang driver reports. Each
// promotes, and converts, exactly as Clang records it. tests/e2e/character_types.sh
// verifies and runs this in C++20 and C++23, where `char8_t` is a type.

// SPEC: ARITH-003
// A promoted character is an `int`: the sum is an `int` addition, never one
// wrapped at the character's width.
verified int next_unit(char16_t c)
    ensures (result == c + 1 && result >= 1 && result <= 65536)
{
    return c + 1;
}

// `char32_t` is as wide as `unsigned int` and promotes to it, so its sum wraps
// as an unsigned one does.
verified unsigned next_point(char32_t c)
    ensures (result == c + 1u)
{
    return c + 1u;
}

// SPEC: ARITH-008
// A conversion to a narrower unsigned character keeps a value it holds, and
// reduces one it does not.
verified char16_t narrowed(char32_t c)
    expects (c <= 65535u)
    ensures (result == c)
{
    return static_cast<char16_t>(c);
}

verified char16_t low_unit(char32_t c)
    expects (c == 0x1F600u)
    ensures (result == 0xF600u)
{
    return static_cast<char16_t>(c);
}

verified bool is_ascii(char8_t c)
    ensures (result == (c < 128))
{
    return c < 128;
}

// Whatever its signedness, a `wchar_t` holds every value from 0 to 127.
verified int wide_digit(wchar_t c)
    expects (c >= L'0' && c <= L'9')
    ensures (result >= 0 && result <= 9)
{
    return c - L'0';
}

verified char32_t widened(char16_t c)
    ensures (result == c && result <= 65535u)
{
    return c;
}

int main() {
    if (next_unit(u'A') != 66 || next_unit(static_cast<char16_t>(65535)) != 65536) {
        return 1;
    }
    if (next_point(U'\U0010FFFF') != 0x110000u || low_unit(U'\U0001F600') != 0xF600u) {
        return 2;
    }
    if (!is_ascii(u8'a') || wide_digit(L'7') != 7 || widened(u'z') != U'z' || narrowed(U'q') != u'q') {
        return 3;
    }
    return 0;
}
