// SPEC: ARITH-008
// A conversion to a narrower character claimed to keep every value: twin of
// narrowed. A code point above 65535 is reduced modulo 65536.
verified char16_t narrowed(char32_t c)
    ensures (result == c)
{
    return static_cast<char16_t>(c);
}
