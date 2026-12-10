// SPEC: ARITH-014, ARITH-008
// Whether a `wchar_t` may be negative is the target's: it is signed on
// x86_64 Linux and unsigned on AArch64 Linux. This claim holds on the second
// and not the first, and is verified or refused for the target the program is
// compiled for.
verified bool nonnegative(wchar_t c)
    ensures (result)
{
    return c >= 0;
}
