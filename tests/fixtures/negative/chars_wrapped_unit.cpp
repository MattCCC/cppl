// SPEC: ARITH-003
// A promoted character's sum claimed to wrap at the character's width: twin
// of next_unit. `c + 1` is an `int` addition, and 65535 + 1 is 65536.
verified int next_unit(char16_t c)
    ensures (result <= 65535)
{
    return c + 1;
}
