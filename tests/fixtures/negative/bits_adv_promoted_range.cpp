// SPEC: ARITH-013, DEFINEDBEHAVIOR-004
// One past the greatest `signed char` is an `int` of 128, which the type does
// not represent.
verified signed char raised(signed char y)
    ensures (result <= 127)
{
    ++y;
    return y;
}
