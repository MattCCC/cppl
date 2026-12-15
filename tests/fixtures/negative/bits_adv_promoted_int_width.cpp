// SPEC: ARITH-013, DEFINEDBEHAVIOR-004
// Where `int` has 16 bits, as for AVR, adding one to the greatest `short`
// overflows `int` itself; where it has 32, only the conversion back fails.
verified short raised(short y)
    ensures (result <= 32767)
{
    ++y;
    return y;
}
