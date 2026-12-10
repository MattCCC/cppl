// SPEC: DEFINEDBEHAVIOR-005, ARITH-008
// An `unsigned char` is shifted as the `int` it is promoted to: 255 shifted
// left by 25 exceeds even `unsigned int`, undefined before C++20.
verified int char_high(unsigned char c)
    ensures (result >= 0)
{
    return c << 25;
}
