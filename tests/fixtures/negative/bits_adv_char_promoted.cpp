// SPEC: DEFINEDBEHAVIOR-005, ARITH-008
// 255 shifted left by 24 is a value `int` does not hold, though `unsigned int`
// does. C++20 defines the result as the reduced value; C++17 leaves it
// undefined.
verified int char_top(unsigned char c)
    ensures (result >= 0 || result < 0)
{
    return c << 24;
}
