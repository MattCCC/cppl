// SPEC: DEFINEDBEHAVIOR-005, ARITH-008
// A `short` is promoted to `int` before the shift and may be negative: a
// negative value shifted left is undefined before C++20.
verified int short_doubled(short s)
    ensures (result == s * 2)
{
    return s << 1;
}
