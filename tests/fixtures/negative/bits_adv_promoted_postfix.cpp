// SPEC: ARITH-013, EXPR-018
// The postfix form yields the value before the update.
verified unsigned char before(unsigned char y)
    expects (y < 255)
    ensures (result == y + 1)
{
    const unsigned char held = y++;
    return held;
}
