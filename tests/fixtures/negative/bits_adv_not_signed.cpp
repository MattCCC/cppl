// SPEC: CONSTRUCT-021
// The complement of -1 is 0, which is not negative.
verified int inverted(int x)
    expects (x >= -1)
    ensures (result < 0)
{
    return ~x;
}
