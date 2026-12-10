// SPEC: CONSTRUCT-021
// No value is its own complement: twin of inverted.
verified unsigned inverted(unsigned x)
    ensures (result == x)
{
    return ~x;
}
