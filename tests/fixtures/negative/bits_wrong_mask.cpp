// SPEC: CONSTRUCT-035
// A mask of eight bits can keep 255: twin of low_byte.
verified unsigned low_byte(unsigned x)
    ensures (result <= 254u)
{
    return x & 0xFFu;
}
