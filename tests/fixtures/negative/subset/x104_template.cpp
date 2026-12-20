// SPEC: CONSTRUCT-104
verified unsigned probe(unsigned x)
    ensures (result == x)
{
    asm volatile("nop" : : "r"(x));
    return x;
}
