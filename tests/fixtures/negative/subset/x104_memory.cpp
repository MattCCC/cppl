// SPEC: CONSTRUCT-104
verified unsigned probe(unsigned x)
    ensures (result == x)
{
    asm volatile("" : : "r"(x) : "memory");
    return x;
}
