// SPEC: CONSTRUCT-104, DEFINEDBEHAVIOR-002
verified unsigned probe(unsigned x, unsigned divisor)
    ensures (result == x)
{
    asm volatile("" : : "r"(x / divisor));
    return x;
}

int main() {
    return probe(7u, 2u) == 7u ? 0 : 1;
}
