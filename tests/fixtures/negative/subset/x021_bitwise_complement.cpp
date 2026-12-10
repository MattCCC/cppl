// SPEC: CONSTRUCT-021
// RFC 0022: the refused twin of subset/x021_bitwise_complement.cpp (bitwise complement), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    ensures (result == x)
{
    return ~x;
}

int main() { return probe(0u) == ~0u ? 0 : 1; }
