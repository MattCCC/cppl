// SPEC: CONSTRUCT-035
// RFC 0022: the refused twin of subset/x035_bitwise_and.cpp (bitwise and), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    ensures (result == 1u)
{
    return x & 1u;
}

int main() { return probe(3u) == 1u ? 0 : 1; }
