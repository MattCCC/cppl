// SPEC: CONSTRUCT-037
// RFC 0022: the refused twin of subset/x037_bitwise_xor.cpp (bitwise xor), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    ensures (result == x + 1u)
{
    return x ^ 1u;
}

int main() { return probe(2u) == 3u ? 0 : 1; }
