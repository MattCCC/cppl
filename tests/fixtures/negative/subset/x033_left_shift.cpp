// SPEC: CONSTRUCT-033
// RFC 0022: the refused twin of subset/x033_left_shift.cpp (left shift), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    expects (x < 16u)
    ensures (result == x * 4u)
{
    return x << 1;
}

int main() { return probe(2u) == 4u ? 0 : 1; }
