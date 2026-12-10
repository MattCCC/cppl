// SPEC: CONSTRUCT-034
// RFC 0022: the refused twin of subset/x034_right_shift.cpp (right shift), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    ensures (result == x / 4u)
{
    return x >> 1;
}

int main() { return probe(4u) == 2u ? 0 : 1; }
