// SPEC: CONSTRUCT-103
// RFC 0022: the refused twin of subset/x103_throw_expression.cpp (throw expression), the same
// program with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    ensures (result <= 1000u)
{
    if (x > 1001u) {
        throw 1;
    }
    return x;
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
