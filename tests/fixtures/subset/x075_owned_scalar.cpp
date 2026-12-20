// SPEC: CONSTRUCT-075, EXPR-026, EXPR-027, DEFINEDBEHAVIOR-015
verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned* cell = new unsigned(x + 1u);
    unsigned value = *cell;
    delete cell;
    return value;
}

int main() {
    return probe(2u) == 3u ? 0 : 1;
}
