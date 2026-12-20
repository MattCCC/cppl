// SPEC: CONSTRUCT-110
verified static unsigned step(unsigned value)
    expects (value < 100u)
    ensures (result == value + 110u)
{
    return value + 110u;
}

verified unsigned probe(unsigned x)
    expects (x < 50u)
    ensures (result == x + 110u)
{
    unsigned (*const operation)(unsigned) = &step;
    return operation(x);
}

int main() {
    return probe(2u) == 112u ? 0 : 1;
}
