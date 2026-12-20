// SPEC: CONSTRUCT-022
verified static unsigned step(unsigned value)
    expects (value < 100u)
    ensures (result == value + 22u)
{
    return value + 22u;
}

verified unsigned probe(unsigned x)
    expects (x < 50u)
    ensures (result == x + 22u)
{
    const auto operation = &step;
    return operation(x);
}

int main() {
    return probe(2u) == 24u ? 0 : 1;
}
