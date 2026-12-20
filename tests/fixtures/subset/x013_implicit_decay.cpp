// SPEC: CONSTRUCT-013
verified static unsigned step(unsigned value)
    expects (value < 100u)
    ensures (result == value + 13u)
{
    return value + 13u;
}

verified unsigned probe(unsigned x)
    expects (x < 50u)
    ensures (result == x + 13u)
{
    const auto operation = step;
    return operation(x);
}

int main() {
    return probe(2u) == 15u ? 0 : 1;
}
