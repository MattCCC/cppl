// Only the comparison stating the same order of the same operands converts
// (SPEC.md PROOF-020). Accepted twin: fixtures/complementary_orders.cpp.

proof weaker(unsigned x)
    proves (!(x >= 5u) ==> x < 6u)
{
    assume below : !(x >= 5u);
    exact below;
}

proof other_operand(unsigned x, unsigned y)
    proves (!(x >= 5u) ==> y < 5u)
{
    assume below : !(x >= 5u);
    exact below;
}

proof not_the_complement(unsigned x)
    proves (!(x >= 5u) ==> x <= 5u)
{
    assume below : !(x >= 5u);
    exact below;
}

proof other_type(int x)
    proves (!(x >= 5) ==> static_cast<long>(x) < 5l)
{
    assume below : !(x >= 5);
    exact below;
}

int main() {
    return 0;
}
