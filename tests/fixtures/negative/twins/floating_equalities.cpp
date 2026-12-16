// SPEC: EQ-001, EQ-008, FLOAT-002
// Claims that take C++'s `==` of floating values for their formal equality, or
// the other way around, compiled with `-ffp-contract=off`. Each function names
// the values its claim is false of. The accepted counterpart is
// `floating_equalities.cpp`.

verified double kept(double x)
    ensures (Eq<double>(result, x))
{
    return x;
}

// +0 == -0, and they are two values.
verified double replaced(double x, double y)
    expects (x == y)
    ensures (Eq<double>(result, x))
{
    return y;
}

// A NaN is one value, and is not `==` to itself.
verified bool reflexive(double x)
    ensures (result)
{
    return kept(x) == x;
}

// Nor do two values that are not ordered either way have to be one.
verified double unordered(double x, double y)
    expects (!(x < y) && !(y < x))
    ensures (Eq<double>(result, x))
{
    return y;
}

// 100 * 100 is 10000, whatever the two floating values are.
verified unsigned overscaled(double x, double y, unsigned a, unsigned b)
    expects (Eq<double>(x, y) && a <= 100u && b <= 100u)
    ensures (result <= 9999u)
{
    return a * b;
}

int main() {
    return 0;
}
