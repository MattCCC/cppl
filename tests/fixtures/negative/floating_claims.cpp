// SPEC: FLOAT-001, FLOAT-002
// Claims that would hold of real numbers, or of floating values that are never
// a NaN, and do not hold of binary32 and binary64: each is refused at its
// function. 0.1 + 0.2 is not 0.3; a NaN equals nothing, itself included, and
// is neither less than nor at least anything; `<` does not follow from `<=`;
// truncation is not rounding; a conversion to binary32 may map two integers to
// one value; -0.0 is not less than 0.0; and a member kept unchanged need not
// equal itself. The accepted counterpart is
// `fixtures/floating_values.cpp`, driven by `e2e/floating_values.sh`.

verified bool tenths()
    ensures (result)
{
    return 0.1 + 0.2 == 0.3;
}

verified double same(double x)
    ensures (result == x)
{
    return x;
}

verified bool complement(double x, double y)
    ensures (result == !(x < y))
{
    return x >= y;
}

verified bool crossed(double a, double b, double c)
    expects (a < b && c < b)
    ensures (result)
{
    return a < c;
}

verified bool strict(double a, double b, double c)
    expects (a <= b && b <= c)
    ensures (result)
{
    return a < c;
}

verified int rounded()
    ensures (result == 2)
{
    return static_cast<int>(1.5);
}

verified bool separated(int m, int n)
    expects (m < n)
    ensures (result)
{
    return static_cast<float>(m) < static_cast<float>(n);
}

verified bool signed_zero()
    ensures (result)
{
    return -0.0 < 0.0;
}

verified double precise()
    ensures (result > 16777216.0)
{
    float x = 16777216.0f;
    x += 1.0f;
    return x;
}

struct Point {
    double x;
    float y;
};

verified Point kept(Point p)
    ensures (result.y == p.y)
{
    return p;
}
