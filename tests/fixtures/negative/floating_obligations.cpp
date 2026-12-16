// SPEC: FLOAT-003
// What C++ leaves undefined of a floating operation is owed on the path that
// evaluates it, read as the standard states it and never discharged by what
// IEC 559 defines there: a divisor that may be +0 or -0, a result that may
// overflow or be a NaN no operand is, and a truncation the integer type may
// not hold are each left unproven, at the operation's position, as is the
// precondition of a call inside a floating operation. The accepted
// counterpart is `fixtures/floating_values.cpp`, driven by
// `e2e/floating_values.sh`.

verified bool ratio(double x, double y)
    ensures (true)
{
    return x / y < 1.0;
}

verified double negative_zero()
    ensures (true)
{
    return 1.0 / -0.0;
}

verified double overflow()
    ensures (true)
{
    return 1e308 * 10.0;
}

verified bool difference(double x, double y)
    ensures (true)
{
    return x - y < 0.0;
}

verified int out_of_range()
    ensures (true)
{
    return static_cast<int>(2147483648.0);
}

verified unsigned below_zero()
    ensures (true)
{
    return static_cast<unsigned>(-1.0);
}

verified unsigned bounded(double x)
    expects (x < 100.0 && x > -2.0)
    ensures (true)
{
    return static_cast<unsigned>(x);
}

verified float narrowing()
    ensures (true)
{
    return static_cast<float>(1e39);
}

verified double doubled(double x)
    ensures (true)
{
    return x + x;
}

verified int identity(int n)
    expects (n >= 0 && n < 10)
    ensures (result == n)
{
    return n;
}

verified bool converted_call(int n)
    ensures (true)
{
    return static_cast<double>(identity(n)) < 100.0;
}

verified double quotient_of_zeros()
    ensures (true)
{
    return 0.0 / 0.0;
}
