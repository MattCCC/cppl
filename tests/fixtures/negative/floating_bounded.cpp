// SPEC: FLOAT-003
// Operations on unknown values whose literal bounds still admit an undefined
// evaluation. Bounds bound an operation only through rows of the kernel's
// float lemma table, so where they leave room for an overflow, a NaN, a zero
// divisor or an unrepresentable truncation the condition is left unproven at
// its position. Each sits one step past a bounded counterpart in
// `fixtures/floating_values.cpp` that is proven: a divisor bounded below only
// by +0 may be subnormal, and the quotient overflows (its divisor is shown
// nonzero); a sum of bounds near the greatest `double` overflows; a divisor
// whose bounds straddle zero may be zero; a factor not bounded above may be
// an infinity, and the product with a zero factor is a NaN; a truncation
// whose bound admits 2^31 overflows `int`. A claim a counterexample within
// the bounds falsifies is refused.

verified double positive_divisor(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > 0.0 && y < 2.0)
    ensures (true)
{
    return x / y;
}

verified double overflowing_sum(double x, double y)
    expects (x > -1.0 && x < 1.0e308 && y > -1.0 && y < 1.0e308)
    ensures (true)
{
    return x + y;
}

verified double straddling_divisor(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > -1.0 && y < 1.0)
    ensures (true)
{
    return x / y;
}

verified double unbounded_factor(double x, double y)
    expects (x > -1.0 && y > -1.0 && y < 1.0)
    ensures (true)
{
    return x * y;
}

verified int edge_truncated(float x)
    expects (x > -100.0f && x <= 2147483648.0f)
    ensures (true)
{
    return static_cast<int>(x);
}

verified double bounded_past(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > -1.0 && y < 1.0)
    ensures (result >= -1.0)
{
    return x + y;
}
