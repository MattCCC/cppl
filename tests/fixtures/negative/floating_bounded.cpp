// SPEC: FLOAT-003
// Operations on unknown values that literal bounds in a precondition make
// defined, but that are not shown to be: the core's float lemma table states
// no finiteness or range of a bounded unknown, and no row from an order to
// `==`, so each condition is left unproven at its position rather than
// discharged by appeal to anything the kernel has not checked. Each moves to
// `fixtures/floating_values.cpp` when the rows RFC 0030 owes land, except
// the quotient by a divisor bounded only below by +0: a subnormal divisor
// overflows it, and its range stays unproven.

verified double sum(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > -1.0 && y < 1.0)
    ensures (true)
{
    return x + y;
}

verified double difference(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > -1.0 && y < 1.0)
    ensures (true)
{
    return x - y;
}

verified double product(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > -1.0 && y < 1.0)
    ensures (true)
{
    return x * y;
}

verified double quotient(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > 0.5 && y < 2.0)
    ensures (true)
{
    return x / y;
}

verified double negated(double x)
    expects (x > -1.0 && x < 1.0)
    ensures (true)
{
    return -x;
}

verified double positive_divisor(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > 0.0 && y < 2.0)
    ensures (true)
{
    return x / y;
}

verified int truncated(float x)
    expects (x > -100.0f && x < 100.0f)
    ensures (true)
{
    return static_cast<int>(x);
}
