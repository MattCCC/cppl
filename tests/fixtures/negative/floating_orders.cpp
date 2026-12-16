// SPEC: FLOAT-001, FLOAT-002
// What the orders in scope do not decide of floating values. A comparison that
// fails may have seen a NaN, which is not at most itself and follows nothing,
// so no order is read from it; `x <= y` excludes neither `y <= x` nor equality;
// and `-x` of a zero is a zero. Driven by `negative/floating_orders.sh`; the
// accepted counterpart is `fixtures/floating_orders.cpp`.

verified double lifted(double x)
    ensures (result >= 0.0)
{
    if (x < 0.0) {
        return 0.0;
    }
    return x;
}

verified bool itself(double x)
    ensures (result)
{
    return x <= x;
}

verified bool strict(double x, double y)
    expects (x <= y)
    ensures (!result)
{
    return y <= x;
}

verified int apart(double x, double y)
    ensures (result == 0)
{
    if (x <= y) {
        if (y <= x) {
            return 1;
        }
    }
    return 0;
}

verified double flipped(double x)
    expects (x >= 0.0)
    ensures (result < 0.0)
{
    return -x;
}

verified bool unrelated(double x, double y, double z)
    expects (x < y && x < z)
    ensures (!result)
{
    return z < y;
}
