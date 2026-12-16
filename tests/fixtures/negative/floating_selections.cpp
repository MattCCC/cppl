// SPEC: FLOAT-001, FLOAT-003
// What a selected floating value cannot let through. A claim true of one arm
// only is refused, however the selection is written; an operation evaluated on
// one arm owes its condition there, where the other arm's condition shows
// nothing of it; and a NaN takes the arm a failed comparison leaves, so `?:`
// on `<` is no maximum of values that may be one. Driven by
// `negative/floating_selections.sh`; the accepted counterpart is
// `fixtures/floating_selections.cpp`.

verified double branched(bool b)
    ensures (result == 1.0)
{
    if (b) {
        return 1.0;
    }
    return 2.0;
}

verified double chosen(bool b)
    ensures (result == 1.0)
{
    return b ? 1.0 : 2.0;
}

verified double accumulated(bool b)
    ensures (result <= 0.75)
{
    double total = 0.5;
    total += b ? 0.25 : 0.5;
    return total;
}

verified double larger(double x, double y)
    ensures (result >= x)
{
    return x < y ? y : x;
}

verified int tested(bool b, double x)
    ensures (result == 1)
{
    if ((b ? x : 1.0) > 0.0) {
        return 1;
    }
    return 0;
}

verified double inverse(double x)
    ensures (true)
{
    return x < 2.0 ? 1.0 / x : 0.0;
}
