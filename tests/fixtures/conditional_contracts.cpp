// SPEC: CONTRACT-001, CONTRACT-002, CONTRACT-003, CONTRACT-006, VERIFIED-009, VERIFIED-014, VERIFIED-015,
// VERIFIED-020, VERIFIED-025, VERIFIED-027, LOOP-002, LOOP-005, LOOP-006, CORRECT-002, CORRECT-006.
// The equality used to establish a bound is learned at entry, from a callee,
// on one branch, or at a loop head. The last two callers differ in totality.
pure unsigned capped(unsigned x) {
    if (x <= 10u)
        return x;
    return 10u;
}
verified unsigned limit(unsigned x)
    ensures (result == capped(x))
{
    return capped(x);
}
verified unsigned bounded(unsigned x)
    expects (x <= 10u)
    ensures (result == x)
{
    return x;
}
verified unsigned caller(unsigned x)
    ensures (result <= 10u)
{
    unsigned local = limit(x);
    if (local == 0u)
        return 0u;
    return bounded(local);
}
verified unsigned from_entry(unsigned x, unsigned y)
    expects (x == capped(y))
    ensures (result <= 10u)
{
    return x;
}
verified unsigned conditional(unsigned x, unsigned y)
    ensures (result <= 10u)
{
    if (x == capped(y))
        return x;
    return 0u;
}
verified unsigned from_loop(unsigned x, unsigned n)
    ensures (result <= 10u)
{
    unsigned value = capped(x);
    unsigned i = 0u;
    while (i < n)
        invariant (value == capped(x) && i <= n)
    {
        value = limit(x);
        ++i;
    }
    return value;
}
verified unsigned partial_client(unsigned x, unsigned n)
    ensures (result <= 10u)
{
    unsigned local = from_loop(x, n);
    return bounded(local);
}
verified unsigned total_loop(unsigned x, unsigned n)
    ensures (result <= 10u)
    decreases (n)
{
    unsigned value = capped(x);
    unsigned i = 0u;
    while (i < n)
        invariant (value == capped(x) && i <= n)
        decreases (n - i)
    {
        ++i;
        if (value == 0u)
            continue;
        value = limit(x);
    }
    return bounded(value);
}
int main() {
    return caller(25u) == 10u && caller(0u) == 0u && conditional(8u, 8u) == 8u && conditional(18u, 8u) == 0u &&
                   from_entry(10u, 13u) == 10u && partial_client(7u, 3u) == 7u && total_loop(0u, 2u) == 0u &&
                   total_loop(12u, 3u) == 10u
               ? 0
               : 1;
}
