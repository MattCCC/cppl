// SPEC: VERIFIED-022
// A scalar's empty braced list is its zero and a one-element list is that
// element, its effect included, so a claim of anything else is false. The
// accepted counterparts are `scalar` and `array_braced` in
// fixtures/braced_values.cpp.

verified unsigned zeroed(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned y{};
    return y + x;
}

verified unsigned element(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    unsigned y = 0u;
    y = {x++};
    return y + x;
}

verified unsigned left_out(unsigned x)
    expects (x < 100u)
    ensures (result == 1u + x + 1u)
{
    unsigned a[3] = {{1u}, x};
    return a[0] + a[1] + a[2];
}

int main() {
    return 0;
}
