// SPEC: ARITH-011
// A shift of an unsigned value by the constant 3 is defined unconditionally,
// which ARITH-011 permits as a pure body. A pure body is refused today for any
// operation that owes a condition at all, as `x / 2u` is: conservative, and
// pinned so that admitting it is a decision made in a test.
pure unsigned times_eight_of(unsigned x) {
    return x << 3;
}

verified unsigned via_pure_shift(unsigned x)
    ensures (result == times_eight_of(x))
{
    return x << 3;
}
