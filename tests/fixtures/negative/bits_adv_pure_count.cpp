// SPEC: ARITH-011
// A pure function is a total definition, and a shift by its parameter is
// defined only under a condition on it.
pure unsigned shifted_by(unsigned x, int k) {
    return x << k;
}

verified unsigned through(unsigned x)
    ensures (result == shifted_by(x, 3))
{
    return x << 3;
}
