// The refused twin of resource_reference/shared.cpp: the quotient is not under
// a test of its divisor, so nothing shows the divisor is not zero, and the
// profile does not cover the function (MEM-063).
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned shared(unsigned x, unsigned d) {
    return x / d;
}
