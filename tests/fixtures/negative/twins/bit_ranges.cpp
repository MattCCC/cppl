// SPEC: ARITH-005, CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037
// Ranges of bitwise operators one step past what C++ computes (SPEC.md 29.4).
// Each function names values its claim is false of. The accepted counterpart is
// `bit_ranges.cpp`; `negative/bit_ranges.sh` pins each refusal.

// 255 | 0 is 255.
verified unsigned narrower(unsigned x, unsigned y)
    expects (x <= 255u && y <= 255u)
    ensures (result <= 254u)
{
    return x | y;
}

// 0 | 256 is 256: both operands have to be bounded.
verified unsigned one_bounded(unsigned x, unsigned y)
    expects (x <= 255u)
    ensures (result <= 255u)
{
    return x | y;
}

// 512 ^ 511 is 1023: the bound both are below is no power of two.
verified unsigned no_power(unsigned x, unsigned y)
    expects (x <= 512u && y <= 512u)
    ensures (result <= 512u)
{
    return x ^ y;
}

// 0 | -1 is -1.
verified int signs(int x, int y)
    expects (x >= 0)
    ensures (result >= 0)
{
    return x | y;
}

// 0 & 0 & 0 is 0.
verified unsigned strictly_shared(unsigned x, unsigned y, unsigned z)
    ensures (result < x)
{
    return x & y & z;
}

// (1 | 0) & 1 is 1, and `y` is 0.
verified unsigned by_one_operand(unsigned x, unsigned y, unsigned z)
    ensures (result <= y)
{
    return (x | y) & z;
}

int main() {
    return 0;
}
