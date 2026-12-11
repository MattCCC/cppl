// SPEC: CONSTRUCT-112
// Refused: a name bound to a bit-field designates storage narrower than its
// type, which this implementation does not model.
// The accepted counterpart is fixtures/structured_bindings.cpp.

struct Bits {
    unsigned lo : 4;
    unsigned hi : 4;
};

verified unsigned low_bits(Bits bits)
    ensures (result == bits.lo)
{
    auto [lo, hi] = bits;
    return lo;
}

int main() {
    return 0;
}
