// SPEC: CONSTRUCT-112, CONSTRUCT-122
// Refused: a name bound to a bit-field of a copy designates the copy's
// bit-field, so a store through it owes that the four bits hold the value,
// which nothing here gives.
// The accepted counterpart is fixtures/bit_field_bindings.cpp.

struct Bits {
    unsigned lo : 4;
    unsigned hi : 4;
};

verified unsigned low_bits(Bits bits, unsigned x)
    ensures (result == x)
{
    auto [lo, hi] = bits;
    lo = x;
    return lo;
}

int main() {
    return 0;
}
