// SPEC: ARITH-003, DECLCOVER-011
// A bit-field holds only the values of its width, and C++ promotes it by that
// width, not by its declared type: `unsigned low : 31` promotes to `int`, so
// `low + 1` is a signed addition that overflows at the bit-field's greatest
// value, and `unsigned all : 32` to `unsigned int`, so `all + 1u` wraps to 0
// rather than exceeding it.
struct Bits {
    unsigned low : 31;
    unsigned all : 32;
};

verified int low_successor(Bits bits)
    ensures (result == result)
{
    return bits.low + 1;
}

verified unsigned all_successor(Bits bits)
    ensures (result > bits.all)
{
    return bits.all + 1u;
}

int main() {
    return 0;
}
