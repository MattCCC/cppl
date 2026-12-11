// SPEC: CONSTRUCT-112, CONSTRUCT-122, DECLCOVER-011, ARITH-008
// Refused: a name bound to a bit-field designates the bit-field. A store
// through it owes that the width holds the value, unsigned or signed; a read
// holds only the values of the width; a store through a copy's name does not
// reach the original, and one through a reference's name reaches only its own
// member.
// The accepted counterpart is fixtures/bit_field_bindings.cpp.

struct Bits {
    unsigned low : 4;
    unsigned high : 4;
};

struct Signed {
    int delta : 5;
};

verified unsigned too_wide(unsigned x)
    expects (x < 32u)
    ensures (result == x)
{
    Bits bits{0u, 0u};
    auto& [low, high] = bits;
    low = x;
    return low;
}

verified int signed_too_wide(int x)
    expects (x >= -17 && x <= 15)
    ensures (result == x)
{
    Signed value{0};
    auto& [delta] = value;
    delta = x;
    return delta;
}

verified unsigned below_fifteen(Bits bits)
    ensures (result < 15u)
{
    auto [low, high] = bits;
    return low;
}

verified unsigned copy_reaches(unsigned x)
    expects (x < 16u)
    ensures (result == x)
{
    Bits bits{3u, 1u};
    auto [low, high] = bits;
    low = x;
    return bits.low;
}

verified void neighbour(Bits& bits, unsigned x)
    expects (x < 16u)
    ensures (bits.low == x)
{
    auto& [low, high] = bits;
    high = x;
}

int main() {
    return 0;
}
