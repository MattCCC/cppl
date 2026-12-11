// SPEC: CONSTRUCT-112, CONSTRUCT-122, DECLCOVER-011, ARITH-013
// Refused by name: a name bound to a bit-field the model does not cover -- one
// declared with a refinement, one wider than its type -- and an increment or
// a compound assignment through a name bound to a narrow bit-field, which
// computes in the type the width promotes it to.
// The accepted counterpart is fixtures/bit_field_bindings.cpp.

type Small = unsigned where (self < 4u);

struct Bits {
    unsigned low : 4;
    unsigned high : 4;
};

struct Gauge {
    Small level : 3;
};

struct Wide {
    unsigned char code : 9;
};

verified unsigned level_of(Gauge gauge)
    ensures (result < 8u)
{
    auto& [level] = gauge;
    return level;
}

verified unsigned code_of(Wide wide)
    ensures (result < 256u)
{
    const auto& [code] = wide;
    return code;
}

verified unsigned incremented(Bits bits)
    expects (bits.high < 15u)
    ensures (result == bits.high + 1u)
{
    auto [low, high] = bits;
    ++high;
    return high;
}

verified unsigned added(Bits bits)
    expects (bits.low < 15u)
    ensures (result == bits.low + 1u)
{
    auto& [low, high] = bits;
    low += 1u;
    return low;
}

int main() {
    return 0;
}
