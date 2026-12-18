// SPEC: CONSTRUCT-112, CONSTRUCT-122, DECLCOVER-011
// Writing a field owes its refinement. Padding does not reduce a value's range.
// The accepted counterpart is fixtures/bit_field_bindings.cpp.

type Small = unsigned where (self < 4u);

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
    level = 4u;
    return level;
}

verified unsigned code_of(Wide wide)
    ensures (result < 255u)
{
    const auto& [code] = wide;
    return code;
}

struct Device {
    volatile unsigned status : 3;
};

verified unsigned watched(Device& device)
    ensures (result < 8u)
{
    auto& [status] = device;
    return status;
}

int main() {
    return 0;
}
