// SPEC: CONSTRUCT-122, DECLCOVER-011, EDGECASE-061
// A bit-field's default member initializer (C++20) is not modeled: libclang
// shows the bit-field's width where the initializer would be, so reading it
// would claim this count is 3, its width, when C++ makes it 5. Whether the
// object is value-initialized or default-initialized, it is refused by name.

struct Defaulted {
    unsigned count : 3 = 5u;
    unsigned other : 4;
};

verified unsigned width_read()
    ensures (result == 3u)
{
    Defaulted value{};
    return value.count;
}

verified unsigned default_initialized()
    ensures (result == 5u)
{
    Defaulted value;
    value.other = 0u;
    return value.count;
}

int main() {
    return static_cast<int>(width_read() + default_initialized());
}
