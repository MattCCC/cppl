// SPEC: CONSTRUCT-122, DECLCOVER-011, EDGECASE-061
// A field of width 3 initialized with 5 does not hold its width.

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
    ensures (result == 3u)
{
    Defaulted value;
    value.other = 0u;
    return value.count;
}

struct Constructed {
    unsigned count : 3 = 5u;

    verified Constructed()
        ensures (count == 3u) {}
};

struct TooLarge {
    unsigned count : 3 = 8u;
};

verified unsigned narrowed()
    ensures (result == 0u)
{
    TooLarge value{};
    return value.count;
}

struct Computed {
    unsigned count : 3 = 2u + 3u;
};

verified unsigned computed()
    ensures (result == 3u)
{
    Computed value{};
    return value.count;
}

int main() {
    return static_cast<int>(width_read() + default_initialized());
}
