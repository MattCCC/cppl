// SPEC: VERIFIED-009, CONSTRUCT-063
// Claims a deduced return type does not support: each is refused, whatever the
// type C++ deduces.

struct Pair {
    unsigned first;
    unsigned second;
};

verified auto off_by_one(unsigned x)
    ensures (result == x + 1u)
{
    return x;
}

// The value returned is an `unsigned char`, whatever `x` was.
verified auto narrowed(unsigned x)
    ensures (result == x)
{
    return static_cast<unsigned char>(x);
}

verified auto swapped(unsigned a, unsigned b)
    ensures (result.first == a && result.second == b)
{
    return Pair{b, a};
}

verified auto untouched(unsigned& x)
    ensures (x == 0u)
{
    if (x == 1u) {
        return;
    }
    x = 0u;
}

struct Gauge {
    unsigned level;

    verified operator auto() const
        ensures (result == level + 1u)
    {
        return level;
    }
};

int main() {
    return 0;
}
