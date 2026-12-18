// SPEC: CONSTRUCT-122, DECLCOVER-011, REFINE-060
// Fitting the field does not imply the refinement and vice versa.

type Small = unsigned where (self < 4u);

struct Gauge {
    Small level : 3;
    unsigned id : 4;

    verified unsigned read_level() const
        ensures (result < 3u)
    {
        return level;
    }
};

verified unsigned level_of(Gauge gauge)
    ensures (result < 3u)
{
    return gauge.level;
}

verified void outside(Gauge& gauge)
    ensures (true)
{
    gauge.level = 4u;
}

verified unsigned aggregate()
    ensures (result == 6u)
{
    Gauge gauge{6u, 0u};
    return gauge.level;
}

type UnderTen = unsigned where (self < 10u);

struct Narrow {
    UnderTen count : 3;
};

verified void too_wide(Narrow& item)
    ensures (true)
{
    item.count = 8u;
}

int main() {
    return 0;
}
