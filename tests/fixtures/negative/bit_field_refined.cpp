// SPEC: CONSTRUCT-122, DECLCOVER-011, REFINE-060
// A bit-field declared with a refinement is not modeled: the refinement's
// predicate is stated of its declared type, and the bit-field holds the values
// of its width.

type Small = unsigned where (self < 4u);

struct Gauge {
    Small level : 3;
    unsigned id : 4;

    verified unsigned read_level() const
        ensures (result < 4u)
    {
        return level;
    }
};

verified unsigned level_of(Gauge gauge)
    ensures (result < 4u)
{
    return gauge.level;
}

int main() {
    return 0;
}
