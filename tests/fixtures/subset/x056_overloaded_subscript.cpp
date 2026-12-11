// SPEC: CONSTRUCT-056
// RFC 0022, the V1 verified subset: a verified body may use this construct, overloaded subscript,
// and it is modeled. Its refused twin is negative/subset/x056_overloaded_subscript.cpp.

struct Progression {
    unsigned start;
    unsigned step;

    verified unsigned operator[](unsigned index) const
        expects (start < 1000u && step < 1000u && index < 1000u)
        ensures (result == start + step * index)
    {
        return start + step * index;
    }
};

verified unsigned probe(Progression p)
    expects (p.start < 10u && p.step < 10u)
    ensures (result == p.start + p.step * 3u)
{
    return p[3u];
}

int main() {
    return probe(Progression{1u, 2u}) == 7u ? 0 : 1;
}
