// SPEC: CONSTRUCT-056
// RFC 0022: the refused twin of subset/x056_overloaded_subscript.cpp (overloaded subscript), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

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
    expects (p.start < 10u)
    ensures (result == p.start + p.step * 3u)
{
    return p[3u];
}

int main() {
    return probe(Progression{1u, 2u}) == 7u ? 0 : 1;
}
