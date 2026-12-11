// SPEC: CONSTRUCT-081
// RFC 0022, the V1 verified subset: a verified body may use this construct, a pack
// expansion, and it is modeled. Its refused twin is negative/subset/x081_pack_expansion.cpp.

verified unsigned sum(unsigned a, unsigned b)
    expects (a <= 1000u && b <= 1000u)
    ensures (result == a + b)
{
    return a + b;
}

template <typename... Values>
verified unsigned probe(Values... values)
    expects (((values <= 1000u) && ...))
    ensures (result == (values + ...))
{
    return sum(values...);
}

int main() {
    return probe(1u, 2u) == 3u ? 0 : 1;
}
