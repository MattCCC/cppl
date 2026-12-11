// SPEC: CONSTRUCT-112, COVERAGE-009
// RFC 0022, the V1 verified subset: a verified body may use this construct,
// structured binding, and it is modeled. Its refused twin is
// negative/subset/x112_structured_binding.cpp.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned probe(Pair pair)
    ensures (result == 7u)
{
    auto& [first, second] = pair;
    first = 7u;
    return pair.first;
}

int main() {
    return probe(Pair{2u, 3u}) == 7u ? 0 : 1;
}
