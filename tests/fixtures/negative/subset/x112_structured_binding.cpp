// SPEC: CONSTRUCT-112, COVERAGE-009
// RFC 0022: the refused twin of subset/x112_structured_binding.cpp
// (structured binding), the same program with one thing changed, so the
// construct is shown modeled rather than passed over: the names bind a copy,
// so the write never reaches 'pair'.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned probe(Pair pair)
    ensures (result == 7u)
{
    auto [first, second] = pair;
    first = 7u;
    return pair.first;
}

int main() {
    return probe(Pair{2u, 3u}) == 7u ? 0 : 1;
}
