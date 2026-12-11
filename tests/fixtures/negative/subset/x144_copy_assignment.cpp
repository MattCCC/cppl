// SPEC: CONSTRUCT-144, DECLCOVER-018
// RFC 0022: the refused twin of subset/x144_copy_assignment.cpp (copy assignment), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned probe(Pair pair)
    ensures (result == pair.first)
{
    Pair copy{0u, 0u};
    copy = pair;
    return copy.second;
}

int main() {
    return probe(Pair{2u, 3u}) == 2u ? 0 : 1;
}
