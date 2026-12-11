// Assigning one member of a default-initialized struct leaves the other
// indeterminate.

struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned other(unsigned y)
    ensures (result == y)
{
    Pair p;
    p.a = y;
    return p.b;
}

int main() {
    return static_cast<int>(other(1u));
}
