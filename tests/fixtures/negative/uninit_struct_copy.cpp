// Copying a struct reads each of its members, one of which nothing assigned.

struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned copied(unsigned y)
    ensures (result == y)
{
    Pair p;
    p.a = y;
    Pair q = p;
    return q.a;
}

int main() {
    return static_cast<int>(copied(1u));
}
