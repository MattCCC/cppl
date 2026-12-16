// SPEC: GHOST-001
// The members the braced list leaves out take their default member
// initializers, one of which counts the tickets drawn.
unsigned drawn = 0u;

unsigned draw() {
    return ++drawn;
}

struct Ticket {
    unsigned number = draw();
};

struct Tally {
    unsigned count = ++drawn;
};

verified unsigned draws(unsigned x)
    ensures (result == x)
{
    ghost Ticket ticket{};
    return x;
}

verified unsigned counts(unsigned x)
    ensures (result == x)
{
    ghost Tally tally;
    return x;
}

int main() {
    return static_cast<int>(draws(2u) + counts(1u));
}
