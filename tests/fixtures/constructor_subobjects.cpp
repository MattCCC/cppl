// SPEC: CLASS-004, CLASS-019, DEFINEDBEHAVIOR-010
struct Gate {
    verified explicit Gate(unsigned n)
        expects (n <= 8u)
        ensures (true)
    {}
};

struct Cell {
    unsigned level;
    unsigned extra;

    verified explicit Cell(unsigned n, unsigned k = 3u)
        expects (n > 0u)
        ensures (level == n && extra == k) : level(n),
          extra(k) {}
};

struct Pair : Gate {
    Cell first;
    Cell second;
    unsigned saved;

    verified explicit Pair(unsigned x)
        expects (x > 0u && x <= 8u)
        ensures (first.level == x && first.extra == 3u && second.level == 8u && second.extra == x && saved == x) : Gate(x),
          first(x),
          second(8u, x),
          saved(first.level) {}

    verified Pair()
        ensures (saved == 8u) : Pair(8u) {}
};

verified unsigned level(unsigned n)
    expects (n > 0u && n <= 8u)
    ensures (result == n)
{
    Pair p(n);
    return p.second.extra;
}

int main() {
    Pair p;
    return p.saved == 8u && level(1u) == 1u && level(8u) == 8u ? 0 : 1;
}
