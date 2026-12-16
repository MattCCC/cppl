// SPEC: CLASS-019, CONTRACTCOMP-001, CONTRACTCOMP-002, EDGECASE-038
// A function an initializer's argument calls owes its precondition there and
// states no more than its contract: 3 is not below 3, and `next` returns 4
// here, not 5.
constexpr unsigned kOrigin = 3u;

verified unsigned next(unsigned value)
    expects (value < 4u)
    ensures (result == value + 1u)
{
    return value + 1u;
}

struct Claimed {
    unsigned offset;

    verified explicit Claimed(bool, unsigned from = next(kOrigin))
        ensures (offset == from) : offset(from) {}

    verified Claimed()
        ensures (offset == 5u) : Claimed(true) {}
};

struct Owed {
    unsigned offset;

    verified explicit Owed(bool, unsigned from = next(kOrigin + 1u))
        ensures (offset == from) : offset(from) {}

    verified Owed()
        ensures (true) : Owed(true) {}
};

struct Derived : Claimed {
    verified explicit Derived(unsigned by)
        ensures (true) : Claimed(true, next(by)) {}
};

int main() {
    return 0;
}
