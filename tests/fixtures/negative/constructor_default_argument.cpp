// SPEC: CLASS-019, CONTRACTCOMP-002, EDGECASE-038
// The default argument a delegating initializer relies on is 3, not the 4 this
// one claims, and 3 is not below 3 where the target asks for it.
struct Claimed {
    unsigned factor;
    unsigned offset;

    verified explicit Claimed(unsigned by, unsigned from = 3u)
        ensures (factor == by && offset == from) : factor(by), offset(from) {}

    verified Claimed()
        ensures (offset == 4u) : Claimed(2u) {}
};

struct Owed {
    unsigned offset;

    verified explicit Owed(unsigned by, unsigned from = 3u)
        expects (from < by)
        ensures (offset == from) : offset(from) {}

    verified Owed()
        ensures (true) : Owed(3u) {}
};

struct Derived : Claimed {
    verified Derived()
        ensures (offset == 4u) : Claimed(2u) {}
};

int main() {
    return 0;
}
