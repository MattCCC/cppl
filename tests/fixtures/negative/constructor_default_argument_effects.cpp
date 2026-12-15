// SPEC: CLASS-019, CONTRACTCOMP-002, EDGECASE-038
// A default argument is evaluated at each call: one that reads or changes a
// global, or calls a function, is not the pure value a delegation passes.
unsigned origin = 3u;
unsigned next();

struct Reads {
    unsigned offset;

    verified explicit Reads(int, unsigned from = origin)
        ensures (offset == from) : offset(from) {}

    verified Reads()
        ensures (offset == 3u) : Reads(1) {}
};

struct Counts {
    unsigned offset;

    verified explicit Counts(int, unsigned from = origin++)
        ensures (offset == from) : offset(from) {}

    verified Counts()
        ensures (true) : Counts(1) {}
};

struct Calls {
    unsigned offset;

    verified explicit Calls(int, unsigned from = next())
        ensures (offset == from) : offset(from) {}

    verified Calls()
        ensures (true) : Calls(1) {}
};

int main() {
    return 0;
}
