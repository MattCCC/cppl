// SPEC: CONTRACT-011, CLASS-015
// A mem-initializer copying another member into a member of class type
// initializes it whole by a copy, which is not modeled; a braced list of its
// members initializes it member by member, which is.
struct Pair {
    unsigned first;
    unsigned second;
};

struct Meter {
    Pair spare;
    Pair pair;

    verified explicit Meter(unsigned value)
        ensures (pair.first == value)
        : spare{value, value}, pair(spare)
    {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.pair.first) - 1;
}
