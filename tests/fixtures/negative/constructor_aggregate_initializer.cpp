// SPEC: CONTRACT-011, CLASS-015
// A mem-initializer of a member of class type initializes it whole, which is
// not modeled; its own members are initialized in the body instead.
struct Pair {
    unsigned first;
    unsigned second;
};

struct Meter {
    Pair pair;

    verified explicit Meter(unsigned value)
        ensures (pair.first == value)
        : pair{value, value}
    {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.pair.first) - 1;
}
