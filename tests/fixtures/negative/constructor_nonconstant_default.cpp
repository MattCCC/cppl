// SPEC: CONTRACT-011, CLASS-015
// A default member initializer runs where no mem-initializer names its member,
// and one that is not a constant is not modeled.
unsigned seed() {
    return 3u;
}

struct Meter {
    unsigned reading = seed();

    verified explicit Meter(unsigned value)
        ensures (reading == value)
    {
        reading = value;
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
