// SPEC: CLASS-019
// A delegating constructor has what its target establishes and no more: the
// target leaves 1 in the member this one claims holds 2.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(value)
    {
    }

    verified Meter()
        ensures (reading == 2u)
        : Meter(1u)
    {
    }
};

int main() {
    const Meter meter;
    return static_cast<int>(meter.reading) - 1;
}
