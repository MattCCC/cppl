// SPEC: CLASS-015
// A pointer member is not a place of the object this implementation tracks,
// so what a constructor gives it is not followed.
struct Meter {
    unsigned reading;
    unsigned* source;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(value), source(nullptr)
    {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
