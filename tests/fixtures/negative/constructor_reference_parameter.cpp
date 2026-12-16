// SPEC: CLASS-015
// What a verified constructor does to storage of its caller's is not stated by
// any construction, so it takes no reference it could write through.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned& value)
        ensures (reading == 1u)
        : reading(1u)
    {
        value = 0u;
    }
};

int main() {
    unsigned value = 1u;
    const Meter meter(value);
    return static_cast<int>(meter.reading + value) - 1;
}
