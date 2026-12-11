// SPEC: CONTRACT-011, CLASS-015
// Delegating construction is not modeled, so a constructor that delegates is
// refused rather than verified as though its target had not run.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(value)
    {
    }

    verified Meter()
        ensures (reading == 1u)
        : Meter(1u)
    {
    }
};

int main() {
    const Meter meter;
    return static_cast<int>(meter.reading) - 1;
}
