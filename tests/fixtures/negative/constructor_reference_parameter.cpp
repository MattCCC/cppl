// SPEC: CLASS-015
// A verified constructor takes integer and boolean parameters by value only.
struct Meter {
    unsigned reading;

    verified explicit Meter(const unsigned& value)
        ensures (reading == value)
        : reading(value)
    {
    }
};

int main() {
    const unsigned value = 1u;
    const Meter meter(value);
    return static_cast<int>(meter.reading) - 1;
}
