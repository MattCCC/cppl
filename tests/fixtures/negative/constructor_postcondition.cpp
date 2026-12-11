// SPEC: CONTRACT-011, CLASS-004
// A constructor's postcondition describes the object it constructs, and its
// mem-initializers do not establish this one.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value + 1u)
        : reading(value)
    {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
