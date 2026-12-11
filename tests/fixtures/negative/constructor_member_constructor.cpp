// SPEC: CONTRACT-011, CLASS-015
// A member whose class provides a constructor runs it when the object is
// constructed, and that constructor is not modeled there.
struct Inner {
    unsigned value;

    Inner() : value(0u) {}
};

struct Meter {
    unsigned reading;
    Inner inner;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(value)
    {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
