// SPEC: CONTRACT-011, CLASS-015
// A base's constructor runs before the class's own, and one that states no
// contract of its own is not modeled.
struct Base {
    Base() {}
};

struct Meter : Base {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : Base(), reading(value)
    {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
