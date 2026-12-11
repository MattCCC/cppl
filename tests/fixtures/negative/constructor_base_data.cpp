// SPEC: CLASS-008, CLASS-015
// A base with data members holds storage the receiver model does not follow,
// so a constructor of a class derived from one is refused.
struct Base {
    unsigned tag;
};

struct Meter : Base {
    unsigned reading;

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
