// SPEC: CONTRACT-011
// A constructor's precondition is evaluated before its object is initialized,
// so it reads only its parameters.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        expects (reading < value)
        ensures (reading == value)
        : reading(value)
    {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
