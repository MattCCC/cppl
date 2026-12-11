// SPEC: CLASS-015
// C++ runs a copy constructor wherever an object of its class is copied, and a
// copy is modeled only as the value it copies.
struct Meter {
    unsigned reading;

    explicit Meter(unsigned value) : reading(value) {}

    verified Meter(const Meter& other)
        ensures (reading == other.reading)
        : reading(other.reading)
    {
    }
};

int main() {
    const Meter meter(1u);
    const Meter copy(meter);
    return static_cast<int>(copy.reading) - 1;
}
