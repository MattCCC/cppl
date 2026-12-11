// SPEC: CLASS-006, CLASS-015
// In a polymorphic class any member function may make a virtual call, which
// during construction runs the constructor's own class's override.
struct Meter final {
    unsigned reading;

    virtual verified unsigned scale() const
        ensures (result == 1u)
    {
        return 1u;
    }

    verified unsigned doubled() const
        ensures (result == reading + reading)
    {
        return reading + reading;
    }

    verified explicit Meter(unsigned value)
        expects (value < 100u)
        ensures (reading == value + value)
        : reading(value)
    {
        reading = doubled();
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 2;
}
