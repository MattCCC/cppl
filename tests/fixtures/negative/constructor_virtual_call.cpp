// SPEC: CLASS-006, CLASS-015
// During construction the object's dynamic type is the constructor's own
// class, so a virtual call on it does not run what dispatch on the finished
// object would.
struct Meter final {
    unsigned reading;

    virtual verified unsigned scale() const
        ensures (result == 1u)
    {
        return 1u;
    }

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(value)
    {
        reading = value * scale();
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
