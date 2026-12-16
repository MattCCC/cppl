// SPEC: CLASS-006, CLASS-015
// In an abstract class any member function may make a virtual call, which
// during construction may reach a pure virtual function.
struct Meter {
    unsigned reading;

    virtual verified unsigned scale() const
        ensures (result == 1u) = 0;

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
    return 0;
}
