// SPEC: CLASS-006, CLASS-015
// During construction the object's dynamic type is the constructor's own
// class. Where that is abstract, a virtual call on the object reaches a pure
// virtual function, which is undefined.
struct Meter {
    unsigned reading;

    virtual verified unsigned scale() const
        ensures (result == 1u) = 0;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(value)
    {
        reading = value * scale();
    }
};

int main() {
    return 0;
}
