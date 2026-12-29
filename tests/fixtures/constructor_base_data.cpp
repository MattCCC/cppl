// SPEC: CLASS-008, CLASS-015
// A member of the class hides a data member of its base. The constructor
// initializes the class's own field; the inherited one is separate storage,
// and a claim that reads it is refused (negative/hidden_members.cpp).
struct Base {
    unsigned reading;
};

struct Meter : Base {
    unsigned reading;
    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(value)
    {}
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
