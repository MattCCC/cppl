// SPEC: CONTRACT-011, CLASS-015
// A constructor a class inherits constructs its base and default-initializes
// the class's own members, and inherited construction is not modeled.
struct Base {
    verified explicit Base(unsigned value)
        expects (value < 10u)
    {
    }
};

struct Meter : Base {
    using Base::Base;
};

verified unsigned inherited(unsigned x)
    expects (x < 10u)
    ensures (result == x)
{
    const Meter meter(x);
    return x;
}

int main() {
    return static_cast<int>(inherited(1u)) - 1;
}
