// SPEC: CLASS-004, EXCEPT-001
// A call that may end by an exception would let it escape the construction.
#include <stdexcept>

verified unsigned checked(unsigned value)
    ensures (result == value)
{
    if (value > 10u) {
        throw std::invalid_argument("large");
    }
    return value;
}

struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(checked(value))
    {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
