// SPEC: CLASS-004, EXCEPT-001
// A callee that may throw in a mem-initializer leaves what it returns normally
// known by its own postcondition only, which allows ten.
#include <stdexcept>

verified unsigned checked(unsigned value)
    ensures (result == value && result <= 10u)
{
    if (value > 10u) {
        throw std::invalid_argument("large");
    }
    return value;
}

struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value && reading < 10u)
        : reading(checked(value))
    {
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
