// SPEC: CLASS-004, EXCEPT-001
// An exception escaping a constructor ends construction before the object's
// lifetime begins, which is not modeled.
#include <stdexcept>

struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(value)
    {
        if (value > 10u) {
            throw std::invalid_argument("large");
        }
    }
};

int main() {
    const Meter meter(1u);
    return static_cast<int>(meter.reading) - 1;
}
