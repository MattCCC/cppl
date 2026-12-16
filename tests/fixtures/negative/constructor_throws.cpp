// SPEC: CLASS-004, EXCEPT-001
// The postcondition describes a normal return, and a path the exception does not
// end returns with the value ten, where it is false.
#include <stdexcept>

struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value && value < 10u)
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
