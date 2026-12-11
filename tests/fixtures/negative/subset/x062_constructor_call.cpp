// SPEC: CONSTRUCT-062, COVERAGE-006
// RFC 0022: the refused twin of subset/x062_constructor_call.cpp (constructor call), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        expects (value < 1000u)
        ensures (reading == value)
        : reading(value)
    {
    }
};

verified unsigned probe(unsigned x)
    expects (x < 1000u)
    ensures (result == x + 1u)
{
    const Meter meter(x);
    return meter.reading;
}

int main() { return probe(2u) == 2u ? 0 : 1; }
