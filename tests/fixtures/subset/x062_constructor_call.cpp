// SPEC: CONSTRUCT-062, COVERAGE-006
// RFC 0022, the V1 verified subset: a verified body may use this construct, constructor call,
// and it is modeled. Its refused twin is negative/subset/x062_constructor_call.cpp.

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
    ensures (result == x)
{
    const Meter meter(x);
    return meter.reading;
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
