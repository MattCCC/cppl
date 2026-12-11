// SPEC: CONSTRUCT-141, COVERAGE-056, EDGECASE-036
// RFC 0022, the V1 verified subset: a verified body may use this construct, destructor,
// and it is modeled. Its refused twin is negative/subset/x141_destructor.cpp.

struct Meter {
    unsigned reading;

    verified ~Meter()
        expects (reading == 0u)
        ensures (old(reading) == 0u)
    {
    }
};

verified unsigned probe(unsigned value)
    expects (value < 1000u)
    ensures (result == value)
{
    Meter meter{value};
    meter.reading = 0u;
    return value;
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
