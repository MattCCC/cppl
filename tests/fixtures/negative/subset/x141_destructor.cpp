// SPEC: CONSTRUCT-141, COVERAGE-056, EDGECASE-036
// RFC 0022: the refused twin of subset/x141_destructor.cpp (destructor), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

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
    meter.reading = 1u;
    return value;
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
