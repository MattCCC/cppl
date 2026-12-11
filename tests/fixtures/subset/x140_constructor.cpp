// SPEC: CONSTRUCT-140, COVERAGE-055, EDGECASE-036
// RFC 0022, the V1 verified subset: a verified body may use this construct, constructor,
// and it is modeled. Its refused twin is negative/subset/x140_constructor.cpp.

struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        expects (value < 1000u)
        ensures (reading == value + 1u)
        : reading(value + 1u)
    {
    }
};

int main() {
    const Meter meter(2u);
    return meter.reading == 3u ? 0 : 1;
}
