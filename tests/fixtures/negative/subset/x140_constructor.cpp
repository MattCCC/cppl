// SPEC: CONSTRUCT-140, COVERAGE-055, EDGECASE-036
// RFC 0022: the refused twin of subset/x140_constructor.cpp (constructor), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        expects (value < 1000u)
        ensures (reading == value)
        : reading(value + 1u)
    {
    }
};

int main() {
    const Meter meter(2u);
    return meter.reading == 3u ? 0 : 1;
}
