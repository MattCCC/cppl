// SPEC: CONTRACT-011, DEFINEDBEHAVIOR-010
// A member the body writes is one the construction initializes, so every path
// by which the constructor returns owes it assigned.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        expects (value < 100u)
    {
        if (value > 3u) {
            reading = value;
        }
    }
};

int main() {
    const Meter meter(5u);
    return static_cast<int>(meter.reading) - 5;
}
