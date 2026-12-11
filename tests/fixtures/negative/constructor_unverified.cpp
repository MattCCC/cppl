// SPEC: CONTRACT-011, VERIFIED-001
// A verified body relies on the contract of a constructor it calls, and one
// that is not verified states none.
struct Meter {
    unsigned reading;

    explicit Meter(unsigned value) : reading(value) {}
};

verified unsigned measured(unsigned x)
    ensures (result == x)
{
    const Meter meter(x);
    return meter.reading;
}

int main() {
    return static_cast<int>(measured(1u)) - 1;
}
