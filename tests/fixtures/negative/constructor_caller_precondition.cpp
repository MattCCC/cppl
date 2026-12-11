// SPEC: CONTRACT-011
// A caller owes the constructor's precondition, as of any call.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        expects (value < 100u)
        ensures (reading == value)
        : reading(value)
    {
    }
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
