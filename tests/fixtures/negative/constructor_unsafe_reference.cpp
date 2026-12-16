// SPEC: CLASS-015, UNSAFE-003
// A constructor's unsafe code may write through its reference to const where
// the caller's object is not const itself, and a construction states no value
// for what it leaves there.
struct Meter {
    unsigned reading;

    verified explicit Meter(const unsigned& value)
        ensures (reading == 0u)
        : reading(0u)
    {
        unsafe {
            const_cast<unsigned&>(value) = 3u;
        }
    }
};

verified unsigned metered()
    ensures (result == 1u)
{
    unsigned value = 1u;
    const Meter meter(value);
    return value + meter.reading;
}

int main() {
    return static_cast<int>(metered()) - 1;
}
