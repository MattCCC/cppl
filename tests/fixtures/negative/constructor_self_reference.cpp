// SPEC: CONTRACT-011, DEFINEDBEHAVIOR-010
// C++ puts a local in scope inside its own initializer, so a construction's
// arguments may name the object they construct. They are evaluated before its
// lifetime begins: none of its members holds a value, and a member function
// called on it is undefined, whichever spelling the construction has and even
// when the class has no member to read.
struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value)
        : reading(value)
    {
    }

    verified unsigned read() const
        ensures (result == reading)
    {
        return reading;
    }
};

struct Empty {
    verified explicit Empty(unsigned value)
        expects (value <= 100u)
        ensures (true)
    {
    }

    verified unsigned one() const
        ensures (result == 1u)
    {
        return 1u;
    }
};

verified unsigned parenthesized(unsigned x)
    ensures (result == 1u)
{
    Meter meter(meter.reading);
    if (meter.reading < 5u) {
        return 1u;
    }
    if (meter.reading >= 5u) {
        return 1u;
    }
    return 2u + x * 0u;
}

verified unsigned member_call(unsigned x)
    ensures (result == x)
{
    Meter meter(meter.read() * 0u + x);
    return meter.reading;
}

verified unsigned braced(unsigned x)
    ensures (result == x)
{
    Meter meter{meter.reading * 0u + x};
    return meter.reading;
}

verified unsigned copy_initialized(unsigned x)
    ensures (result == x)
{
    Meter meter = Meter(meter.reading * 0u + x);
    return meter.reading;
}

verified unsigned memberless(unsigned x)
    expects (x <= 10u)
    ensures (result == x)
{
    Empty empty(empty.one() * 0u + x);
    return x;
}

int main() {
    return static_cast<int>(parenthesized(0u) + member_call(0u) + braced(0u) + copy_initialized(0u) +
                            memberless(0u));
}
