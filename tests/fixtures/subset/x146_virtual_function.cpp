// SPEC: CONSTRUCT-146
// RFC 0022, the V1 verified subset: a verified body may use this construct, virtual function,
// and it is modeled. Its refused twin is negative/subset/x146_virtual_function.cpp.

namespace {

struct Meter {
    virtual ~Meter() = default;

    virtual verified unsigned clamped(unsigned value) const
        expects (value < 1000u)
        ensures (result <= value)
    {
        return value;
    }
};

struct Capped final : Meter {
    verified unsigned clamped(unsigned value) const override
        expects (value < 5000u)
        ensures (result <= value && result <= 10u)
    {
        return value < 10u ? value : 10u;
    }
};

verified unsigned probe(const Meter& meter, unsigned value)
    expects (value < 100u)
    ensures (result <= value)
{
    return meter.clamped(value);
}

} // namespace

int main() {
    const Meter meter;
    const Capped capped;
    return probe(meter, 50u) == 50u && probe(capped, 50u) == 10u ? 0 : 1;
}
