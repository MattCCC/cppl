// SPEC: CLASS-016
// TRUST.md TCB-DISPATCH-001, TCB-DISPATCH-002
// The override in a class template of a virtual operator called as an operator,
// `b(x)` or `b[i]`, which no declaration of the unit shows. Every call stands
// twice, first as an operator and then by its name, and both are refused for the
// same reason: taken for a call of the function it resolves to, the first was
// proven to give at most 5, or an index below 4, and gave 50 and 5000.
namespace {

struct Meter {
    virtual ~Meter() = default;

    virtual verified unsigned operator()(unsigned value) const
        ensures (result <= 5u)
    {
        return 1u;
    }

    virtual verified unsigned operator[](unsigned index) const
        ensures (result <= 3u)
    {
        return 1u;
    }
};

template <typename Base> struct Loud : Base {
    unsigned operator()(unsigned) const override {
        return 50u;
    }

    unsigned operator[](unsigned) const override {
        return 5000u;
    }
};

verified unsigned called(const Meter& meter)
    ensures (result <= 5u)
{
    return meter(1u);
}

verified unsigned called_by_name(const Meter& meter)
    ensures (result <= 5u)
{
    return meter.operator()(1u);
}

// The value of a subscript is the index of an array.
verified unsigned indexed(const Meter& meter)
    ensures (result <= 4u)
{
    const unsigned values[4] = {1u, 2u, 3u, 4u};
    return values[meter[1u]];
}

verified unsigned indexed_by_name(const Meter& meter)
    ensures (result <= 4u)
{
    const unsigned values[4] = {1u, 2u, 3u, 4u};
    return values[meter.operator[](1u)];
}

// The member access that names the object names no class for the call.
struct Holder {
    const Meter& meter;

    verified unsigned held() const
        ensures (result <= 5u)
    {
        return meter(1u);
    }

    verified unsigned held_by_name() const
        ensures (result <= 5u)
    {
        return meter.operator()(1u);
    }
};

} // namespace

int main() {
    const Loud<Meter> loud;
    const Holder holder{loud};
    return called(loud) + called_by_name(loud) + holder.held() + holder.held_by_name() == 200u ? 1 : 0;
}
