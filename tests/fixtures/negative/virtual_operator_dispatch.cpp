// SPEC: CLASS-006, CLASS-016 to CLASS-018, EXCEPTCONCUR-002, TERMINATION-007, TUBOUND-001
// TRUST.md TCB-DISPATCH-001, TCB-UNSAFE-004
// A virtual operator called as an operator, `b(x)` or `b[i]`, runs the override
// the object's dynamic type selects, as `b.operator()(x)` does. Every call here
// stands twice, first as an operator and then by its name, and both are refused
// for the same reason. Taken for a call of the function it resolves to, the first
// was proven from a contract the override that ran did not keep.
namespace {

// An override that states no contract.
struct Gauge {
    virtual ~Gauge() = default;

    virtual verified unsigned operator()(unsigned value) const
        ensures (result <= 5u) = 0;
};

struct Unverified final : Gauge {
    unsigned operator()(unsigned) const override {
        return 50u;
    }
};

verified unsigned doubled(unsigned value)
    expects (value <= 5u)
    ensures (result == value * 2u)
{
    return value * 2u;
}

// The call is an argument of another.
verified unsigned passed(const Gauge& gauge)
    ensures (result <= 10u)
{
    return doubled(gauge(1u));
}

verified unsigned passed_by_name(const Gauge& gauge)
    ensures (result <= 10u)
{
    return doubled(gauge.operator()(1u));
}

// A clause supposes what the call gives.
verified unsigned supposed(const Gauge& gauge)
    expects (gauge(1u) <= 5u)
    ensures (result == 0u)
{
    return 0u;
}

verified unsigned supposed_by_name(const Gauge& gauge)
    expects (gauge.operator()(1u) <= 5u)
    ensures (result == 0u)
{
    return 0u;
}

// An override whose unsafe code writes the object it runs on.
struct Counter {
    unsigned count = 0u;

    virtual ~Counter() = default;

    virtual verified unsigned operator()(unsigned value) const
        ensures (result <= 5u)
    {
        return 1u;
    }
};

struct Counting final : Counter {
    verified unsigned operator()(unsigned value) const override
        ensures (result <= 5u)
    {
        unsafe {
            const_cast<Counting*>(this)->count = 50u;
        }
        return 1u;
    }
};

verified unsigned kept(const Counter& counter)
    expects (counter.count == 0u)
    ensures (result == 0u)
{
    counter(1u);
    return counter.count;
}

verified unsigned kept_by_name(const Counter& counter)
    expects (counter.count == 0u)
    ensures (result == 0u)
{
    counter.operator()(1u);
    return counter.count;
}

// The call in an unsafe block: nothing is known of the object after it.
verified unsigned kept_past_block(const Counter& counter)
    expects (counter.count == 0u)
    ensures (result == 0u)
{
    unsafe {
        counter(1u);
    }
    return counter.count;
}

verified unsigned kept_past_block_by_name(const Counter& counter)
    expects (counter.count == 0u)
    ensures (result == 0u)
{
    unsafe {
        counter.operator()(1u);
    }
    return counter.count;
}

// An override that throws, where no exception may leave.
struct Quiet {
    virtual ~Quiet() = default;

    virtual verified unsigned operator()(unsigned value) const
        ensures (result <= 5u)
    {
        return 1u;
    }
};

struct Throwing final : Quiet {
    verified unsigned operator()(unsigned value) const override
        ensures (result <= 5u)
    {
        if (value == 1u) {
            throw 1;
        }
        return 1u;
    }
};

verified unsigned silent(const Quiet& quiet) noexcept
    ensures (result <= 5u)
{
    return quiet(1u);
}

verified unsigned silent_by_name(const Quiet& quiet) noexcept
    ensures (result <= 5u)
{
    return quiet.operator()(1u);
}

// Overrides that call the operator again, on the object they were handed and on
// their own, and state no measure.
struct Node {
    virtual ~Node() = default;

    virtual verified unsigned operator()(const Node& other) const
        ensures (result <= 5u)
    {
        return 1u;
    }

    virtual verified unsigned operator[](unsigned index) const
        ensures (result <= 5u)
    {
        return 1u;
    }

    verified unsigned own(unsigned index) const
        ensures (result <= 5u)
    {
        return (*this)[index];
    }

    verified unsigned own_by_name(unsigned index) const
        ensures (result <= 5u)
    {
        return operator[](index);
    }
};

struct Pair final : Node {
    verified unsigned operator()(const Node& other) const override
        ensures (result <= 5u)
    {
        const unsigned size = other(other);
        return size / 2u;
    }

    verified unsigned operator[](unsigned index) const override
        ensures (result <= 5u)
    {
        const unsigned size = own(index);
        return size / 2u;
    }
};

struct Triple final : Node {
    verified unsigned operator()(const Node& other) const override
        ensures (result <= 5u)
    {
        const unsigned size = other.operator()(other);
        return size / 2u;
    }

    verified unsigned operator[](unsigned index) const override
        ensures (result <= 5u)
    {
        const unsigned size = own_by_name(index);
        return size / 2u;
    }
};

} // namespace

// Another unit may override in a class derived from one of external linkage,
// whether or not the function has a body here.
struct Open {
    virtual ~Open() = default;

    virtual verified unsigned operator()(unsigned value) const
        ensures (result <= 5u) = 0;

    virtual verified unsigned operator[](unsigned index) const
        ensures (result <= 3u)
    {
        return 1u;
    }
};

verified unsigned open(const Open& object)
    ensures (result <= 5u)
{
    return object(1u);
}

verified unsigned open_by_name(const Open& object)
    ensures (result <= 5u)
{
    return object.operator()(1u);
}

verified unsigned open_index(const Open& object)
    ensures (result <= 3u)
{
    return object[1u];
}

verified unsigned open_index_by_name(const Open& object)
    ensures (result <= 3u)
{
    return object.operator[](1u);
}

int main() {
    const Unverified unverified;
    const Counting counting;
    return passed(unverified) == 100u || kept(counting) == 50u ? 1 : 0;
}
