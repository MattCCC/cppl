// SPEC: EXPR-022, CLASS-027, CLASS-029, CLASS-036
struct Record {
    unsigned value;
    mutable unsigned reads;

    verified void reset(unsigned& target) const
        ensures (target == 0u)
    {
        ++reads;
        target = 0u;
    }

    verified Record operator-(const Record& other) const
        expects (value >= other.value)
        ensures (result.value == value - other.value)
    {
        return Record{value - other.value, 0u};
    }

    verified Record counted() const
        ensures (result.value == value)
    {
        ++reads;
        return Record{value, reads};
    }
};

verified unsigned changed_through_argument()
    ensures (result == 5u)
{
    Record a{5u, 0u};
    a.reset(a.value);
    return a.value;
}

verified unsigned changed_mutable()
    ensures (result == 0u)
{
    Record a{5u, 0u};
    unsigned other = 1u;
    a.reset(other);
    return a.reads;
}

verified unsigned missing_premise()
    ensures (result == result)
{
    Record a{1u, 0u};
    Record b{2u, 0u};
    return (a - b).value;
}

verified unsigned changed_by_projection()
    ensures (result == 5u)
{
    Record a{5u, 0u};
    const unsigned value = a.counted().value;
    return value + a.reads;
}
