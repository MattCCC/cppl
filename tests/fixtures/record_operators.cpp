// SPEC: EXPR-022, CLASS-027, CLASS-036
struct Record {
    unsigned value;
    mutable unsigned reads;

    verified unsigned observe() const
        ensures (result == value)
    {
        ++reads;
        return value;
    }

    verified Record operator+(const Record& other) const
        expects (value < 10u && other.value < 10u)
        ensures (result.value == value + other.value)
    {
        return Record{value + other.value, 0u};
    }

    verified bool operator<(const Record& other) const
        ensures (result == (value > other.value))
    {
        return value > other.value;
    }

    verified Record counted() const
        ensures (reads == old(reads) + 1u && result.value == value)
    {
        ++reads;
        return Record{value, reads};
    }
};

verified unsigned observed()
    ensures (result == 7u)
{
    Record a{5u, 0u};
    Record b{2u, 0u};
    a.observe();
    return (a + b).value;
}

verified bool compared()
    ensures (result)
{
    Record a{5u, 0u};
    Record b{2u, 0u};
    return a < b;
}

verified unsigned doubled(Record a)
    expects (a.value < 10u)
    ensures (result == a.value + a.value)
{
    return (a + a).value;
}

verified unsigned once()
    ensures (result == 6u)
{
    Record a{5u, 0u};
    const unsigned value = a.counted().value;
    return value + a.reads;
}

int main() {
    return observed() == 7u && compared() && doubled(Record{3u, 0u}) == 6u && once() == 6u ? 0 : 1;
}
