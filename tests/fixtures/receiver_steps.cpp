// SPEC: EXPR-022, CONTRACTCOMP-012, CONSTRUCT-058, VERIFIED-040
struct Total {
    unsigned tag = 42u;
    unsigned value = 0u;

    verified Total& add(unsigned amount)
        expects (amount < 100u)
        ensures (value == old(value) + amount)
    {
        value += amount;
        return *this;
    }

    verified Total& scale(unsigned factor)
        expects (value < 50u)
        ensures (value == old(value) * factor)
    {
        value *= factor;
        return *this;
    }

    verified Total& operator+=(unsigned amount)
        ensures (value == old(value) + amount)
    {
        value += amount;
        return *this;
    }

    verified Total& operator++()
        ensures (value == old(value) + 1u)
    {
        ++value;
        return *this;
    }
};

verified unsigned compound()
    ensures (result == 6u)
{
    Total t;
    t += 6u;
    return t.value;
}

verified unsigned after_steps()
    ensures (result == 15u)
{
    Total t;
    t.add(3u).scale(4u).add(3u);
    return t.value;
}

verified unsigned projected()
    ensures (result == 12u)
{
    Total t;
    return t.add(3u).scale(4u).value;
}

verified unsigned prefixed()
    ensures (result == 1u)
{
    Total t;
    return (++t).value;
}

int main() {
    return compound() == 6u && after_steps() == 15u && projected() == 12u && prefixed() == 1u ? 0 : 1;
}
