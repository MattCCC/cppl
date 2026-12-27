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

verified unsigned reversed() ensures (result == 3u) {
    Total t;
    t.add(3u).scale(4u);
    return t.value;
}

verified unsigned stale() ensures (result == 0u) {
    Total t;
    return (++t).value;
}

verified unsigned missing_first() ensures (true) {
    Total t;
    t.add(100u).scale(2u);
    return t.value;
}

verified unsigned missing_next() ensures (true) {
    Total t;
    t.add(50u).scale(2u);
    return t.value;
}

int main() { return 0; }
