// SPEC: EXPR-022, CONSTRUCT-058, CONTRACTCOMP-012
struct Meter {
    unsigned value = 0u;

    verified Meter operator++(int n)
        expects (n == 0)
        ensures (result.value == old(value) && value == old(value) + 1u)
    {
        const Meter before = *this;
        ++value;
        return before;
    }

    verified unsigned operator++()
        ensures (result == old(value) + 1u && value == result)
    {
        ++value;
        return value;
    }

    verified unsigned operator--(int n)
        expects (n == 0)
        ensures (result == old(value) && value == old(value) - 1u)
    {
        const unsigned before = value;
        --value;
        return before;
    }
};

verified unsigned earlier()
    ensures (result == 0u)
{
    Meter m;
    return m++.value;
}

verified unsigned later()
    ensures (result == 1u)
{
    Meter m;
    m++;
    return m.value;
}

verified unsigned previous()
    ensures (result == 8u)
{
    Meter m{8u};
    return m--;
}

verified unsigned prefix()
    ensures (result == 2u)
{
    Meter m;
    ++m;
    return ++m;
}

int main() {
    return earlier() == 0u && later() == 1u && previous() == 8u && prefix() == 2u ? 0 : 1;
}
