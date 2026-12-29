// SPEC: CONTRACTCOMP-012, EDGECASE-005, STORAGE-003
verified const unsigned& identity(const unsigned& value)
    ensures (result == value)
{
    return value;
}

verified static const unsigned& checked(const unsigned& source)
    expects (source < 10u)
    ensures (result == source)
{
    return (source);
}

verified unsigned observe(unsigned n)
    ensures (result == n)
{
    return identity(n);
}

verified unsigned follows()
    ensures (result == 12u)
{
    unsigned x = 5u;
    const unsigned& y = checked(x);
    x = 12u;
    return y;
}

verified unsigned copy()
    ensures (result == 5u)
{
    unsigned x = 5u;
    const unsigned saved = checked(x);
    x = 12u;
    return saved;
}

int main() {
    unsigned local = 6u;
    return &identity(local) == &local && &checked(local) == &local && observe(local) == local && follows() == 12u &&
                   copy() == 5u
               ? 0
               : 1;
}
