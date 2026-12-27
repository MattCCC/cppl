// SPEC: STORAGE-006, CONSTRUCT-121, DEFINEDBEHAVIOR-013
union Word { unsigned code; unsigned stamp; int count; };
verified unsigned stale(Word& w)
    ensures (result == 5u)
{
    w.code = 5u;
    w.stamp = 5u;
    return w.code;
}
verified unsigned before(Word& w)
    ensures (result == 5u)
{
    w.code = w.code;
    return 5u;
}
verified int wrong(Word& w)
    ensures (result == 3)
{
    w.count = 3;
    w.count = 4;
    return w.count;
}
verified unsigned shared(Word& x, Word& y)
    ensures (result == 5u)
{
    x.code = 5u;
    y.stamp = 3u;
    return x.code;
}
verified unsigned observed(Word& w, const unsigned& prior)
    ensures (result == 3u)
{
    w.code = 3u;
    return prior;
}
verified unsigned alias(Word& w)
    ensures (result == 3u)
{
    w.code = 3u;
    const unsigned& that = w.code;
    w.stamp = 3u;
    return that;
}
union Partial { unsigned x; unsigned y : 3; };
verified unsigned bits(Partial& w)
    ensures (result == 0u)
{
    w.x = 0u;
    return w.x;
}
int main() { return 0; }
