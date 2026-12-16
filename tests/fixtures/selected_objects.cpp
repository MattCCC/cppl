// SPEC: CONSTRUCT-049, VERIFIED-020, STORAGE-007
// TRUST.md TCB-AGGREGATE-001
// A value of a class a condition selects. C++ evaluates one arm, whatever it
// is: an object, a braced list, a construction, a call or another selection.
// What an arm owes is owed only on the routes that evaluate it.

struct Span {
    unsigned low;
    unsigned high;
};

struct Mark {
    unsigned at;
    Span span;
};

struct Meter {
    unsigned value;

    verified explicit Meter(unsigned start)
        expects (start < 100u)
        ensures (value == start + 1u)
        : value(start + 1u)
    {
    }
};

verified Span made(unsigned low)
    expects (low < 1000u)
    ensures (result.low == low && result.high == low + 1u)
{
    return Span{low, low + 1u};
}

// The call owes its precondition only where it is evaluated.
verified Span returned(unsigned x)
    ensures (result.low == (x < 10u ? x : 0u))
{
    return x < 10u ? made(x) : Span{0u, x};
}

verified unsigned declared(const Span& given, bool whole)
    ensures (result == (whole ? given.high : 3u))
{
    const Span chosen = whole ? given : Span{2u, 3u};
    return chosen.high;
}

verified unsigned assigned(Span given, unsigned x)
    ensures (result == (x == 0u ? given.low : (x < 5u ? x : 7u)))
{
    Span chosen{1u, 1u};
    chosen = x == 0u ? given : x < 5u ? made(x) : Span{7u, 8u};
    return chosen.low;
}

verified unsigned nested(const Mark& given, bool same)
    ensures (result == (same ? given.span.low : 5u))
{
    const Mark mark = same ? given : Mark{1u, Span{5u, 6u}};
    return mark.span.low;
}

verified unsigned constructed(unsigned x)
    ensures (result == (x < 100u ? x + 1u : 1u))
{
    const Meter meter = x < 100u ? Meter(x) : Meter(0u);
    return meter.value;
}

// The arm copied is the object's value where the statement stands, and a write
// of the copy leaves the object as it was.
verified unsigned copied(bool first)
    ensures (result == (first ? 1u : 4u))
{
    Span left{1u, 2u};
    const Span right{4u, 5u};
    Span chosen = first ? left : right;
    const unsigned held = chosen.low;
    chosen.low = 9u;
    return first ? left.low : held;
}

int main() {
    const Span given{11u, 12u};
    const bool calls = returned(4u).low == 4u && returned(50u).high == 50u && declared(given, true) == 12u &&
                       declared(given, false) == 3u && assigned(given, 0u) == 11u && assigned(given, 2u) == 2u &&
                       assigned(given, 6u) == 7u;
    const bool objects = nested(Mark{1u, given}, true) == 11u && nested(Mark{1u, given}, false) == 5u &&
                         constructed(9u) == 10u && constructed(200u) == 1u && copied(true) == 1u && copied(false) == 4u;
    return calls && objects ? 0 : 1;
}
