// SPEC: CONSTRUCT-049, VERIFIED-020
// The twin of `selected_objects.cpp`: the call in an arm is evaluated where its
// precondition does not hold, and each claim reads the value of the arm the
// condition does not select.

struct Span {
    unsigned low;
    unsigned high;
};

verified Span made(unsigned low)
    expects (low < 1000u)
    ensures (result.low == low && result.high == low + 1u)
{
    return Span{low, low + 1u};
}

verified Span unmet(unsigned x)
    ensures (result.low == x || result.low == 0u)
{
    return x < 10u ? Span{0u, x} : made(x);
}

verified unsigned crossed(const Span& given, bool whole)
    ensures (result == given.high)
{
    const Span chosen = whole ? given : Span{2u, 3u};
    return chosen.high;
}

verified unsigned overwritten(Span given, unsigned x)
    ensures (result == 1u)
{
    Span chosen{1u, 1u};
    chosen = x == 0u ? chosen : made(x % 8u);
    return chosen.low;
}

int main() {
    return 0;
}
