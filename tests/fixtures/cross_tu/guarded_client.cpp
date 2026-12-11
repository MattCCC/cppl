// SPEC: TUBOUND-004, PURE-008
// A consumer of `guarded.cpp` that declares its contracts itself rather than
// including `guarded.hpp`: the same verified pure functions, by content and by
// contract, down to the one `wrapped` applies. Both match the records. The
// refused twins change one thing each: `negative/xtu_guard_differs.cpp` the
// precondition of the function `tripled`'s postcondition applies,
// `negative/xtu_nested_guard_differs.cpp` that of the one `wrapped` applies.

inline verified pure unsigned scaled(unsigned x)
    expects (x < 1000u)
    ensures (result == 3u * x)
{
    return 3u * x;
}

inline verified pure unsigned wrapped(unsigned x)
    ensures (result == 3u * (x & 63u))
{
    return scaled(x & 63u);
}

verified unsigned tripled(unsigned x)
    expects (x < 100u)
    ensures (result == scaled(x));

verified unsigned relayed(unsigned x)
    ensures (result == wrapped(x));

verified unsigned uses_tripled(unsigned x)
    expects (x < 50u)
    ensures (result == 3u * x)
{
    return tripled(x);
}

verified unsigned uses_relayed(unsigned x)
    ensures (result == 3u * (x & 63u))
{
    return relayed(x);
}
