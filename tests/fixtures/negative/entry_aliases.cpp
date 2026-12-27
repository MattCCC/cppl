// SPEC: VERIFIED-030, VERIFIED-031, VERIFIED-039
// Equal values allow both one object and two distinct objects.
verified void assume_separate(unsigned& x, unsigned& y)
    expects (x == y)
    ensures (y == old(y))
{
    ++x;
}

verified void assume_identical(unsigned& x, unsigned& y)
    expects (x == y)
    ensures (y == x)
{
    ++x;
}

// Different entry values justify preservation of the untouched object.
// Equal values after the first write do not make a subsequent write shared.
verified void assume_joined(unsigned& x, unsigned& y)
    expects (x != y)
    ensures (x == y)
{
    x = y;
    ++y;
}

verified void assume_output_separate(unsigned& x, unsigned& y)
    ensures (y == old(y))
{
    x = 0u;
}
