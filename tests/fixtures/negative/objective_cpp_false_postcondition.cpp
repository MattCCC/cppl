// A clamp whose postcondition claims one past what its body establishes: the
// result equals `maximum` when the value is past it. Refused in a C++ unit,
// and, copied to an Objective-C++ unit, refused there with the same
// diagnostics (RFC 0032 CLI-009).

verified int clamp(int value, int maximum)
    expects (maximum >= 0)
    ensures (result >= 0 && result < maximum)
{
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}
