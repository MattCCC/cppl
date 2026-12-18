// SPEC: CONTRACT-016, TUBOUND-003
verified unsigned adjust(unsigned& value)
    expects (value > 0u)
    invariant (value <= 8u)
    ensures (result == 2u)
{
    value = 2u;
    return value;
}
