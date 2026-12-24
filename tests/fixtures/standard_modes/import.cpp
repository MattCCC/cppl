// SPEC: TUBOUND-005. A same-mode consumer must use the recorded contract.
verified unsigned preserve(unsigned value)
    ensures (result == value);
verified unsigned consume(unsigned value)
    ensures (result == value)
{
    return preserve(value);
}
