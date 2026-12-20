// SPEC: FFI-001, FFI-003, FFI-008, CONTRACT-006, VERIFIED-013
// A JNI int carries its full signed range. An unchecked JS conversion
// supplies no evidence for the precondition of the arithmetic helper.
verified int unbounded_score(int value) noexcept
    ensures (result >= 0 && result <= 100)
{
    return value;
}

verified unsigned remaining(unsigned used) noexcept
    expects (used <= 100u)
    ensures (result == 100u - used && result <= 100u)
{
    return 100u - used;
}

verified unsigned unchecked_score(unsigned raw)
    ensures (result <= 100u)
{
    return remaining(raw);
}
