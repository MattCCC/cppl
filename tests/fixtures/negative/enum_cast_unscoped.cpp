// SPEC: ARITH-008, 20.1
// An unscoped enumeration without a fixed underlying type holds only the
// values of the smallest bit-field that holds its enumerators, here 0 to 3,
// and a cast of any other value is undefined. Whether its underlying type is
// fixed is what libclang does not say, so the cast is refused, never given the
// values of the whole underlying type.
enum Phase { idle, busy, done };

verified Phase phase_of(int code)
    expects (code == 1)
    ensures (result == busy)
{
    return static_cast<Phase>(code);
}
