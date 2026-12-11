// SPEC: ARITH-008, 20.1
// An unscoped enumeration without a fixed underlying type holds only the
// values of the smallest bit-field that holds its enumerators, here 0 to 3,
// and a cast of any other value is undefined, so the cast owes that its value
// is one of them; 4 is not.
enum Phase { idle, busy, done };

verified Phase phase_of(int code)
    expects (code >= 0 && code <= 4)
    ensures (static_cast<int>(result) == code)
{
    return static_cast<Phase>(code);
}
