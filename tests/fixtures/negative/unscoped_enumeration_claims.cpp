// SPEC: ARITH-008, DECLCOVER-007
// What an enumeration's values cannot let through: an integer cast to an
// unscoped enumeration without a fixed underlying type owes that its value is
// one of the enumeration's, above and below; a value of one is any of them,
// including those no enumerator names; and a fixed underlying type reduces,
// and a signed one owes that the value fits.
// The accepted counterpart is `fixtures/unscoped_enumerations.cpp`, driven by
// `e2e/unscoped_enumerations.sh`.

enum Phase { idle, busy, done };
enum Balance { owed = -1, even = 0, ahead = 1 };
enum Byte : unsigned char { empty = 0, full = 255 };
enum Small : signed char { low = -1, high = 1 };

verified Phase past_the_values(int code)
    expects (code >= 0 && code <= 4)
    ensures (static_cast<int>(result) == code)
{
    return static_cast<Phase>(code);
}

verified Balance below_the_values(int difference)
    expects (difference >= -3 && difference <= 1)
    ensures (static_cast<int>(result) == difference)
{
    return static_cast<Balance>(difference);
}

verified int named_only(Phase phase)
    ensures (result <= 2)
{
    return phase;
}

verified bool never_idle(Phase phase)
    ensures (result)
{
    return phase;
}

verified Byte kept(int raw)
    expects (raw == 300)
    ensures (static_cast<int>(result) == 300)
{
    return static_cast<Byte>(raw);
}

verified Small small(int raw)
    expects (raw >= 0 && raw <= 200)
    ensures (static_cast<int>(result) == raw)
{
    return static_cast<Small>(raw);
}

int main() {
    return 0;
}
