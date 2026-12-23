// SPEC: SPECEXPR-009
// Refused: each postcondition would be the right operand alone, and the left
// one, which the text shows as well, is false or undefined.

struct Flag {
    bool set;
    constexpr operator bool() const { return set; }
};

verified int plain(int x)
    ensures (result != x, result == x)
{
    return x;
}

verified int enclosed(int x)
    ensures ((result != x, result == x))
{
    return x;
}

verified int summed(int x)
    ensures ((x + 1, result == x))
{
    return x;
}

verified unsigned divided(unsigned x)
    ensures (((0u, 1u / x), result == x))
{
    return x;
}

// The value is converted to a truth value, once by C++ and once by the class.
verified int counted(int x)
    expects (x != 0)
    ensures (((x == 0, result)))
{
    return x;
}

verified int flagged(int x)
    ensures ((x == 0, Flag{true}))
{
    return x;
}

int main() {
    return plain(3) + enclosed(4) + summed(5) + counted(6) + flagged(7) == 25 && divided(0u) == 0u ? 0 : 1;
}
