// SPEC: WORD-001, WORD-007
// `old(...)` is an entry value only in a postcondition (SPEC.md 11.4): in a
// precondition the word is an ordinary C++ name, and nothing here declares one.
verified void bump(unsigned& x)
    expects (old(x) < 10u)
    ensures (x == old(x) + 1u)
{
    x = x + 1u;
}

int main() {
    unsigned value = 0u;
    bump(value);
    return static_cast<int>(value);
}
