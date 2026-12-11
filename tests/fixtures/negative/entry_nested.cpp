// SPEC: CONTRACT-009
// An entry value is read in the entry state already, so `old(...)` inside one
// is refused (SPEC.md 11.4).
verified void bump(unsigned& x)
    expects (x < 10u)
    ensures (x == old(old(x)) + 1u)
{
    x = x + 1u;
}

int main() {
    unsigned value = 0u;
    bump(value);
    return static_cast<int>(value);
}
