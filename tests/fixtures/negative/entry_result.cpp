// SPEC: CONTRACT-009
// `result` is the value a normal return gives, which the entry state does not
// have, so `old(...)` reading it is refused (SPEC.md 11.4).
verified unsigned bump(unsigned& x)
    expects (x < 10u)
    ensures (result == old(result))
{
    x = x + 1u;
    return x;
}

int main() {
    unsigned value = 0u;
    return static_cast<int>(bump(value));
}
