// SPEC: CONTRACT-005, CONTRACT-016, TUBOUND-003
verified unsigned adjust(unsigned& n)
    expects (n > 0u)
    invariant (n <= 9u)
    ensures (result == 2u);

verified unsigned mismatch(unsigned& n)
    expects (n == 9u)
    ensures (result == 2u)
{
    return adjust(n);
}
