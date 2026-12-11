// SPEC: DEFINEDBEHAVIOR-010, STORAGE-004
// An out-parameter has no entry value: passing a local the caller has not
// assigned to a callee whose postcondition reads `old(...)` of it is a read of
// that local, refused where the call passes it (SPEC.md 11.4, Annex F.4).
verified void bump(int& x)
    expects (x >= 0 && x < 10)
    ensures (x == old(x) + 1)
{
    x = x + 1;
}

verified int fills()
    ensures (result >= 1)
{
    int value;
    bump(value);
    return value;
}

int main() {
    return fills();
}
