// SPEC: CONTRACT-009, VERIFIED-031
// A variable of static storage has no entry value this implementation models
// across a call, so `old(...)` reading one is refused by name (SPEC.md 11.4,
// Annex F.4).
int counter = 0;

verified void bump(int& x)
    expects (x >= 0 && x < 10)
    ensures (x == old(x + counter) + 1)
{
    x = x + 1;
}

int main() {
    int value = 0;
    bump(value);
    return value;
}
