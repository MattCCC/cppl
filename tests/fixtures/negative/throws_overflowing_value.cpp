// The thrown value is evaluated, so its addition owes that it fits (SPEC.md
// Annex K.1, EXCEPTCONCUR-001). Accepted twin: fixtures/exceptions.cpp.

verified int successor(int x)
    ensures (result <= 0)
{
    if (x > 0)
        throw x + 1;
    return x;
}

int main() {
    return 0;
}
