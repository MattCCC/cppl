// A throwing path leaves the loop, but every path that continues it still owes
// the invariant (SPEC.md 33). Accepted twin: fixtures/exceptions.cpp.

verified unsigned counted(unsigned n)
    expects (n <= 10u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 7u)
            throw 1;
        i = i + 2u;
    }
    return i;
}

int main() {
    return 0;
}
