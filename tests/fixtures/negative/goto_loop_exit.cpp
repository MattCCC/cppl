// SPEC: COVERAGE-040, VERIFIED-022
// Refused: a `goto` out of a loop leaves it with the values current where it
// stands, not those the loop's normal exit gives: here `i` may be below `n`.
// The accepted counterpart is fixtures/goto.cpp.

verified unsigned leaves_early(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 3u) {
            goto out;
        }
        ++i;
    }
out:
    return i;
}

int main() {
    return 0;
}
