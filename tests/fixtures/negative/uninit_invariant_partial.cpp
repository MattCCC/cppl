// Only odd iterations assign, so after the first iteration the invariant
// claims a local nothing assigned.

verified unsigned last_odd(unsigned n)
    expects (n >= 1u && n <= 10u)
    ensures (result < 10u)
{
    unsigned last;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && (i > 0u ==> last < i))
        decreases (n - i)
    {
        if (i % 2u == 1u) {
            last = i;
        }
    }
    return last;
}

int main() {
    return static_cast<int>(last_odd(3u)) - 1;
}
