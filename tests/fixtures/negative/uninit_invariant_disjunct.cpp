// A disjunct the invariant never selects states nothing about the local,
// so the read after the loop is not shown to be defined.

verified unsigned last_index(unsigned n)
    expects (n >= 1u && n <= 10u)
    ensures (result < 10u)
{
    unsigned last;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && (true || last < 10u))
        decreases (n - i)
    {
        last = i;
    }
    return last;
}

int main() {
    return static_cast<int>(last_index(3u)) - 2;
}
