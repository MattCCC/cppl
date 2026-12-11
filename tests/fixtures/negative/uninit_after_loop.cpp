// A loop that may run no iteration leaves the local unassigned after it,
// and nothing the invariant states says otherwise.

verified unsigned last_index(unsigned n)
    expects (n <= 10u)
    ensures (result < 10u)
{
    unsigned last;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
        last = i;
    }
    return last;
}

int main() {
    return static_cast<int>(last_index(3u)) - 2;
}
