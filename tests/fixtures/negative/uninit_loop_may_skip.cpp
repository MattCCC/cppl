// The invariant states the local only after an iteration, and without
// `n >= 1` the loop may run none.

verified unsigned last_index(unsigned n)
    expects (n <= 10u)
    ensures (result < 10u)
{
    unsigned last;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && (i > 0u ==> last < i))
        decreases (n - i)
    {
        last = i;
    }
    return last;
}

int main() {
    return static_cast<int>(last_index(3u)) - 2;
}
