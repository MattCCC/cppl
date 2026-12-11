// An invariant that reads the local where nothing has assigned it does not
// hold on entry: reading it there is undefined.

verified unsigned last_index(unsigned n)
    expects (n >= 1u && n <= 10u)
    ensures (result < 10u)
{
    unsigned last;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && last < 10u)
        decreases (n - i)
    {
        last = i;
    }
    return last;
}

int main() {
    return static_cast<int>(last_index(3u)) - 2;
}
