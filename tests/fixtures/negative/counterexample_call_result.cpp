// SPEC: CEX-001
// `counted` promises a result at most `limit`, which is all its caller knows of
// it, so `below` may return `limit` itself. The twin claiming no more than
// that is at_most in fixtures/counterexample_names.cpp.

verified unsigned int counted(unsigned int limit)
    ensures (result <= limit)
{
    unsigned int i = 0u;
    while (i < limit)
        invariant (i <= limit)
        decreases (limit - i)
    {
        ++i;
    }
    return i;
}

verified unsigned int below(unsigned int limit)
    ensures (result < limit)
{
    return counted(limit);
}

int main() {
    return below(3u) == 3u ? 0 : 1;
}
