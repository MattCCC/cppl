// SPEC: CEX-001
// The loop ends with `i == limit`, so the result is not below `limit`. The twin
// claiming `result <= limit` is counted in fixtures/counterexample_names.cpp.

verified unsigned int counted(unsigned int limit)
    ensures (result < limit)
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

int main() {
    return counted(3u) == 3u ? 0 : 1;
}
