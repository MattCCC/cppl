// The twin of loop_counted.cpp's `nested`: the outer loop states a measure,
// the inner one none. Each loop needs evidence of its own, so the function is
// refused, naming the inner loop (SPEC.md MEM-060).
verified unsigned nested(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        unsigned j = 0u;
        while (j < i)
            invariant (j <= i)
        {
            j = j + 1u;
        }
        i = i + 1u;
    }
    return i;
}
