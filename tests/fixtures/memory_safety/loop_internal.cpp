// The twin of loop_counted.cpp with internal linkage. Clang forms the identity
// of a function of internal linkage from the file it reads, so the verified
// definition and the runtime one do not share an identity, nothing ties the
// proof of its loop's termination to the definition the program runs, and it
// is refused (SPEC.md MEM-060).
static verified unsigned hidden(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}

unsigned visible(unsigned n) {
    return hidden(n);
}
