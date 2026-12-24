// SPEC: DECLCOVER-021, DEFINEDBEHAVIOR-011
// More the optimizer believes and nothing proves: that a function throws
// nothing, and that a pointer is aligned better than its type is.

__attribute__((nothrow)) verified unsigned false_throws_as_nothrow(unsigned x)
    ensures (result == 1u)
{
    if (x == 0u) {
        throw 1;
    }
    return 1u;
}

verified unsigned false_aligned_value(unsigned* p __attribute__((align_value(64))))
    expects (readable(p))
    ensures (true)
{
    return *p;
}

typedef unsigned Aligned __attribute__((aligned(64)));

verified unsigned false_aligned_pointee(const Aligned* p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}
