// SPEC: DECLCOVER-021, DEFINEDBEHAVIOR-011
// The optimizer believes that a pointer is aligned better than its type is, and
// nothing proves it.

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
