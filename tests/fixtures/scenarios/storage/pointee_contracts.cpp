// SPEC: DEFINEDBEHAVIOR-008, CONTRACT-001
// A contract may speak of the object a pointer parameter designates, once a
// clause before it says that the object may be read.

verified unsigned true_result_is_the_object(const unsigned* p)
    expects (readable(p))
    ensures (result == *p)
{
    return *p;
}

verified unsigned true_premise_about_the_object(const unsigned* p)
    expects (readable(p))
    expects (*p < 10u)
    ensures (result < 10u)
{
    return *p;
}

verified void true_object_after_the_write(unsigned* p)
    expects (writable(p))
    ensures (*p == 1u)
{
    *p = 1u;
}

verified void false_object_after_another_write(unsigned* p, unsigned* q)
    expects (writable(p))
    expects (writable(q))
    ensures (*p == 1u)
{
    *p = 1u;
    *q = 2u;
}

verified void true_raised(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 1u)
{
    ++*p;
}

verified void false_raised_by_two(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 2u)
{
    ++*p;
}
