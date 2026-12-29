// SPEC: STORAGE-013
//
// What one call leaves in an object a later call through another pointer may
// overwrite.
verified void set_one(unsigned* p)
    expects (writable(p))
    ensures (*p == 1u)
{
    *p = 1u;
}

verified void set_two(unsigned* p)
    expects (writable(p))
    ensures (*p == 2u)
{
    *p = 2u;
}

verified void call_alias(unsigned* a, unsigned* b)
    expects (writable(a))
    expects (writable(b))
    ensures (*a == 1u)
{
    set_one(a);
    set_two(b);
}
