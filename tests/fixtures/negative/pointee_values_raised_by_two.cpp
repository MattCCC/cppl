// SPEC: STORAGE-013
//
// What the function leaves is what its body wrote, not what its postcondition
// claims of the value the call found.
verified void raised_by_two(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 2u)
{
    ++*p;
}
