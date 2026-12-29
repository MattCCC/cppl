// SPEC: STORAGE-013
//
// A template's clause is instantiated with it, and is not read.
template <typename T>
verified T templated(const T* p)
    expects (readable(p))
    ensures (result == *p)
{
    return *p;
}

verified unsigned use(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    return templated(p);
}
