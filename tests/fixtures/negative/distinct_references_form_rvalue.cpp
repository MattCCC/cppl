// SPEC: STORAGE-012
//
// Only lvalue reference parameters are stated apart.
verified unsigned rvalue(unsigned&& a, unsigned&& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}
