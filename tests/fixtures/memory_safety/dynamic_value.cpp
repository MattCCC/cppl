// An object `new` made, read and deleted (SPEC.md MEM-056): its allocation's
// exceptional edge unwinds through the cleanup of `x`, and the certificate
// checker covers the definition.
verified unsigned dynamic_value(unsigned x)
    ensures (result == x)
{
    unsigned* p = new unsigned(x);
    unsigned v = *p;
    delete p;
    return v;
}
