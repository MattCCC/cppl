// SPEC: VERIFIED-038
// An update through a pointer reads and writes the pointee, so `writable` alone
// does not admit it.
verified void bumped(unsigned* p)
    expects (writable(p))
{
    *p += 1u;
}

int main() {
    return 0;
}
