// SPEC: VERIFIED-038, VERIFIED-043
// A region of two elements is not one of three, whether the callee writes its
// extent or is handed it, though either holds one. The accepted half is
// `holds_sized` in `fixtures/memory_capabilities.cpp`.
verified void fill(unsigned* p, unsigned n)
    expects (writable(p, n))
{
    if (n > 2u) {
        p[2u] = 5u;
    }
}

verified void third(unsigned* p)
    expects (writable(p, 3u))
{
    p[2u] = 5u;
}

verified void caller(unsigned* q)
    expects (writable(q, 2u))
{
    fill(q, 3u);
}

verified void caller_of_constant(unsigned* q, unsigned m)
    expects (m > 1u && writable(q, m))
{
    third(q);
}

int main() {
    return 0;
}
