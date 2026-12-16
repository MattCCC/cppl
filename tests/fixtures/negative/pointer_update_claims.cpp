// SPEC: VERIFIED-038, ARITH-013
// Updates through a pointer that claim more than C++ computes, or reach past
// the extent stated. The accepted twins are in pointer_updates.cpp.
#include <cstddef>

verified bool bumped(unsigned* p)
    expects (readable(p) && writable(p))
    ensures (result)
{
    const unsigned before = *p;
    *p += 1u;
    return *p == before;
}

// The sum wraps to 0.
verified bool greater(unsigned* p)
    expects (readable(p) && writable(p))
    ensures (result)
{
    const unsigned before = *p;
    *p += 1u;
    return *p > before;
}

verified void past_the_end(unsigned* p, std::size_t n, std::size_t i)
    expects (readable(p, n) && writable(p, n) && i <= n)
{
    p[i] += 1u;
}

// The shorter of the two extents bounds the update.
verified void shorter(unsigned* p, std::size_t n, std::size_t m, std::size_t i)
    expects (readable(p, n) && writable(p, m) && i < n)
{
    p[i] += 1u;
}

// SHRT_MAX + 1 is an `int` the pointee does not hold.
verified void narrow(short* p)
    expects (readable(p) && writable(p))
{
    *p += 1;
}

int main() {
    return 0;
}
