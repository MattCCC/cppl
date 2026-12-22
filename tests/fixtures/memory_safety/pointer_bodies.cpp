// Bodies of verified functions whose accesses no contract allows: a write
// through a `readable` parameter, a read through a parameter no clause names,
// a guarded parameter read with no null test, and a share passed where the
// whole is required. The verification refuses each before the profile is
// consulted (SPEC.md VERIFIED-038, VERIFIED-046), and the resource checker
// refuses the same programs by its own rules (MEM-011, MEM-013, MEM-019;
// tests/unit/resource_contract_calls_test.cpp). tests/e2e/
// memory_safety_profile.sh pins each refusal in C++17, C++20, C++23 and C++26.
verified void put(unsigned* p)
    expects (writable(p))
{
    *p = 5u;
}

verified void shared_write(unsigned* p)
    expects (readable(p))
{
    *p = 1u;
}

verified unsigned unstated(unsigned* p, unsigned* q)
    expects (readable(p))
    ensures (result == result)
{
    return *q;
}

verified unsigned untested(unsigned* p)
    expects (p == nullptr || readable(p))
    ensures (result == result)
{
    return *p;
}

verified void share_for_whole(unsigned* p)
    expects (readable(p))
{
    put(p);
}
