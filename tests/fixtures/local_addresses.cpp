// SPEC: STORAGE-002, STORAGE-003, VERIFIED-037, VERIFIED-038, CONSTRUCT-110
verified unsigned both_names(unsigned n)
    ensures (result == n + 2u)
{
    unsigned x = n;
    unsigned* p = &x;
    unsigned* q = p;
    *p = *q + 1u;
    *q = x + 1u;
    return *p;
}

verified unsigned read_inside(unsigned n)
    ensures (result == n)
{
    unsigned saved = 0u;
    {
        const unsigned x = n;
        const unsigned* const view = &x;
        saved = *view;
    }
    return saved;
}

verified unsigned two_objects()
    ensures (result == 12u)
{
    unsigned x = 1u;
    unsigned y = 2u;
    unsigned* p = &x;
    unsigned* q = &y;
    const unsigned* same = p;
    *p = 10u;
    return *same + *q;
}

verified unsigned shadow()
    ensures (result == 11u)
{
    unsigned x = 7u;
    unsigned* address = &x;
    {
        unsigned x = 3u;
        unsigned* other = &x;
        *address = *other + 8u;
    }
    return *address;
}

int main() {
    return both_names(4u) == 6u && read_inside(13u) == 13u && two_objects() == 12u && shadow() == 11u ? 0 : 1;
}
