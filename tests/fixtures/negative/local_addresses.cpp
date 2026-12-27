// SPEC: STORAGE-002, STORAGE-003, VERIFIED-037, VERIFIED-038, CONSTRUCT-110
verified unsigned stale_value()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsigned* p = &x;
    unsigned* q = p;
    *q = 7u;
    return *p;
}

verified unsigned wrong_target()
    ensures (result == 7u)
{
    unsigned x = 1u;
    unsigned y = 2u;
    unsigned* p = &x;
    unsigned* q = &y;
    *p = 7u;
    return *q;
}

verified unsigned changed_handle()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsigned y = 2u;
    unsigned* p = &x;
    unsigned* q = &y;
    p = q;
    return *p;
}

verified unsigned expired()
    ensures (result == 1u)
{
    const unsigned* saved = nullptr;
    {
        const unsigned x = 1u;
        saved = &x;
    }
    return *saved;
}

verified unsigned no_value()
    ensures (result == result)
{
    unsigned x;
    unsigned* p = &x;
    return *p;
}

verified unsigned discard_const()
    ensures (result == 1u)
{
    const unsigned x = 1u;
    unsigned* p = const_cast<unsigned*>(&x);
    *p = 1u;
    return *p;
}

verified unsigned past()
    ensures (result == result)
{
    unsigned x = 5u;
    unsigned* p = &x;
    return *(p + 1);
}

verified unsigned volatile_handle()
    ensures (result == 5u)
{
    unsigned x = 5u;
    unsigned* volatile p = &x;
    return *p;
}

verified unsigned conditional()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsigned y = 2u;
    unsigned* p = &x;
    if (x != 0u)
        p = &y;
    return *p;
}

int main() { return 0; }
