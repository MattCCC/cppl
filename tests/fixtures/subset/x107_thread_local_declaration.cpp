// SPEC: CONSTRUCT-107, EDGECASE-044, DECLCOVER-013
// RFC 0022, the V1 verified subset: a verified body may use this construct, a
// thread_local declaration, and it is modeled. Its refused twin is
// negative/subset/x107_thread_local_declaration.cpp.

verified unsigned probe(unsigned x)
    expects (x < 1000u)
    ensures (result == x + 1u)
{
    thread_local unsigned calls = 0u;
    calls = x;
    ++calls;
    return calls;
}

int main() {
    return probe(2u) == 3u ? 0 : 1;
}
