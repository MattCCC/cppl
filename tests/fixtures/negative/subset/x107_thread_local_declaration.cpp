// SPEC: CONSTRUCT-107, EDGECASE-044, DECLCOVER-013
// RFC 0022, the V1 verified subset: the refused twin of
// subset/x107_thread_local_declaration.cpp. It adds to the counter as if each
// call found it at its initializer, which only the first call on a thread
// does: where it is declared, it holds whatever an earlier call left.

verified unsigned probe(unsigned x)
    expects (x < 1000u)
    ensures (result == x + 1u)
{
    thread_local unsigned calls = 0u;
    calls = calls + x;
    ++calls;
    return calls;
}

int main() {
    return probe(2u) == 3u ? 0 : 1;
}
