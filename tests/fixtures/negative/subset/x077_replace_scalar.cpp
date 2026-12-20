// SPEC: CONSTRUCT-077, EXPR-026, EXPR-027, DEFINEDBEHAVIOR-015
#include <new>

verified unsigned probe(unsigned x)
    ensures (result == 1u)
{
    unsigned slot = 1u;
    ::new (&slot) unsigned(x);
    return slot;
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
