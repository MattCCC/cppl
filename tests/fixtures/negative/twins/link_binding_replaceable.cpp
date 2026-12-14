// Twin of link_binding/replaceable.cpp: fallback returns more than it was
// given, so its contract is false.

verified unsigned fallback(unsigned x)
    ensures (result == x);

__attribute__((weak)) unsigned fallback(unsigned x) {
    return x + 1u;
}

unsigned fallback_calls = 0u;
