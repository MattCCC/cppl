// SPEC: CONTRACT-010, CLASS-009, CLASS-027, CLASS-032, EDGECASE-058
// The const getter writes hits. A caller cannot reuse its entry value.
struct Cache {
    unsigned value;
    mutable unsigned hits;

    verified unsigned get() const
        ensures (result == value)
    {
        hits = hits + 1u;
        return value;
    }
};

verified unsigned stale_hits(unsigned x)
    ensures (result == 0u)
{
    Cache cache{x, 0u};
    const unsigned seen = cache.get();
    return cache.hits;
}

int main() {
    return static_cast<int>(stale_hits(5u));
}
