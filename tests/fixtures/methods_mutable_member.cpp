// SPEC: CONTRACT-010, CLASS-009, EDGECASE-058
// `const` does not make a member function write nothing: this one writes a
// `mutable` member. What the caller knew of `value`, which the call does not
// write, survives it; a claim about `hits`, which it writes, does not
// (negative/methods_mutable_hits.cpp).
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

verified unsigned cached(unsigned x)
    ensures (result == x)
{
    Cache cache{x, 0u};
    const unsigned seen = cache.get();
    return cache.value;
}

int main() {
    return static_cast<int>(cached(5u));
}
