// SPEC: CLASS-009, CLASS-010, CLASS-011, VERIFIED-030, VERIFIED-040
// `const` on an access path is no evidence that what it reaches is only read:
// a `mutable` member, at any depth, may be written through it. Each claim here
// takes it for one. The accepted half is `fixtures/const_access_paths.cpp`.
#if __cplusplus >= 202002L
#include <span>
#endif

namespace {

struct Cache {
    unsigned value;
    mutable unsigned hits;

    verified void touch() const
        ensures (true)
    {
        hits = 9u;
    }

    verified unsigned written() const
        ensures (result == hits)
    {
        hits = 9u;
        return hits;
    }

    verified unsigned beside(const Cache& other) const
        ensures (result == old(other.hits))
    {
        hits = 9u;
        return other.hits;
    }
};

struct Holder {
    unsigned own;
    Cache inner;
};

struct Derived : Cache {
    unsigned extra;
};

struct Row {
    Cache cells[2];
};

template <typename T> struct Lazy {
    mutable T held;
};

// A written member is not the one the function was entered with.
verified void record(const Cache& cache)
    ensures (cache.hits == old(cache.hits))
{
    cache.hits = 9u;
}

verified void record_rvalue(const Cache&& cache)
    ensures (cache.hits == old(cache.hits))
{
    cache.hits = 9u;
}

verified void record_held(const Lazy<unsigned>& lazy)
    ensures (lazy.held == old(lazy.held))
{
    lazy.held = 9u;
}

// What a callee does not state, its caller does not know.
verified void write_member(const Cache& cache)
    ensures (true)
{
    cache.hits = 9u;
}

verified void write_nested(const Holder& holder)
    ensures (true)
{
    holder.inner.hits = 9u;
}

verified void write_inherited(const Derived& derived)
    ensures (true)
{
    derived.hits = 9u;
}

verified void write_element(const Row& row)
    ensures (true)
{
    row.cells[1].hits = 9u;
}

verified unsigned stale_member()
    ensures (result == 1u)
{
    Cache cache{5u, 1u};
    write_member(cache);
    return cache.hits;
}

verified unsigned stale_nested()
    ensures (result == 1u)
{
    Holder holder{5u, {5u, 1u}};
    write_nested(holder);
    return holder.inner.hits;
}

verified unsigned stale_inherited()
    ensures (result == 1u)
{
    Derived derived{{5u, 1u}, 5u};
    write_inherited(derived);
    return derived.hits;
}

verified unsigned stale_element()
    ensures (result == 1u)
{
    Row row{{{5u, 1u}, {5u, 1u}}};
    write_element(row);
    return row.cells[1].hits;
}

// One return statement reads only where what it calls does.
verified unsigned writes_below(const Cache& cache)
    ensures (result == cache.hits)
{
    return cache.written();
}

verified unsigned stale_below()
    ensures (result == 1u)
{
    Cache cache{5u, 1u};
    const unsigned seen = writes_below(cache);
    return cache.hits;
}

verified unsigned stale_after_member(const Cache& cache)
    ensures (result == old(cache.hits))
{
    cache.touch();
    return cache.hits;
}

verified unsigned stale_in_a_loop()
    ensures (result == 1u)
{
    Cache cache{5u, 1u};
    for (unsigned i = 0u; i < 3u; ++i)
        invariant (cache.hits == 1u)
        decreases (3u - i)
    {
        write_member(cache);
    }
    return cache.hits;
}

// Two references may designate one object, so a write through either reaches
// what the other reads.
verified unsigned aliased(const Cache& cache, const unsigned& other)
    ensures (result == old(other))
{
    cache.hits = 9u;
    return other;
}

verified unsigned in_const_local()
    ensures (result == 1u)
{
    const Cache cache{5u, 1u};
    cache.hits = 9u;
    return cache.hits;
}

// A call that may write is followed only as a statement of its own.
verified unsigned writes_and_returns(const Cache& cache)
    ensures (result == 1u)
{
    cache.hits = 9u;
    return 1u;
}

verified unsigned unsequenced()
    ensures (result == 2u)
{
    Cache cache{5u, 1u};
    return writes_and_returns(cache) + cache.hits;
}

// Through a pointer to `const` the write owes a capability none can state.
verified void through_pointer(const Cache* cache)
    expects (readable(cache))
    ensures (true)
{
    cache->hits = 9u;
}

verified void through_pointer_member(const Cache* cache)
    expects (readable(cache))
    ensures (true)
{
    cache->touch();
}

#if __cplusplus >= 202002L
verified void through_span(std::span<const Cache> caches)
    expects (caches.size() == 1u)
    ensures (true)
{
    caches[0u].hits = 9u;
}
#endif

} // namespace

int main() {
    return 0;
}
