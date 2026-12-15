// What a `const` access path may still write (SPEC.md CLASS-009, VERIFIED-030,
// CLASS-011): a `mutable` member, at any depth. A function handed an object
// that holds one by `const` reference may write it, so its contract states the
// entry value and the returned one apart, and its caller keeps only what that
// contract says. A function whose one return statement writes nothing leaves
// the object as it was. The refused twin is `negative/const_access_paths.cpp`.
#include <cstdio>

namespace {

struct Cache {
    unsigned value;
    mutable unsigned hits;

    verified unsigned get() const
        ensures (result == value && hits == 9u)
    {
        hits = 9u;
        return value;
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

// The write is the function's effect, read back through the same reference.
verified void record(const Cache& cache)
    ensures (cache.hits == 9u && cache.value == old(cache.value))
{
    cache.hits = 9u;
}

verified unsigned recorded()
    ensures (result == 14u)
{
    Cache cache{5u, 1u};
    record(cache);
    return cache.value + cache.hits;
}

verified void record_rvalue(const Cache&& cache)
    ensures (cache.hits == 9u)
{
    cache.hits = 9u;
}

// A member of a member, of a base, of an element and of a specialization.
verified void record_nested(const Holder& holder)
    ensures (holder.inner.hits == old(holder.own) && holder.own == old(holder.own))
{
    holder.inner.hits = holder.own;
}

verified void record_inherited(const Derived& derived)
    ensures (derived.hits == 3u && derived.extra == old(derived.extra))
{
    derived.hits = 3u;
}

verified void record_element(const Row& row)
    ensures (row.cells[1].hits == 4u && row.cells[0].hits == old(row.cells[0].hits))
{
    row.cells[1].hits = 4u;
}

verified void record_held(const Lazy<unsigned>& lazy)
    ensures (lazy.held == 7u)
{
    lazy.held = 7u;
}

verified unsigned nested()
    ensures (result == 23u)
{
    Holder holder{8u, {1u, 2u}};
    Derived derived{{1u, 2u}, 1u};
    Row row{{{1u, 2u}, {1u, 2u}}};
    Lazy<unsigned> lazy{2u};
    record_nested(holder);
    record_inherited(derived);
    record_element(row);
    record_held(lazy);
    return holder.inner.hits + derived.hits + derived.extra + row.cells[1].hits + lazy.held;
}

// A `const` member function reached through a `const` reference.
verified unsigned through_member(const Cache& cache)
    ensures (result == old(cache.value) && cache.hits == 9u)
{
    return cache.get();
}

// The object a `const` local is holds a writable member too.
verified unsigned in_const_local()
    ensures (result == 9u)
{
    const Cache cache{5u, 1u};
    cache.hits = 9u;
    return cache.hits;
}

// Nothing a loop does not state survives such a call inside it.
verified unsigned in_a_loop()
    ensures (result == 5u)
{
    Cache cache{5u, 1u};
    for (unsigned i = 0u; i < 3u; ++i)
        invariant (cache.value == 5u)
        decreases (3u - i)
    {
        record(cache);
    }
    return cache.value;
}

// One return statement that writes nothing: a definition a clause applies, or
// a verified function, leaves every member as it was and is part of an
// expression.
pure bool unused(const Cache& cache) {
    return cache.hits == 0u;
}

verified unsigned peek(const Cache& cache)
    ensures (result == cache.value)
{
    return cache.value;
}

verified unsigned peeked(const Cache& cache)
    expects (unused(cache))
    ensures (result == old(cache.value) && unused(cache))
{
    return peek(cache);
}

verified unsigned still_unused()
    ensures (result == 6u)
{
    Cache cache{5u, 0u};
    const unsigned seen = peek(cache) + 1u;
    return seen + cache.hits;
}

} // namespace

int main() {
    Cache cache{5u, 0u};
    std::printf("%u %u %u %u %u\n", recorded(), nested(), in_const_local(), in_a_loop(), still_unused());
    std::printf("%u %u\n", peeked(cache), cache.hits);
    std::printf("%u %u\n", through_member(cache), cache.hits);
    record_rvalue(Cache{1u, 1u});
    return 0;
}
