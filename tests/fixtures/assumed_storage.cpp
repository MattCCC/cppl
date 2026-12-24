// SPEC: DECLCOVER-021, DEFINEDBEHAVIOR-011
//
// An object may be aligned better than its type, an alias may be aligned as its
// type is or worse, and an unsafe block may promise what it likes.
typedef unsigned Better __attribute__((aligned(64)));
typedef unsigned Same __attribute__((aligned(4)));
typedef unsigned Worse __attribute__((aligned(1)));

struct alignas(32) Line {
    unsigned first = 0u;
    alignas(16) unsigned second = 0u;
};

verified unsigned of_an_object(unsigned x)
    ensures (result == x)
{
    Better kept = x;
    alignas(128) unsigned again = kept;
    return again;
}

verified unsigned as_aligned(const Same* p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}

verified unsigned worse_aligned(const Worse& x)
    ensures (result == x)
{
    return x;
}

verified unsigned of_a_class(const Line& line)
    ensures (result == line.first)
{
    return line.first;
}

verified unsigned plain_names(unsigned& x, const unsigned& y)
    ensures (result == y)
{
    x = 1u;
    return y;
}

// `nothrow` is proven as `noexcept` is.
__attribute__((nothrow)) verified unsigned throws_nothing(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned promised_by_the_author(unsigned x)
    ensures (result == x)
{
    unsafe {
        unsigned other = 0u;
        unsigned* __restrict p = &other;
        *p = 3u;
    }
    return x;
}

int main() {
    unsigned one = 1u;
    const Line line{3u, 4u};
    const bool holds = of_an_object(5u) == 5u && as_aligned(&one) == 1u && worse_aligned(one) == 1u &&
                       of_a_class(line) == 3u && plain_names(one, one) == 1u && promised_by_the_author(7u) == 7u &&
                       throws_nothing(6u) == 6u;
    return holds ? 0 : 1;
}
