// SPEC: DECLCOVER-021
// Each attribute asserts of a verified function, or of a closure one calls,
// what Clang then compiles it by and no obligation states, or calls a function
// no statement shows.
#define NEVER_RETURNS [[noreturn]]

[[noreturn]] unsigned declared(unsigned x);

verified unsigned declared(unsigned x)
    ensures (result == x)
{
    return x;
}

NEVER_RETURNS verified unsigned from_macro(unsigned x)
    ensures (result == x)
{
    return x;
}

__attribute__((noreturn)) verified unsigned gnu_noreturn(unsigned x)
    ensures (result == x)
{
    return x;
}

typedef unsigned Never(unsigned) __attribute__((noreturn));
Never typed;

verified unsigned typed(unsigned x)
    ensures (result == x)
{
    return x;
}

[[gnu::const]] verified unsigned constant(const unsigned& x)
    ensures (result == x)
{
    return x;
}

void ordinary() {
    __attribute__((__pure__)) unsigned local_pure(unsigned x);
}

verified unsigned local_pure(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned parameter(const unsigned* p __attribute__((nonnull)))
    ensures (result == 1u)
{
    return p == nullptr ? 1u : 1u;
}

template <class T>
[[noreturn]] verified T generic(T x)
    ensures (result == x)
{
    return x;
}

struct Cell {
    unsigned held;

    [[gnu::pure]] verified unsigned read() const
        ensures (result == held)
    {
        return held;
    }
};

verified unsigned closure(unsigned& x)
    ensures (result == 5u)
{
    auto read = [&]() __attribute__((const)) { return x; };
    x = 1u;
    const unsigned first = read();
    x = 5u;
    return read() + first - first;
}

unsigned* shared;

void overwrite(unsigned* p) {
    *shared = *p + 9u;
}

verified unsigned cleaned(unsigned& x)
    ensures (result == 1u)
{
    x = 1u;
    {
        unsigned kept __attribute__((cleanup(overwrite))) = 1u;
    }
    return x;
}

int main() {
    return static_cast<int>(generic<unsigned>(0u));
}
