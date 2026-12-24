// SPEC: CONSTRUCT-112, COVERAGE-009
// A structured binding (C++ [dcl.struct.bind]): `auto [a, b] = e;` declares a
// variable of its own, copied from `e`, and binds each name to one of its
// members, in declaration order, or one of its elements; `auto& [a, b] = e;`
// and `const auto& [a, b] = e;` bind each name to the member or element of
// `e` itself. A name is never an object of its own, so a write through it
// reaches the copy, or the original, exactly as C++ says. The refused
// counterparts are `negative/structured_bindings_*.cpp`, driven by
// `negative/structured_bindings.sh`.
#include <cstdio>

struct Pair {
    unsigned first;
    unsigned second;
};

enum class Level : unsigned char { low, high };

struct State {
    bool on;
    Level level;
};

class Made {
  public:
    unsigned low;
    unsigned high;

    verified Made(unsigned x)
        expects (x < 100u)
        ensures (low == x && high == x + 1u)
        : low(x), high(x + 1u)
    {}
};

// Each name is the member in its declaration order.
verified unsigned first_of(Pair pair)
    ensures (result == pair.first)
{
    auto [a, b] = pair;
    return a;
}

verified unsigned second_of(Pair pair)
    ensures (result == pair.second)
{
    auto [a, b] = pair;
    return b;
}

// A by-value decomposition copies: a write through a name changes the copy
// and leaves the original as it was.
verified unsigned copy_kept(Pair pair)
    ensures (result == pair.first)
{
    auto [a, b] = pair;
    a = 7u;
    return pair.first;
}

verified unsigned copy_written(Pair pair)
    ensures (result == 7u)
{
    auto [a, b] = pair;
    a = 7u;
    return a;
}

// A reference decomposition aliases: a write through a name is a write of
// the member it names.
verified unsigned alias_written(Pair pair)
    ensures (result == 7u)
{
    auto& [c, d] = pair;
    c = 7u;
    return pair.first;
}

verified unsigned alias_read(const Pair& pair)
    ensures (result == pair.second)
{
    const auto& [e, f] = pair;
    return f;
}

verified unsigned caller_storage(Pair& pair)
    ensures (result == 9u)
{
    auto& [c, d] = pair;
    d = 9u;
    return pair.second;
}

// An increment through a name reads and writes the member.
verified unsigned incremented(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    Pair pair{x, 0u};
    auto& [c, d] = pair;
    unsigned old = c++;
    return old + pair.first;
}

// An array decomposes into its elements, copied or aliased.
verified unsigned element_copy(unsigned x, unsigned y)
    ensures (result == x)
{
    unsigned values[2] = {x, y};
    auto [g, h] = values;
    g = 3u;
    return values[0];
}

verified unsigned element_alias(unsigned x, unsigned y)
    ensures (result == 9u)
{
    unsigned values[2] = {x, y};
    auto& [g, h] = values;
    h = 9u;
    return values[1];
}

// The object a reference decomposition names may be a member or element of
// another, at a fixed place.
verified unsigned nested_alias(unsigned x)
    ensures (result == x)
{
    Pair pairs[2] = {{0u, 0u}, {0u, x}};
    auto& [c, d] = pairs[1];
    return d;
}

verified Pair make(unsigned x)
    expects (x < 100u)
    ensures (result.first == x && result.second == x + 1u)
{
    Pair made{x, x + 1u};
    return made;
}

// A returned object is decomposed as a variable of its own; a reference to a
// temporary names a new object the same way.
verified unsigned from_call(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    auto [a, b] = make(x);
    return b;
}

verified unsigned from_temporary(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    auto&& [a, b] = make(x);
    return a;
}

// A name declared in a loop designates the member of the object outside it
// at each iteration, so the loop carries what it writes.
verified unsigned counted(unsigned x)
    ensures (result == 3u)
{
    Pair pair{x, 0u};
    unsigned i = 0u;
    while (i < 3u)
        invariant (i <= 3u && pair.second == i)
        decreases (3u - i)
    {
        auto& [c, d] = pair;
        d = d + 1u;
        ++i;
    }
    return pair.second;
}

verified bool high_and_on(State state)
    ensures (result == (state.on && state.level == Level::high))
{
    const auto& [on, level] = state;
    return on && level == Level::high;
}

// An object a verified constructor builds is decomposed as the object its
// postcondition describes.
verified unsigned made_sum(unsigned x)
    expects (x < 50u)
    ensures (result == x + x + 1u)
{
    auto [a, b] = Made(x);
    return a + b;
}

int main() {
    Pair pair{4u, 5u};
    const unsigned stored = caller_storage(pair);
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %d %u\n", first_of(Pair{1u, 2u}), second_of(Pair{1u, 2u}),
                copy_kept(Pair{1u, 2u}), copy_written(Pair{1u, 2u}), alias_written(Pair{1u, 2u}),
                alias_read(Pair{1u, 2u}), stored, pair.second, incremented(4u), element_copy(5u, 6u),
                element_alias(5u, 6u), nested_alias(8u), from_call(10u), from_temporary(10u), counted(0u),
                high_and_on(State{true, Level::high}) ? 1 : 0, made_sum(6u));
    return 0;
}
