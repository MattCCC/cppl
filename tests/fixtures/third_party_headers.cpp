// SPEC: CLASS-016, CLASS-017, CONSTRUCT-112, ERASE-019, EXPR-002
// TRUST.md TCB-DISPATCH-002, TCB-AGGREGATE-004, TCB-SOURCE-010
// What the standard library declares for itself stays its own, beside a third
// party's header that is an ordinary one or a system header: the accepted half
// of `negative/third_party_headers.sh`.
#include "counter.hpp"
#include "mixin.hpp"
#include "models.hpp"

#include <algorithm>
#include <cstdio>
#include <functional>
#include <memory>
#include <optional>
#include <tuple>
#include <vector>

namespace {

// `library::Wrapped` overrides `kind` alone, and no template of the library
// derives from a class of the program.
struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u)
    {
        return 3u;
    }
};

struct Square final : Shape {
    verified unsigned sides() const override
        ensures (result == 4u)
    {
        return 4u;
    }
};

verified unsigned probe(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}

// `<tuple>` specializes `std::tuple_size` for types of its own.
struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned first_name(const Pair& pair)
    ensures (result == pair.first)
{
    const auto [x, y] = pair;
    return x;
}

// The library's own deleter and allocator write nothing of the caller's.
verified unsigned kept(unsigned& x, std::unique_ptr<unsigned> owner)
    ensures (x == old(x))
{
    std::vector<unsigned> values{1u, 2u};
    return 1u;
}

// The specializations of `std::hash` are the library's here.
law hashed(unsigned x)
    proves (sizeof(std::hash<unsigned>) == 1u || x == x);

// A function of the library's beside a read of what it is handed, and one of the
// third party's in a statement of its own.
verified unsigned beside(unsigned x)
    expects (x < 100u)
    ensures (result >= x)
{
    return x + std::max(x, 1u);
}

verified unsigned counted()
    ensures (result == 1u)
{
    unsigned index = 0u;
    const unsigned was = library::next_index(index);
    return index + was;
}

// The third party specializes `std::optional` for a class of its own.
verified bool holds_nothing()
    ensures (result == false)
{
    const std::optional<unsigned> none;
    return none.has_value();
}

} // namespace

int main() {
    unsigned x = 5u;
    std::printf("%u %u %u %u %u %u %d\n", probe(Square()), first_name(Pair{1u, 2u}),
                kept(x, std::make_unique<unsigned>(7u)), x, beside(2u), counted(), holds_nothing() ? 1 : 0);
    return 0;
}
