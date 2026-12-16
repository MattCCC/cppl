// SPEC: VERIFIED-009, VERIFIED-010, CONTRACT-005, CLASS-012, CONSTRUCT-063
// A return type C++ deduces from the body. `result` is a value of the type
// Clang deduced: an integer, a class or an enumeration of a namespace, or of
// the class the member stands in, and there is none where the function returns
// nothing.

namespace store {

enum class Level : unsigned { Low, High };

struct Shelf {
    unsigned filled;
    unsigned room;
};

verified auto opened(unsigned room)
    ensures (result.filled == 0u && result.room == room)
{
    return Shelf{0u, room};
}

verified constexpr auto level_of(unsigned filled)
    ensures (result == (filled < 10u ? Level::Low : Level::High))
{
    return filled < 10u ? Level::Low : Level::High;
}

} // namespace store

verified auto doubled(unsigned x)
    ensures (result == x + x)
{
    return x + x;
}

verified decltype(auto) compared(unsigned a, unsigned b)
    ensures (result == (a < b))
{
    if (a < b) {
        return true;
    }
    return false;
}

verified auto trailing(unsigned short x) -> decltype(auto)
    ensures (result == x + 1)
{
    return x + 1;
}

verified auto cleared(unsigned& x)
    ensures (x == 0u)
{
    x = 0u;
}

// The definition, written apart, is what the type is deduced from.
verified auto remaining(unsigned filled, unsigned room)
    expects (filled <= room)
    ensures (result == room - filled);

auto remaining(unsigned filled, unsigned room) {
    return room - filled;
}

struct Counter {
    unsigned count;

    verified static auto started(unsigned at)
        ensures (result.count == at)
    {
        return Counter{at};
    }

    verified auto next() const
        ensures (result == count + 1u)
    {
        return count + 1u;
    }

    verified operator auto() const
        ensures (result == count)
    {
        return count;
    }
};

verified unsigned through(unsigned x)
    ensures (result == x + x + 1u)
{
    const Counter counter = Counter::started(doubled(x));
    return counter.next();
}

verified unsigned left(unsigned room)
    ensures (result == room)
{
    const store::Shelf shelf = store::opened(room);
    return remaining(shelf.filled, shelf.room);
}

int main() {
    unsigned x = 7u;
    cleared(x);
    const unsigned held = Counter{4u};
    const bool values = through(3u) == 7u && left(5u) == 5u && compared(1u, 2u) && trailing(2) == 3;
    return values && x == 0u && held == 4u && store::level_of(12u) == store::Level::High ? 0 : 1;
}
