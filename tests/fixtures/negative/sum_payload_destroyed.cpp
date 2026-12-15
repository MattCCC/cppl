// SPEC: STDMODEL-003, STDMODEL-004, CLASS-020
// Replacing the payload held runs its destructor, whose precondition nothing
// shows and whose writes no summary states.
#include <optional>
#include <variant>

struct Guard {
    unsigned held;

    verified ~Guard()
        expects (held == 0u)
    {
    }
};

struct Pair {
    Guard guards[2];
};

verified unsigned reset(std::optional<Guard>& o)
    ensures (result == 1u)
{
    o.reset();
    return 1u;
}

verified unsigned emptied(std::optional<Pair>& o)
    ensures (result == 1u)
{
    o = std::nullopt;
    return 1u;
}

verified unsigned assigned(std::optional<Guard>& o, const std::optional<Guard>& from)
    ensures (result == 1u)
{
    o = from;
    return 1u;
}

verified unsigned swapped(std::optional<Guard>& o, std::optional<Guard>& with)
    ensures (result == 1u)
{
    o.swap(with);
    return 1u;
}

verified unsigned switched(std::variant<int, Guard>& v)
    ensures (result == 1u)
{
    v = 1;
    return 1u;
}

verified unsigned emplaced(std::variant<int, Guard>& v)
    ensures (result == 1u)
{
    v.emplace<0>(1);
    return 1u;
}

int main() {
    return 0;
}
