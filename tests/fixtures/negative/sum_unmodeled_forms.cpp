// SPEC: STDMODEL-003, STDMODEL-004
// Forms whose value the model does not state, each refused where it is
// written: a write through the payload of a payload; a payload copied by code of
// the program's, or holding a member that is neither a scalar nor a value made
// of them; and a variant whose alternatives repeat a type. A payload converted
// from a floating-point number owes that it can hold the number.
#include <optional>
#include <variant>

struct Counted {
    int x;
    Counted(int value) : x(value) {}
    Counted(const Counted& other) : x(other.x + 1) {}
};

struct Measured {
    int x;
    const double* weight;
};

struct Pair {
    const char* text;
};

verified int converted(float a)
    ensures (result == 1)
{
    std::optional<long> o = a;
    return 1;
}

verified int written_through(std::optional<std::optional<int>> o)
    expects (o.has_value())
    ensures (result == 1)
{
    **o = 5;
    return 1;
}

verified int counted(std::optional<Counted> o)
    expects (o.has_value())
    ensures (result == 1)
{
    const int x = (*o).x;
    return 1;
}

verified int measured(std::optional<Measured> o)
    expects (o.has_value())
    ensures (result == (*o).x)
{
    return 1;
}

verified int paired(std::optional<Pair> o)
    expects (o.has_value())
    ensures (result == 1)
{
    const Pair p = *o;
    return 1;
}

verified int repeated(std::variant<int, int> v, int a)
    ensures (result == 1)
{
    v.emplace<1>(a);
    return 1;
}
