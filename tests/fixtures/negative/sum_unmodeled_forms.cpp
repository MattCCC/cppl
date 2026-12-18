// SPEC: STDMODEL-003, STDMODEL-004
// Forms whose value the model does not state, each refused where it is
// written: a write through the payload of a payload; a payload copied by code of
// the program's, or holding a member that is neither a scalar nor a value made
// of them; and a read at a different index of the same type. A payload converted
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

// SPEC: STDMODEL-004, STDOBL-020, COVERAGE-084
verified bool wrong_qualification(std::variant<int, const int> v)
    expects (v.index() == 0)
    ensures (result)
{
    return std::holds_alternative<const int>(v);
}

verified int different_qualification(std::variant<int, const int> v, int a)
    ensures (result == a)
{
    v.emplace<0>(a);
    return std::get<const int>(v);
}

verified int repeated(std::variant<int, int> v, int a)
    ensures (result == a)
{
    v.emplace<1>(a);
    return std::get<0>(v);
}

verified int repeated_stale(std::variant<int, int> v, int a)
    expects (v.index() == 0)
    ensures (result == a)
{
    v.emplace<1>(a);
    return std::get<0>(v);
}

verified int repeated_clause(std::variant<int, int>& v, int a)
    ensures (std::get<0>(v) == a)
{
    v.emplace<1>(a);
    return a;
}
